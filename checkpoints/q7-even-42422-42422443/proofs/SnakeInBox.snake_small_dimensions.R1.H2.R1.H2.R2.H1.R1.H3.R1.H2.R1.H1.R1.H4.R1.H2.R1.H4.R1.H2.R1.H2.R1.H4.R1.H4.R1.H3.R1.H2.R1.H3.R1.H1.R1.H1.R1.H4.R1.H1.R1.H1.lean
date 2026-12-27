import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
import Mathlib
namespace Q7.Orbit033355
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit033355
namespace Q7.Orbit033355
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit033355
namespace Cert033355
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert033355
namespace Q7.Orbit033355
open Cert033355
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s36022 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309861) (lf 972880880853516348) (lf 57349)) (node (lf 270353) (lf 113263120072776) (lf 270353) (lf 270353)) (node (lf 14564270277) (lf 101161445752888) (lf 14564270277) (lf 14564270277)) (node (lf 16712081639) (lf 6936723450620822208532) (lf 16712081639) (lf 16712081639))) (node (node (lf 13624254603) (lf 3359063) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 7600977402648716738632) (lf 1466419) (lf 1466419)) (node (lf 62127843434573) (lf 122610042896472) (lf 62127843434573) (lf 62127843434573)) (node (lf 7852679219) (lf 6789167521225479897124) (lf 7852679219) (lf 7852679219))) (node (node (lf 3422724115) (lf 7600761199080276983824) (lf 3422724115) (lf 3422724115)) (node (lf 30239992635415) (lf 136355548954736) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120967257) (lf 1098971775351734280) (lf 8120967257) (lf 8120967257)) (node (lf 141303956283577) (lf 8117414160427787976742) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14698111123) (lf 98966515908636) (lf 14698111123) (lf 14698111123)) (node (lf 139100906021045) (lf 81370236452884) (lf 139100906021045) (lf 139100906021045)) (node (lf 778331) (lf 666609717912698892) (lf 778331) (lf 778331)) (node (lf 1958111) (lf 9002893911361545863218) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1409359877) (lf 3277107) (lf 107759387934788) (lf 1409359877)) (node (lf 125356406513796) (lf 131955220676686) (lf 125356406513796) (lf 125356406513796)) (node (lf 1053955576194228362) (lf 1004418178241675324) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 7315742795) (lf 9002812830075578630164) (lf 7315742795) (lf 7315742795))) (node (node (lf 112709673787531) (lf 3490145) (lf 112709673787531) (lf 112709673787531)) (node (lf 1482805) (lf 9150548940839411433544) (lf 1482805) (lf 1482805)) (node (lf 62127843385361) (lf 945832893064773640) (lf 62127843385361) (lf 62127843385361)) (node (lf 112434676557187077582389300) (lf 7748461263454904713252) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1946329107) (lf 95667175669776) (lf 1946329107) (lf 1946329107)) (node (lf 1107986125593821334) (lf 97862910623752) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 104576584825608357357895706) (lf 101162317971464) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315707) (lf 1098969576329019430) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736230924) (lf 9298077833243826683932) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1613893) (lf 1004411579561197604) (lf 1613893) (lf 1613893)) (node (lf 1153045214564942040) (lf 6936777489418304241676) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2105585) (lf 1098976173398786098) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1105927) (lf 3195205) (lf 1098989367538090058) (lf 1105927)) (node (lf 3825524745) (lf 138553498501216) (lf 3825524745) (lf 3825524745)) (node (lf 44535388872717) (lf 1004423676336767044) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429788193594314358860) (lf 8117414150532183326740) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 5301739535) (lf 3441009) (lf 5301739535) (lf 5301739535)) (node (lf 64325255864341) (lf 8265123241897275113548) (lf 64325255864341) (lf 64325255864341)) (node (lf 133055538446547) (lf 990873288056143880) (lf 133055538446547) (lf 133055538446547)) (node (lf 1135043461982748852) (lf 9002893903664964468772) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 712727) (lf 112159850332176) (lf 712727) (lf 712727)) (node (lf 33539064487963) (lf 122609640030216) (lf 33539064487963) (lf 33539064487963)) (node (lf 53332555817037) (lf 990899676335603720) (lf 53332555817037) (lf 53332555817037)) (node (lf 139105067245789) (lf 882798990822244394) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121508719730829) (lf 112161863598126) (lf 121508719730829) (lf 121508719730829)) (node (lf 12027664488512367419398) (lf 91266713640998) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1990887) (lf 846753703007846412) (lf 1990887) (lf 1990887)) (node (lf 3293453) (lf 891813888537444408) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4899020807) (lf 3293515) (lf 4899020807) (lf 4899020807)) (node (lf 1053944579064422538) (lf 8855364995867386429492) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1695823) (lf 111057922941002) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 1098959680724140052) (lf 16040911023) (lf 16040911023))) (node (node (lf 9346855575561) (lf 3187075) (lf 9346855575561) (lf 9346855575561)) (node (lf 103916265447573) (lf 9150593980134220103758) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116164807) (lf 1098968476816801800) (lf 135804116164807) (lf 135804116164807)) (node (lf 9150697582724241866934) (lf 6789167522324991524902) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10330428900450144256008) (lf 8265105194513416765456) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 846779546229620890) (lf 1004410478438940684) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123709890977949) (lf 972892974139195400) (lf 123709890977949) (lf 123709890977949)) (node (lf 1007727) (lf 828760195219259442) (lf 1007727) (lf 1007727))) (node (node (lf 86441664369572614215221262) (lf 136351522422836) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1646665) (lf 97862910869554) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 1098955282677628940) (lf 1892455) (lf 1892455)) (node (lf 3490073) (lf 7305793462074738245692) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 155655) (lf 3506473) (lf 891820483728162884) (lf 155655)) (node (lf 1319069) (lf 131954818023496) (lf 1319069) (lf 1319069)) (node (lf 12175256455500821782538) (lf 990893079467360312) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16175112393) (lf 9002758786880050085908) (lf 16175112393) (lf 16175112393))) (node (node (lf 13624369291) (lf 3490139) (lf 13624369291) (lf 13624369291)) (node (lf 11289920815357227327506) (lf 113263120072776) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 44535523123217) (lf 122610311331932) (lf 44535523123217) (lf 44535523123217)) (node (lf 16443662547) (lf 6789203550022498926628) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570453523) (lf 95667175669776) (lf 5570453523) (lf 5570453523)) (node (lf 101717107957911) (lf 8855446081551400173658) (lf 101717107957911) (lf 101717107957911)) (node (lf 136904298930391) (lf 97861903990792) (lf 136904298930391) (lf 136904298930391)) (node (lf 17249018073) (lf 882796791798988838) (lf 17249018073) (lf 17249018073))) (node (node (lf 8043618171440365453450) (lf 7527109337371195686940) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16980091037) (lf 1004423673115541524) (lf 16980091037) (lf 16980091037)) (node (lf 1827035) (lf 7231862344203410636812) (lf 1827035) (lf 1827035)) (node (lf 8658067553) (lf 9002920932959310135346) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 2483134469) (lf 3424567) (lf 972885278900027460) (lf 2483134469)) (node (lf 6912663591) (lf 1785946) (lf 6912663591) (lf 6912663591)) (node (lf 44535388921925) (lf 103361341284412) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943787) (lf 7453313349478921994260) (lf 16040943787) (lf 16040943787))) (node (node (lf 112710479126669) (lf 3228003) (lf 112710479126669) (lf 112710479126669)) (node (lf 64325255864371) (lf 113263388508236) (lf 64325255864371) (lf 64325255864371)) (node (lf 101553901283135817486237712) (lf 1098955282677071880) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 139104933028083) (lf 9002839860469435924516) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10182836931262867980292) (lf 8264952072126085890064) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8120639543) (lf 103358321360904) (lf 8120639543) (lf 8120639543)) (node (lf 121510733373595) (lf 909830483788398600) (lf 121510733373595) (lf 121510733373595)) (node (lf 9298289549712696230074) (lf 801734197529428010) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 103914386186381) (lf 117658213859356) (lf 103914386186381) (lf 103914386186381)) (node (lf 1459221259681832964) (lf 1004421475165995044) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 1153045214564909216) (lf 7969795157547918180364) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3219847) (lf 846777892263657528) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764803079) (lf 3342661) (lf 972892974139195472) (lf 4764803079)) (node (lf 162731479302152) (lf 8265069182209072152622) (lf 162731479302152) (lf 162731479302152)) (node (lf 59929625468997) (lf 909835982755938374) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584210991) (lf 882786896194338836) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301985295) (lf 3539313) (lf 5301985295) (lf 5301985295)) (node (lf 64324987297813) (lf 9298167931624653324364) (lf 64324987297813) (lf 64324987297813)) (node (lf 1089990970954113170) (lf 765702099425329160) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 8121147447) (lf 7969903257133114802212) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429642899) (lf 113259361976336) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 120952655151112) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398229021) (lf 972886377069330440) (lf 51133398229021) (lf 51133398229021)) (node (lf 141304224719037) (lf 9002920928561263624234) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8117414157133615939724) (lf 136351119769646) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 118211393167559) (lf 891806191083634730) (lf 118211393167559) (lf 118211393167559)) (node (lf 7852630117) (lf 7748515293456293724172) (lf 7852630117) (lf 7852630117)) (node (lf 3440913) (lf 909828287046959160) (lf 3440913) (lf 3440913)))) (node (node (node (lf 598025) (lf 3539279) (lf 598025) (lf 598025)) (node (lf 11745452199) (lf 123157382692916) (lf 11745452199) (lf 11745452199)) (node (lf 100949364644900102929465358) (lf 118753631862864) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856946257) (lf 9002983966861419020308) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 44532435656717) (lf 3416479) (lf 44532435656717) (lf 44532435656717)) (node (lf 134702591025301) (lf 119861129461846) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571270) (lf 882796790993436680) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 70926621122617) (lf 7231925408891845099558) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 10330573028833030750216) (lf 9298167898639304491024) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 1548349) (lf 1004421473555382284) (lf 1548349) (lf 1548349)) (node (lf 139103322218701) (lf 1098997064119549960) (lf 139103322218701) (lf 139103322218701)) (node (lf 909407) (lf 7453331380370105925682) (lf 909407) (lf 909407))) (node (node (lf 1826977) (lf 1490998) (lf 1826977) (lf 1826977)) (node (lf 48933703852103) (lf 1004421476105519154) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986798631) (lf 990868891083964428) (lf 7986798631) (lf 7986798631)) (node (lf 3473693) (lf 8117450201319434911804) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138821) (lf 3260715) (lf 909834882237677636) (lf 1138821)) (node (lf 1843361) (lf 1671244) (lf 1843361) (lf 1843361)) (node (lf 120410416455883) (lf 122607895412792) (lf 120410416455883) (lf 120410416455883)) (node (lf 136355549855972) (lf 9002776801278559600660) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 42333143965709) (lf 3277149) (lf 42333143965709) (lf 42333143965709)) (node (lf 102816485367955) (lf 117661166649416) (lf 102816485367955) (lf 102816485367955)) (node (lf 53331750395977) (lf 666609712007053320) (lf 53331750395977) (lf 53331750395977)) (node (lf 16846315731) (lf 7969795170742057713700) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161191059) (lf 109960827043856) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 9298240000213807661152) (lf 100617327796375) (lf 100617327796375)) (node (lf 123159866687688) (lf 846777889042399240) (lf 123159866687688) (lf 123159866687688)) (node (lf 2056315) (lf 909818389563260966) (lf 2056315) (lf 2056315))) (node (node (lf 33537050976269) (lf 8265042150715703230492) (lf 33537050976269) (lf 33537050976269)) (node (lf 516151) (lf 1098959680724262932) (lf 516151) (lf 516151)) (node (lf 53332555800657) (lf 6789149493632830849036) (lf 53332555800657) (lf 53332555800657)) (node (lf 17249050873) (lf 1098976173398556722) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630814725) (lf 3440955) (lf 972886377069412422) (lf 4630814725)) (node (lf 127005875364007) (lf 2064508) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132458688581) (lf 1004411581708681284) (lf 51132458688581) (lf 51132458688581)) (node (lf 1126030764498567338) (lf 828743702544842772) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 918813498284261508) (lf 3457383) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 29140480991253) (lf 117661435084876) (lf 29140480991253) (lf 29140480991253)) (node (lf 1522279352254513235) (lf 801722100888010760) (lf 1522279352254513235) (lf 1522279352254513235)) (node (lf 139104933028021) (lf 7969840206738331500580) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 85771907383428) (lf 100065222246416) (lf 85771907383428) (lf 85771907383428)) (node (lf 991289) (lf 122608700391432) (lf 991289) (lf 991289)) (node (lf 138003407855771) (lf 990895278289027080) (lf 138003407855771) (lf 138003407855771)) (node (lf 70926889558125) (lf 7453313361573549899818) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 103914654638229) (lf 138548935098396) (lf 103914654638229) (lf 103914654638229)) (node (lf 112163609419908) (lf 1098968476817285156) (lf 112163609419908) (lf 112163609419908)) (node (lf 876647) (lf 7305739392490930634764) (lf 876647) (lf 876647)) (node (lf 3285391) (lf 882806687403638840) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208351879) (lf 3260743) (lf 1098997064119550032) (lf 11208351879)) (node (lf 1342130966160039946) (lf 7600959377255090946100) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 121509793849541) (lf 1004421477447696454) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449731119) (lf 891794095449096212) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892722831) (lf 3309941) (lf 13892722831) (lf 13892722831)) (node (lf 134702591025331) (lf 131955220676686) (lf 134702591025331) (lf 134702591025331)) (node (lf 103367511432038939215151126) (lf 882795691481792520) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130791) (lf 90167201890340) (lf 16712130791) (lf 16712130791))) (node (node (lf 963870385950048390) (lf 9298086833846011674640) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 138001394393267) (lf 134148203733000) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725987057693) (lf 972888576092618760) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609606975676) (lf 1098971775352045610) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 270351) (lf 109963242962996) (lf 270351) (lf 270351)) (node (lf 118210990497927) (lf 1004403883919212594) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852564517) (lf 9002893890470824935436) (lf 7852564517) (lf 7852564517)) (node (lf 3178773) (lf 101162318168120) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2885787659) (lf 3260753) (lf 2885787659) (lf 2885787659)) (node (lf 16040452263) (lf 8855446060660679245876) (lf 16040452263) (lf 16040452263)) (node (lf 131405532717199) (lf 7248535632) (lf 131405532717199) (lf 131405532717199)) (node (lf 1657395039200723024) (lf 6789149506826970382372) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 10035389081661512728588) (lf 3359103) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 134702322458773) (lf 138552827412566) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798001593970114710) (lf 91266713174024) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259286072) (lf 7231952430489609371686) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 6107144219) (lf 109961632350236) (lf 6107144219) (lf 6107144219)) (node (lf 68723570810909) (lf 1098955282677751820) (lf 68723570810909) (lf 68723570810909)) (node (lf 1135030266232520908) (lf 6051198665889813790732) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2105591) (lf 8117414167024857743410) (lf 2105591) (lf 2105591))) (node (node (lf 1237135) (lf 136351656640566) (lf 1237135) (lf 1237135)) (node (lf 44535120437257) (lf 122607492759602) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023655) (lf 6789140490831622602772) (lf 2023655) (lf 2023655)) (node (lf 3408159) (lf 9002902924058358759484) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204363) (lf 3506479) (lf 9002920942854914785348) (lf 1204363)) (node (lf 12080947332) (lf 136353133035596) (lf 12080947332) (lf 12080947332)) (node (lf 129207314800843) (lf 882808885621547068) (lf 129207314800843) (lf 129207314800843)) (node (lf 136355549839560) (lf 7453286327881157722132) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 9887797112474236461066) (lf 3375457) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1089973376620331187) (lf 136352864600136) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 53331750395921) (lf 846753699786227720) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007157) (lf 7231952429390097743908) (lf 2007157) (lf 2007157))) (node (node (lf 14161240211) (lf 123154966773776) (lf 14161240211) (lf 14161240211)) (node (lf 828762948696850582) (lf 122605478772744) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 136354476007624) (lf 101160438923272) (lf 136354476007624) (lf 136354476007624)) (node (lf 16980599019) (lf 91266713518118) (lf 16980599019) (lf 16980599019))) (node (node (lf 85835946946058649289785356) (lf 8043699236229295472668) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 2105533) (lf 1004403882979688484) (lf 2105533) (lf 2105533)) (node (lf 106390194929471084095471648) (lf 7969741114352389636108) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249018097) (lf 972875383295377458) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11074183301) (lf 3309885) (lf 1098987168515063878) (lf 11074183301)) (node (lf 126456052375686) (lf 136354072559706) (lf 126456052375686) (lf 126456052375686)) (node (lf 51132458688525) (lf 945863680263340100) (lf 51132458688525) (lf 51132458688525)) (node (lf 13429788193594314408036) (lf 7453331363877431509012) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1171471) (lf 3309933) (lf 1171471) (lf 1171471)) (node (lf 33538930286613) (lf 136353133035596) (lf 33538930286613) (lf 33538930286613)) (node (lf 12470512453668972421138) (lf 891794094777597960) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 9298276040563618513076) (lf 7453367401470543560740) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 98966516703364) (lf 8265042144118633463824) (lf 98966516703364) (lf 98966516703364)) (node (lf 16711622837) (lf 122609103093768) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956933029675162) (lf 909834881834975240) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329235005) (lf 9002839863767970807850) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121508719763613) (lf 8855446047466539712540) (lf 121508719763613) (lf 121508719763613)) (node (lf 1630279) (lf 1004406082137194534) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 9002839847275296391180) (lf 1892581) (lf 1892581)) (node (lf 3457287) (lf 882806689282687032) (lf 3457287) (lf 3457287)))) (node (node (node (lf 13356032135) (lf 3162443) (lf 8117540285406610391122) (lf 13356032135)) (node (lf 102266259726474) (lf 112162266251316) (lf 102266259726474) (lf 102266259726474)) (node (lf 120960038027460) (lf 111057050402890) (lf 120960038027460) (lf 120960038027460)) (node (lf 16175194287) (lf 9002920916466635718676) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892706439) (lf 3424633) (lf 13892706439) (lf 13892706439)) (node (lf 99517816152213) (lf 8265105228598277226574) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748119) (lf 945846087204503560) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880247) (lf 972867686713983012) (lf 16577880247) (lf 16577880247))) (node (node (lf 3825377289) (lf 131951059927056) (lf 3825377289) (lf 3825377289)) (node (lf 102816351084699) (lf 801717703714160652) (lf 102816351084699) (lf 102816351084699)) (node (lf 105181121531399715726917660) (lf 118753162035208) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 1153060609204125884) (lf 7231952437086679138354) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 778267) (lf 117659824472116) (lf 778267) (lf 778267)) (node (lf 963883583378350214) (lf 882803389875388466) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1876133) (lf 9002920912068589207564) (lf 1876133) (lf 1876133)) (node (lf 3375385) (lf 9002983986652628320312) (lf 3375385) (lf 3375385)))) (node (node (node (lf 5033517067) (lf 3227987) (lf 5033517067) (lf 5033517067)) (node (lf 1433745) (lf 136351656640566) (lf 1433745) (lf 1433745)) (node (lf 1071978770998018190) (lf 1004423677276291154) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1990771) (lf 7969741127546529169444) (lf 1990771) (lf 1990771))) (node (node (lf 10805715085) (lf 3473791) (lf 10805715085) (lf 10805715085)) (node (lf 9002857884217955877012) (lf 138553095848026) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973401673) (lf 882798990016725000) (lf 5973401673) (lf 5973401673)) (node (lf 16712130777) (lf 9002839861568947552294) (lf 16712130777) (lf 16712130777))) (node (node (lf 10537361547) (lf 136349911810076) (lf 10537361547) (lf 10537361547)) (node (lf 1423205656064065564) (lf 846758098034458644) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 1135028616763637916) (lf 7231790286609372577804) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2056431) (lf 7453367409167124955186) (lf 2056431) (lf 2056431))) (node (node (lf 1318945) (lf 1523770) (lf 1318945) (lf 1318945)) (node (lf 12101460473106039078920) (lf 1004410481391730744) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16040911015) (lf 7969732111551181389844) (lf 16040911015) (lf 16040911015)) (node (lf 3522847) (lf 990895278289190972) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 90117) (lf 3326245) (lf 9002983988851651575868) (lf 90117)) (node (lf 794657) (lf 1638472) (lf 794657) (lf 794657)) (node (lf 118760746303684) (lf 122607895183416) (lf 118760746303684) (lf 118760746303684)) (node (lf 16175128777) (lf 747678907372978196) (lf 16175128777) (lf 16175128777))) (node (node (lf 11476787339) (lf 3277145) (lf 11476787339) (lf 11476787339)) (node (lf 32439150206995) (lf 112163608428616) (lf 32439150206995) (lf 32439150206995)) (node (lf 44535523155985) (lf 1098997064119607384) (lf 44535523155985) (lf 44535523155985)) (node (lf 7718199347) (lf 7453250307880231714852) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570207763) (lf 85771570872336) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407855638) (lf 8265123247394833252438) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901705) (lf 828760191729549320) (lf 8120901705) (lf 8120901705)) (node (lf 16712114393) (lf 846767996659007526) (lf 16712114393) (lf 16712114393))) (node (node (lf 12550627467) (lf 9297969746852769595420) (lf 12550627467) (lf 12550627467)) (node (lf 139100906021021) (lf 1004418175557320724) (lf 139100906021021) (lf 139100906021021)) (node (lf 778327) (lf 9002677717688710758412) (lf 778327) (lf 778327)) (node (lf 1153058960071049438) (lf 891810588123512882) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 2483101701) (lf 3309875) (lf 1098986069003206724) (lf 2483101701)) (node (lf 1368103) (lf 136353267253326) (lf 1368103) (lf 1368103)) (node (lf 1053962173263995018) (lf 1004421476776607804) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 7315742763) (lf 6936804515414115024916) (lf 7315742763) (lf 7315742763))) (node (node (lf 112710479093899) (lf 3514795) (lf 112710479093899) (lf 112710479093899)) (node (lf 33538930286643) (lf 8265123239698251857992) (lf 33538930286643) (lf 33538930286643)) (node (lf 62128917192721) (lf 972854491231649800) (lf 62128917192721) (lf 62128917192721)) (node (lf 13724918087124272316468) (lf 7969822192339821985828) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 29139004465171) (lf 7379508356586416799760) (lf 29139004465171) (lf 29139004465171)) (node (lf 1515577) (lf 122607492284424) (lf 1515577) (lf 1515577)) (node (lf 121510733439179) (lf 1098979471933243400) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250203) (lf 6789203553321033809962) (lf 16846250203) (lf 16846250203))) (node (node (lf 86322065875085) (lf 113260167282716) (lf 86322065875085) (lf 86322065875085)) (node (lf 1459221259950293061) (lf 90165322702884) (lf 1459221259950293061) (lf 1459221259950293061)) (node (lf 1013431976714764448) (lf 7231925394598193938444) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2105569) (lf 846777890384609336) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1006706695) (lf 3227973) (lf 8117540281008563880010) (lf 1006706695)) (node (lf 3825508361) (lf 136355548954736) (lf 3825508361) (lf 3825508361)) (node (lf 59929625501773) (lf 107759388057668) (lf 59929625501773) (lf 59929625501773)) (node (lf 7584211051) (lf 846758101054357524) (lf 7584211051) (lf 7584211051))) (node (node (lf 5301723147) (lf 3457393) (lf 5301723147) (lf 5301723147)) (node (lf 33538661720085) (lf 9298140910026889052236) (lf 33538661720085) (lf 33538661720085)) (node (lf 119861130453138) (lf 81371108376584) (lf 119861130453138) (lf 119861130453138)) (node (lf 2023543) (lf 891802891542118436) (lf 2023543) (lf 2023543))) (node (node (lf 5838659591) (lf 8265060158517142978576) (lf 5838659591) (lf 5838659591)) (node (lf 67624059232299) (lf 118753161895944) (lf 67624059232299) (lf 67624059232299)) (node (lf 68725987057755) (lf 107759387836424) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067245757) (lf 7969876238833885413418) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6936696433977169445004) (lf 113261375242286) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12027736546106405347334) (lf 1098969576328912934) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1990891) (lf 9002857861673805905932) (lf 1990891) (lf 1990891)) (node (lf 3326221) (lf 9002902921859335503928) (lf 3326221) (lf 3326221)))) (node (node (node (lf 139273) (lf 3342667) (lf 139273) (lf 139273)) (node (lf 1433647) (lf 9298086853637220974644) (lf 1433647) (lf 1433647)) (node (lf 44535523139655) (lf 122609103372362) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040714415) (lf 9002956945263654748180) (lf 16040714415) (lf 16040714415))) (node (node (lf 44531361898509) (lf 3219847) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702859493557) (lf 9298167932724164952142) (lf 134702859493557) (lf 134702859493557)) (node (lf 118211661586583) (lf 801731996492808200) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 7231889380094826070054) (lf 2039929) (lf 2039929))) (node (node (lf 10330573015638220111880) (lf 8265123208911926280208) (lf 10330573015638220111880) (lf 10330573015638220111880)) (node (lf 1126003273486450858) (lf 891789698409218060) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 139103053766861) (lf 115455969345544) (lf 139103053766861) (lf 139103053766861)) (node (lf 1007711) (lf 9002839868166017318962) (lf 1007711) (lf 1007711))) (node (node (lf 1319067) (lf 138550545711156) (lf 1319067) (lf 1319067)) (node (lf 44535120453701) (lf 122607492530226) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927751) (lf 8117540246923703418892) (lf 7449927751) (lf 7449927751)) (node (lf 3375389) (lf 7453367414664683094076) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 155659) (lf 3522857) (lf 7969885260326791331908) (lf 155659)) (node (lf 15100813469) (lf 136352864600136) (lf 15100813469) (lf 15100813469)) (node (lf 12175328513094859710474) (lf 1004423675531460664) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 16711983305) (lf 6789167512429386874900) (lf 16711983305) (lf 16711983305))) (node (node (lf 13624500363) (lf 3178845) (lf 13624500363) (lf 13624500363)) (node (lf 102816619602099) (lf 8043708267617806041160) (lf 102816619602099) (lf 102816619602099)) (node (lf 62128917192783) (lf 1098999263142862940) (lf 62128917192783) (lf 62128917192783)) (node (lf 16443662515) (lf 6936777502612443775012) (lf 16443662515) (lf 16443662515))) (node (node (lf 10134659219) (lf 98965710602256) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669491) (lf 9150593986731289870426) (lf 135802102669491) (lf 135802102669491)) (node (lf 136903762043081) (lf 972875381952888840) (lf 136903762043081) (lf 136903762043081)) (node (lf 17249018041) (lf 882796793678037030) (lf 17249018041) (lf 17249018041))) (node (node (lf 1286173) (lf 7600959364060951412764) (lf 1286173) (lf 1286173)) (node (lf 139100905971869) (lf 81371108728852) (lf 139100905971869) (lf 139100905971869)) (node (lf 1827031) (lf 7453223273088327909388) (lf 1827031) (lf 1827031)) (node (lf 8658034801) (lf 972875381953134642) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4630618117) (lf 3506487) (lf 9002983993249698086980) (lf 4630618117)) (node (lf 56628003266567) (lf 1835104) (lf 56628003266567) (lf 56628003266567)) (node (lf 51132727140427) (lf 103361341546556) (lf 51132727140427) (lf 51132727140427)) (node (lf 16846250187) (lf 828743700665794580) (lf 16846250187) (lf 16846250187))) (node (node (lf 112710479093893) (lf 3260771) (lf 112710479093893) (lf 112710479093893)) (node (lf 33538661834789) (lf 8265069198701746569292) (lf 33538661834789) (lf 33538661834789)) (node (lf 101553901350691461298487312) (lf 738671705165299720) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 136905641320629) (lf 7231970443788607258660) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 99516339626131) (lf 8855247882485865283600) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120639543) (lf 103360468844552) (lf 8120639543) (lf 8120639543)) (node (lf 138003542139035) (lf 103359462211592) (lf 138003542139035) (lf 138003542139035)) (node (lf 2072701) (lf 7969795174040592597034) (lf 2072701) (lf 2072701))) (node (node (lf 121506572230797) (lf 119857237147676) (lf 121506572230797) (lf 121506572230797)) (node (lf 1459221259950268420) (lf 990882084351082532) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 843877) (lf 801717706734059532) (lf 843877) (lf 843877)) (node (lf 3227907) (lf 9002857885863061717048) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4764852231) (lf 3162439) (lf 990907372917112912) (lf 4764852231)) (node (lf 1400875) (lf 7379517383576880857140) (lf 1400875) (lf 1400875)) (node (lf 51132458639373) (lf 108858027147334) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449960527) (lf 7969876226739257507860) (lf 7449960527) (lf 7449960527))) (node (node (lf 9731956875) (lf 3178869) (lf 9731956875) (lf 9731956875)) (node (lf 103916265447603) (lf 117661569302606) (lf 103916265447603) (lf 103916265447603)) (node (lf 1761367) (lf 801730896981164040) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 945846087204864036) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282159239) (lf 8265069165716397735952) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550600218) (lf 122610311200776) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605853) (lf 108858899480584) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224522429) (lf 972870983906623530) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8117414155484147122316) (lf 138550143057966) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 127007486189767) (lf 93464864358442) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315693637) (lf 7969876222341210996748) (lf 7315693637) (lf 7315693637)) (node (lf 3457297) (lf 945857082321141816) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1138699) (lf 3178833) (lf 1138699) (lf 1138699)) (node (lf 11745452175) (lf 131953475846196) (lf 11745452175) (lf 11745452175)) (node (lf 100949364644900102929432590) (lf 122610042732624) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 70926084186193) (lf 990873289130475540) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10035172900632860393480) (lf 3441021) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 103915996881045) (lf 123159664394326) (lf 103915996881045) (lf 103915996881045)) (node (lf 8191327264458147414166) (lf 91264834125832) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528305946681) (lf 801731998506172454) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10330573028833030733832) (lf 9150666003643397701648) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 33539064504349) (lf 1004423672578670604) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709890863261) (lf 120953527566344) (lf 123709890863261) (lf 123709890863261)) (node (lf 909375) (lf 846774591849726002) (lf 909375) (lf 909375))) (node (node (lf 1269911) (lf 117659958689846) (lf 1269911) (lf 1269911)) (node (lf 44535120453641) (lf 1004423675128807474) (lf 44535120453641) (lf 44535120453641)) (node (lf 6912794663) (lf 1098955282677858316) (lf 6912794663) (lf 6912794663)) (node (lf 3490077) (lf 882808888305942588) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204357) (lf 3309867) (lf 7969903274725300846660) (lf 1204357)) (node (lf 1351717) (lf 117661435084876) (lf 1351717) (lf 1351717)) (node (lf 129206509478091) (lf 1098979471933300792) (lf 129206509478091) (lf 129206509478091)) (node (lf 131956832239816) (lf 6789203541226405904404) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 9887580933094851559428) (lf 3293533) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 133603213615283) (lf 119860189937736) (lf 133603213615283) (lf 133603213615283)) (node (lf 62127843418185) (lf 738667307118723080) (lf 62127843418185) (lf 62127843418185)) (node (lf 16846315699) (lf 8117369123332002562084) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013723795) (lf 112159850332176) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418983) (lf 122610311200831) (lf 135801968418983) (lf 135801968418983)) (node (lf 136354476007638) (lf 882806686598234120) (lf 136354476007638) (lf 136354476007638)) (node (lf 8389615707) (lf 909818391442309158) (lf 8389615707) (lf 8389615707))) (node (node (lf 51129237020685) (lf 9150485866255372320796) (lf 51129237020685) (lf 51129237020685)) (node (lf 516143) (lf 1099000914557960212) (lf 516143) (lf 516143)) (node (lf 70925010313297) (lf 7231871351402665394188) (lf 70925010313297) (lf 70925010313297)) (node (lf 17249050865) (lf 945853785531105330) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 10000375941) (lf 3506491) (lf 108858899562566) (lf 10000375941)) (node (lf 100067236438150) (lf 119861129461846) (lf 100067236438150) (lf 100067236438150)) (node (lf 59928551710789) (lf 909834883244310596) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722712141) (lf 9002839851673342902292) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 918820095555379338) (lf 3178861) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 64324987412517) (lf 119860458373196) (lf 64324987412517) (lf 64324987412517)) (node (lf 1522266157846519826) (lf 828743699054886920) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 136905641205941) (lf 8117414159328276348964) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 98966516703378) (lf 7527172381168909221904) (lf 98966516703378) (lf 98966516703378)) (node (lf 12416639157) (lf 108858027065352) (lf 12416639157) (lf 12416639157)) (node (lf 138003407790235) (lf 103361341259784) (lf 138003407790235) (lf 138003407790235)) (node (lf 70926889558077) (lf 828755795293700138) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 121506840682645) (lf 8265105201110486532124) (lf 121506840682645) (lf 121506840682645)) (node (lf 1026932878649892996) (lf 1099000915631702052) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 942183) (lf 828739302619283468) (lf 942183) (lf 942183)) (node (lf 3293443) (lf 7748515317645549535288) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355835527) (lf 3293511) (lf 120953527566416) (lf 13355835527)) (node (lf 1342130966965346314) (lf 109963242962996) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 112713566560397) (lf 990900776048754758) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194347) (lf 891794097328144404) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222795) (lf 3342709) (lf 11745222795) (lf 11745222795)) (node (lf 103915996995749) (lf 136353267253326) (lf 103915996995749) (lf 103915996995749)) (node (lf 103367511432038939215052822) (lf 891802890870751240) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130775) (lf 1098968476817162276) (lf 16712130775) (lf 16712130775))) (node (node (lf 1543675913) (lf 117657408552976) (lf 1543675913) (lf 1543675913)) (node (lf 103916399583387) (lf 134148203995144) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718491165) (lf 111057922768904) (lf 68725718491165) (lf 68725718491165)) (node (lf 9445872513900345000124) (lf 8117540263416377835562) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 778273) (lf 112162266251316) (lf 778273) (lf 778273)) (node (lf 127008023109831) (lf 846774590708875314) (lf 127008023109831) (lf 127008023109831)) (node (lf 6778560549) (lf 909804095912099852) (lf 6778560549) (lf 6778560549)) (node (lf 3277077) (lf 1098979471933440056) (lf 3277077) (lf 3277077)))) (node (node (node (lf 5033271307) (lf 3342673) (lf 5033271307) (lf 5033271307)) (node (lf 131403384971407) (lf 113261912113206) (lf 131403384971407) (lf 131403384971407)) (node (lf 1071978770998051014) (lf 14966161488) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1657395039200706640) (lf 6936723459416915230756) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 10035389081661512728584) (lf 3383707) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 9002857885867424759972) (lf 123159932829786) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777753) (lf 1098969576328445960) (lf 1777753) (lf 1777753)) (node (lf 13872528070710125068344) (lf 828753596270444582) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 3959644179) (lf 1277980) (lf 3959644179) (lf 3959644179)) (node (lf 1423171021246464028) (lf 1004392886789505044) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 1008927827197264028) (lf 6567707499954620760076) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 2105583) (lf 846774593728774194) (lf 2105583) (lf 2105583))) (node (node (lf 1826967) (lf 138550679928886) (lf 1826967) (lf 1826967)) (node (lf 48933166948361) (lf 1099000916571226162) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892551) (lf 6936714443421567451156) (lf 1892551) (lf 1892551)) (node (lf 3440927) (lf 7969903270327254335548) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 80273610948740) (lf 3522863) (lf 945863679390908484) (lf 80273610948740)) (node (lf 15302295717) (lf 138552156323916) (lf 15302295717) (lf 15302295717)) (node (lf 120410416439435) (lf 882808887433527356) (lf 120410416439435) (lf 120410416439435)) (node (lf 1925227) (lf 801722102901522452) (lf 1925227) (lf 1925227))) (node (node (lf 9887797112474035109892) (lf 3408225) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1089971177462849682) (lf 138551887888456) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 62127843418129) (lf 882782497342062600) (lf 62127843418129) (lf 62127843418129)) (node (lf 68727597867123) (lf 7305739405685070168100) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14161436819) (lf 131951059927056) (lf 14161436819) (lf 14161436819)) (node (lf 1107986675685277862) (lf 90166329114632) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1794139) (lf 945857082320945160) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 1098969576328790054) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127537679366701088780) (lf 8265060165114212745244) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1515681) (lf 1004406082002976804) (lf 1515681) (lf 1515681)) (node (lf 106390194929471083827036192) (lf 747674511205515276) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 17249018081) (lf 9002983983354093436978) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 972888576092667978) (lf 13221666949)) (node (lf 1035927981531652230) (lf 138553095848026) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 59928551710733) (lf 972885278027612228) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429734148749317144652) (lf 846758099175309332) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1140973579) (lf 3342701) (lf 1140973579) (lf 1140973579)) (node (lf 64325524332597) (lf 138552156323916) (lf 64325524332597) (lf 64325524332597)) (node (lf 133605361377491) (lf 909808493555515400) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135043461982863540) (lf 882795692287361060) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1237015) (lf 8855337954478412857360) (lf 1237015) (lf 1237015)) (node (lf 136351858475188) (lf 6375997448) (lf 136351858475188) (lf 136351858475188)) (node (lf 9224371956933029609626) (lf 107757508788232) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68726792364093) (lf 7231970447087142141994) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 103914386137229) (lf 9298167905236374257692) (lf 103914386137229) (lf 103914386137229)) (node (lf 47834058006599) (lf 882796792805621798) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925349) (lf 7231970430594467725324) (lf 1925349) (lf 1925349)) (node (lf 3178765) (lf 9002893914660080746552) (lf 3178765) (lf 3178765)))) (node (node (node (lf 891803995751956615) (lf 3195211) (lf 990910672525819992) (lf 891803995751956615)) (node (lf 128655344124075) (lf 9298077846437966217268) (lf 128655344124075) (lf 128655344124075)) (node (lf 112713499443340) (lf 122609103142986) (lf 112713499443340) (lf 112713499443340)) (node (lf 16040943823) (lf 972858889278717972) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892968591) (lf 3449251) (lf 13892968591) (lf 13892968591)) (node (lf 134702322573477) (lf 8265123242996786741326) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804250415303) (lf 972867685371379720) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781975) (lf 9002983975657512042532) (lf 16577781975) (lf 16577781975))) (node (node (lf 5972860937) (lf 136349106503696) (lf 5972860937) (lf 5972860937)) (node (lf 138001260109995) (lf 1004400582834143244) (lf 138001260109995) (lf 138001260109995)) (node (lf 12839492374438441746460) (lf 120952453726216) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 1056887) (lf 828760193340211250) (lf 1056887) (lf 1056887))) (node (node (lf 188431) (lf 119858847760436) (lf 188431) (lf 188431)) (node (lf 1035941177416278150) (lf 891810589130145842) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16443547845) (lf 972854491232206860) (lf 16443547845) (lf 16443547845)) (node (lf 3408153) (lf 990893080339775544) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9597722763) (lf 3277139) (lf 9597722763) (lf 9597722763)) (node (lf 1974447) (lf 8265123229802647207990) (lf 1974447) (lf 1974447)) (node (lf 8781650092016033906830) (lf 115455969452114) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986913395) (lf 8117315080136474017828) (lf 7986913395) (lf 7986913395))) (node (node (lf 87970662170764) (lf 3506559) (lf 87970662170764) (lf 87970662170764)) (node (lf 9002857885867424645268) (lf 131956428636256) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8120901719) (lf 93463857414152) (lf 8120901719) (lf 8120901719)) (node (lf 16712130745) (lf 7231970444888118886438) (lf 16712130745) (lf 16712130745))) (node (node (lf 12550643867) (lf 138548935098396) (lf 12550643867) (lf 12550643867)) (node (lf 12685107381) (lf 846758100181942292) (lf 12685107381) (lf 12685107381)) (node (lf 1135030266232406172) (lf 7453151215494289850380) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 2056415) (lf 882803388868755506) (lf 2056415) (lf 2056415))) (node (node (lf 270365) (lf 123157785346106) (lf 270365) (lf 270365)) (node (lf 119310502125765) (lf 1004411580903374904) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577781959) (lf 738671709997269012) (lf 16577781959) (lf 16577781959)) (node (lf 3178789) (lf 103361341423676) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 155653) (lf 3424553) (lf 9003002003250161090620) (lf 155653)) (node (lf 6509830161) (lf 119860189937736) (lf 6509830161) (lf 6509830161)) (node (lf 1663051) (lf 1004418177973239864) (lf 1663051) (lf 1663051)) (node (lf 16711999689) (lf 7969741118750436147220) (lf 16711999689) (lf 16711999689))) (node (node (lf 13624270987) (lf 3391835) (lf 13624270987) (lf 13624270987)) (node (lf 11289920813158069854226) (lf 8265060189303468556360) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 53331750412361) (lf 1099000919121363032) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577896691) (lf 765702101975515172) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422740499) (lf 8264843985735028801552) (lf 3422740499) (lf 3422740499)) (node (lf 93696104730989123407757334) (lf 8855446079352376918102) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12691900407449987498056) (lf 846774590507466760) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16712114361) (lf 9002857875967457067046) (lf 16712114361) (lf 16712114361))) (node (node (lf 14698111115) (lf 7379517370382741323804) (lf 14698111115) (lf 14698111115)) (node (lf 12685058205) (lf 972858889748545556) (lf 12685058205) (lf 12685058205)) (node (lf 778319) (lf 6789140486433576091660) (lf 778319) (lf 778319)) (node (lf 8658067577) (lf 891810590002561074) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630585349) (lf 3326259) (lf 7969939303522319876164) (lf 4630585349)) (node (lf 3691372583) (lf 138552290541646) (lf 3691372583) (lf 3691372583)) (node (lf 1053962173398212746) (lf 990895278490615868) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7181262891) (lf 7231952420594004721684) (lf 7181262891) (lf 7181262891))) (node (node (lf 86321394720901) (lf 3539297) (lf 86321394720901) (lf 86321394720901)) (node (lf 31339638579237) (lf 8855446071655795523656) (lf 31339638579237) (lf 31339638579237)) (node (lf 101553901350691461298487368) (lf 990868890009567240) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 13724936101522781798452) (lf 8117396144929766834212) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1946329093) (lf 7600869285471334072336) (lf 1946329093) (lf 1946329093)) (node (lf 3825655861) (lf 101159298072584) (lf 3825655861) (lf 3825655861)) (node (lf 138003542139091) (lf 882808885621522440) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250171) (lf 6936777505910978658346) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914386186389) (lf 8265069172313467502620) (lf 103914386186389) (lf 103914386186389)) (node (lf 1459208065542299652) (lf 90166329475108) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 9445746397716005191840) (lf 7305712370893166362636) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3162371) (lf 7969840217733447778360) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1543577607) (lf 3260741) (lf 990902975944425546) (lf 1543577607)) (node (lf 162731479318564) (lf 138555109113976) (lf 162731479318564) (lf 162731479318564)) (node (lf 51132727140365) (lf 122608700719172) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584211047) (lf 9002857866071852417044) (lf 7584211047) (lf 7584211047))) (node (node (lf 3154239495) (lf 3482023) (lf 3154239495) (lf 3154239495)) (node (lf 64325524299813) (lf 8855446073854818779212) (lf 64325524299813) (lf 64325524299813)) (node (lf 133055269986450) (lf 1098959680723648520) (lf 133055269986450) (lf 133055269986450)) (node (lf 8121147495) (lf 7969885242734605287460) (lf 8121147495) (lf 8121147495))) (node (node (lf 5838921751) (lf 8855355968876922372112) (lf 5838921751) (lf 5838921751)) (node (lf 32439015923739) (lf 118753631862792) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555816989) (lf 1098986069003108360) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067049149) (lf 882798992701292586) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8117288054694580748428) (lf 1425454) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12027736550504451858438) (lf 1099000915765919782) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 133056612319460) (lf 7453367388276404027404) (lf 133056612319460) (lf 133056612319460)) (node (lf 3375377) (lf 909828285167910968) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4899086345) (lf 3359055) (lf 4899086345) (lf 4899086345)) (node (lf 11142328850567594852366) (lf 117659824472116) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 61028331806791) (lf 1098989367538212938) (lf 61028331806791) (lf 61028331806791)) (node (lf 8855513644349823500462) (lf 8117540251321749930004) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 18143082815497) (lf 3375485) (lf 18143082815497) (lf 18143082815497)) (node (lf 101716973625493) (lf 9150666037728258162766) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116164759) (lf 828753594659684360) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528440393817) (lf 765703201487142950) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10330573028833030750228) (lf 8855446040869469945872) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 1126003273486450842) (lf 76972189941772) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 121510733389981) (lf 990910671452045320) (lf 121510733389981) (lf 121510733389981)) (node (lf 974959) (lf 7231970451485188653106) (lf 974959) (lf 974959))) (node (node (lf 1319063) (lf 109963377180726) (lf 1319063) (lf 1319063)) (node (lf 48933166964805) (lf 1004418177570586674) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449927719) (lf 972854492574449676) (lf 7449927719) (lf 7449927719)) (node (lf 3391773) (lf 882808886426894396) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1161938600137375748) (lf 3162411) (lf 891820485607211076) (lf 1161938600137375748)) (node (lf 1319057) (lf 138551887888456) (lf 1319057) (lf 1319057)) (node (lf 12175328519691929477130) (lf 101162318028856) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 16712081609) (lf 6936741465019331723284) (lf 16712081609) (lf 16712081609))) (node (node (lf 1155085) (lf 3195229) (lf 1155085) (lf 1155085)) (node (lf 100617462112403) (lf 8265069196502723313736) (lf 100617462112403) (lf 100617462112403)) (node (lf 53331750412305) (lf 1099000919389798492) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880275) (lf 7231925407792333471780) (lf 16577880275) (lf 16577880275))) (node (node (lf 10403094675) (lf 100065222246416) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 9298167939321234718810) (lf 101717107859607) (lf 101717107859607)) (node (lf 136904298930377) (lf 97863783038984) (lf 136904298930377) (lf 136904298930377)) (node (lf 16711884985) (lf 9002893904764476096550) (lf 16711884985) (lf 16711884985))) (node (node (lf 15944730714125) (lf 109961632350236) (lf 15944730714125) (lf 15944730714125)) (node (lf 1135011022429913244) (lf 81371108990996) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1827023) (lf 738667310071709708) (lf 1827023) (lf 1827023)) (node (lf 8658034785) (lf 990889780731052082) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2483200005) (lf 3359035) (lf 990899677409542212) (lf 2483200005)) (node (lf 56628540137479) (lf 1966192) (lf 56628540137479) (lf 56628540137479)) (node (lf 59928820162635) (lf 1099000917242314812) (lf 59928820162635) (lf 59928820162635)) (node (lf 16846250155) (lf 7969822183543728963604) (lf 16846250155) (lf 16846250155))) (node (node (lf 702640716170477700) (lf 3309923) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 33538661834773) (lf 8855365009061525962828) (lf 33538661834773) (lf 33538661834773)) (node (lf 101553901350691461164236816) (lf 747678904554258440) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 139104664576181) (lf 7453331372673524531236) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99516339626117) (lf 9297969740255699828752) (lf 99516339626117) (lf 99516339626117)) (node (lf 466997) (lf 122608163454984) (lf 466997) (lf 466997)) (node (lf 138003407855819) (lf 945859281344233480) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732084845) (lf 9002812842170206535722) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 121508719730843) (lf 123155772080156) (lf 121508719730843) (lf 121508719730843)) (node (lf 112713432342661) (lf 1004423674189283364) (lf 112713432342661) (lf 112713432342661)) (node (lf 876645) (lf 9002812825677532119052) (lf 876645) (lf 876645)) (node (lf 3252619) (lf 7305793459875714990136) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4765048839) (lf 3211591) (lf 990910671452045392) (lf 4765048839)) (node (lf 58827831894059) (lf 100067638165556) (lf 58827831894059) (lf 58827831894059)) (node (lf 59928551661581) (lf 945864779774967878) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449927759) (lf 882786898073387028) (lf 7449927759) (lf 7449927759))) (node (node (lf 9731956871) (lf 3228021) (lf 9731956871) (lf 9731956871)) (node (lf 101716973740197) (lf 119860592590926) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106587207) (lf 828752495148040200) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986667575) (lf 972867685371740196) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642887) (lf 8855364976076177129488) (lf 14429642887) (lf 14429642887)) (node (lf 103916399648939) (lf 7248535560) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057741) (lf 1098987168514752520) (lf 68725987057741) (lf 68725987057741)) (node (lf 139104664395965) (lf 990885382684540970) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8117414157133615890572) (lf 100067638165556) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 113812943986823) (lf 1004423674591936554) (lf 113812943986823) (lf 113812943986823)) (node (lf 7315693605) (lf 8117450174931155845132) (lf 7315693605) (lf 7315693605)) (node (lf 3490065) (lf 972878680488017976) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1006739467) (lf 3211601) (lf 1006739467) (lf 1006739467)) (node (lf 16040452267) (lf 138550545711156) (lf 16040452267) (lf 16040452267)) (node (lf 131405532717255) (lf 120952655151184) (lf 131405532717255) (lf 131405532717255)) (node (lf 1657395039200723052) (lf 9003001981259928535060) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 82209907356971112272592904) (lf 3506557) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 134702859460773) (lf 131955757547606) (lf 134702859460773) (lf 134702859460773)) (node (lf 9076798002144061571222) (lf 972868784883023880) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643749955258445950812216) (lf 9002812839971183280166) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1269787) (lf 9298239956233342550032) (lf 1269787) (lf 1269787)) (node (lf 68723570860085) (lf 76973062479884) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103322218653) (lf 1098999263142838280) (lf 139103322218653) (lf 139103322218653)) (node (lf 115457138689183988937637950) (lf 7748479285549995622450) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269903) (lf 119858981978166) (lf 1269903) (lf 1269903)) (node (lf 48933166964745) (lf 97863783145522) (lf 48933166964745) (lf 48933166964745)) (node (lf 13208400242012120989734) (lf 6125057704176870785044) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3522845) (lf 9002893916859104002108) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138823) (lf 3326251) (lf 8117477227315245695044) (lf 1138823)) (node (lf 6778429477) (lf 123158993305676) (lf 6778429477) (lf 6778429477)) (node (lf 113813212455051) (lf 1098979471933562936) (lf 113813212455051) (lf 113813212455051)) (node (lf 136354878750920) (lf 6936777493816350752788) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 81000833945388945089052676) (lf 3342685) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102816619585683) (lf 123158724870216) (lf 102816619585683) (lf 102816619585683)) (node (lf 44535388905489) (lf 801717702841434120) (lf 44535388905489) (lf 44535388905489)) (node (lf 16309182643) (lf 9002812838871671652388) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161207443) (lf 113259361976336) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418967) (lf 122604941836296) (lf 135801968418967) (lf 135801968418967)) (node (lf 136354006221000) (lf 891813885987192840) (lf 136354006221000) (lf 136354006221000)) (node (lf 8389615675) (lf 945847186716491814) (lf 8389615675) (lf 8389615675))) (node (node (lf 51131384569877) (lf 9298059818845317169180) (lf 51131384569877) (lf 51131384569877)) (node (lf 1548473) (lf 1004393987374891044) (lf 1548473) (lf 1548473)) (node (lf 106389051217826615441096736) (lf 7453232280287582666764) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 17249050849) (lf 9002956961756329164850) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11074117765) (lf 3178813) (lf 1098987168514834502) (lf 11074117765)) (node (lf 126456052433063) (lf 123159664394326) (lf 126456052433063) (lf 126456052433063)) (node (lf 42336231399437) (lf 107757508788287) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930637) (lf 7231970434992514236436) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 918820095354028164) (lf 3244397) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 64324987412501) (lf 123158993305676) (lf 64324987412501) (lf 64324987412501)) (node (lf 1522279351986053138) (lf 846758097832804360) (lf 1522279351986053138) (lf 1522279351986053138)) (node (lf 139104664461493) (lf 9002857874867945439268) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 98966046916740) (lf 7600959357463881646096) (lf 98966046916740) (lf 98966046916740)) (node (lf 136901614297269) (lf 122608834625544) (lf 136901614297269) (lf 136901614297269)) (node (lf 9224371956933029675210) (lf 1098981670956531720) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329366109) (lf 7748461266753439596586) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 103914654638221) (lf 8265123215508996046876) (lf 103914654638221) (lf 103914654638221)) (node (lf 125357748953220) (lf 1004400584578973734) (lf 125357748953220) (lf 125357748953220)) (node (lf 942187) (lf 7969822179145682452492) (lf 942187) (lf 942187)) (node (lf 3318163) (lf 7969876246530466807864) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208417415) (lf 3342663) (lf 1098999263142838352) (lf 11208417415)) (node (lf 102816082649227) (lf 8265042163909842763828) (lf 102816082649227) (lf 102816082649227)) (node (lf 121509793849485) (lf 1004423676470984774) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175194343) (lf 9002902902068126203924) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892706443) (lf 3252619) (lf 13892706443) (lf 13892706443)) (node (lf 103915996995733) (lf 138552290541646) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311441748167) (lf 909817289648668680) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130743) (lf 7969939285930133831716) (lf 16712130743) (lf 16712130743))) (node (node (lf 5972877333) (lf 119856431841296) (lf 5972877333) (lf 5972877333)) (node (lf 138001394393259) (lf 134155384815624) (lf 138001394393259) (lf 138001394393259)) (node (lf 12839492374438441861196) (lf 1098989367538040840) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 1153060609606779068) (lf 1098971775352274986) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 221207) (lf 113261777895476) (lf 221207) (lf 221207)) (node (lf 118211393151111) (lf 846774592856358962) (lf 118211393151111) (lf 118211393151111)) (node (lf 2007269) (lf 8117477196528920117260) (lf 2007269) (lf 2007269)) (node (lf 3293461) (lf 7969939296925250109496) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2885804043) (lf 3162451) (lf 2885804043) (lf 2885804043)) (node (lf 131403384938639) (lf 119858981978166) (lf 131403384938639) (lf 131403384938639)) (node (lf 999912930287337614) (lf 134148203995216) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1974511) (lf 7231871364596804927524) (lf 1974511) (lf 1974511))) (node (node (lf 10035389081661512712200) (lf 3408255) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 9002857885867424759956) (lf 131956025983066) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526963769431) (lf 828755793682972680) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130805) (lf 7969822193439333613606) (lf 16712130805) (lf 16712130805))) (node (node (lf 6107389979) (lf 119857237147676) (lf 6107389979) (lf 6107389979)) (node (lf 1423205656064114740) (lf 1004400583371014164) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1135030266232520860) (lf 6789068428839538032652) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105567) (lf 9002857882564526833714) (lf 2105567) (lf 2105567))) (node (node (lf 1826959) (lf 109963645616186) (lf 1826959) (lf 1826959)) (node (lf 48933703852041) (lf 1004406083345154104) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892519) (lf 7231862348601457147924) (lf 1892519) (lf 1892519)) (node (lf 3473695) (lf 9002920938456868274236) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1089541) (lf 3162419) (lf 972885277557784644) (lf 1089541)) (node (lf 15302172804) (lf 1687630) (lf 15302172804) (lf 15302172804)) (node (lf 1053962173398221003) (lf 891816086688284732) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 7449976939) (lf 8117369114535909539860) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887797112474236461060) (lf 3440993) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1089973376486105234) (lf 8043744296414825070664) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 62128917192777) (lf 909804095508938760) (lf 62128917192777) (lf 62128917192777)) (node (lf 68727597867061) (lf 7453313358275015016484) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7748434236364146507923) (lf 136349106503696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107986675685277846) (lf 122606552645640) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 51133398278219) (lf 972878680487821320) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 8117540261217354580006) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127663781805736280084) (lf 8855355975473992138780) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 2105529) (lf 882795693293994020) (lf 2105529) (lf 2105529)) (node (lf 141302345474265) (lf 7231889365801174908940) (lf 141302345474265) (lf 141302345474265)) (node (lf 2105593) (lf 990889781804892210) (lf 2105593) (lf 2105593)))) (node (node (node (lf 13221798021) (lf 3547567) (lf 990902974870585418) (lf 13221798021)) (node (lf 3825524773) (lf 131956428636256) (lf 3825524773) (lf 3825524773)) (node (lf 51132727140421) (lf 1004421477313478724) (lf 51132727140421) (lf 51132727140421)) (node (lf 13429788193594314408012) (lf 7748479269057321205780) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 1140973575) (lf 3285391) (lf 1140973575) (lf 1140973575)) (node (lf 31339638464533) (lf 8043744298613848326220) (lf 31339638464533) (lf 31339638464533)) (node (lf 120410953375891) (lf 81369229328392) (lf 120410953375891) (lf 120410953375891)) (node (lf 1117027414004498612) (lf 7969876235535350530084) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 188423) (lf 9150485859658302554128) (lf 188423) (lf 188423)) (node (lf 1531963) (lf 14965932040) (lf 1531963) (lf 1531963)) (node (lf 9224371956382669815962) (lf 945863679390810120) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419804) (lf 7969840210036866383914) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121506572181645) (lf 98967723868206) (lf 121506572181645) (lf 121506572181645)) (node (lf 56630687883271) (lf 1004421475300212774) (lf 56630687883271) (lf 56630687883271)) (node (lf 1990885) (lf 846753701128798220) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 891813886658396216) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1140924423) (lf 3244363) (lf 9003002018643323879512) (lf 1140924423)) (node (lf 128654538793098) (lf 113261777895476) (lf 128654538793098) (lf 128654538793098)) (node (lf 120960038027404) (lf 1004421477716131914) (lf 120960038027404) (lf 120960038027404)) (node (lf 16040943791) (lf 990873288056635412) (lf 16040943791) (lf 16040943791))) (node (node (lf 7600842263877932630150) (lf 3506553) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134702322573461) (lf 9150566958536455831630) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441649815) (lf 990882084149297160) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781943) (lf 9003001990056021557284) (lf 16577781943) (lf 16577781943))) (node (node (lf 5973155861) (lf 138548129792016) (lf 5973155861) (lf 5973155861)) (node (lf 138001260109979) (lf 1004403881369075724) (lf 138001260109979) (lf 138001260109979)) (node (lf 123709890977997) (lf 7248412680) (lf 123709890977997) (lf 123709890977997)) (node (lf 1056879) (lf 7969822200036403380274) (lf 1056879) (lf 1056879))) (node (node (lf 778263) (lf 123157382692916) (lf 778263) (lf 778263)) (node (lf 1035945575462789254) (lf 1004411580500721714) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16443547813) (lf 990868890010124300) (lf 16443547813) (lf 16443547813)) (node (lf 3424537) (lf 9003002001051137835064) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10403029131) (lf 3293523) (lf 10403029131) (lf 10403029131)) (node (lf 1974417) (lf 9298077849736501100602) (lf 1974417) (lf 1974417)) (node (lf 44535523156041) (lf 1098993765584724050) (lf 44535523156041) (lf 44535523156041)) (node (lf 8255348851) (lf 747687705345048612) (lf 8255348851) (lf 8255348851))) (node (node (lf 1204243) (lf 3539327) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 136354475212896) (lf 1499191) (lf 1499191)) (node (lf 66526963769417) (lf 972870983906312200) (lf 66526963769417) (lf 66526963769417)) (node (lf 17249018101) (lf 846767994779959334) (lf 17249018101) (lf 17249018101))) (node (node (lf 14698127515) (lf 7527055294175667142684) (lf 14698127515) (lf 14698127515)) (node (lf 12685107357) (lf 1004406080929234964) (lf 12685107357) (lf 12685107357)) (node (lf 1826911) (lf 666609716033650700) (lf 1826911) (lf 1826911)) (node (lf 2023663) (lf 7969876243231931924530) (lf 2023663) (lf 2023663))) (node (node (lf 2214830097) (lf 136351925076026) (lf 2214830097) (lf 2214830097)) (node (lf 13490512069) (lf 1004413779926663224) (lf 13490512069) (lf 13490512069)) (node (lf 16577781927) (lf 9002749779680795328532) (lf 16577781927) (lf 16577781927)) (node (lf 3227941) (lf 1098981670956695612) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 90119) (lf 3457321) (lf 1098981670956924988) (lf 90119)) (node (lf 10805813393) (lf 123158724870216) (lf 10805813393) (lf 10805813393)) (node (lf 12175328519692063703115) (lf 1004421476508172344) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 16712081637) (lf 747678909252026388) (lf 16712081637) (lf 16712081637))) (node (node (lf 11476885643) (lf 3440987) (lf 11476885643) (lf 11476885643)) (node (lf 11289920815357093109778) (lf 8855355999663247949896) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 62127843434569) (lf 120953527591004) (lf 62127843434569) (lf 62127843434569)) (node (lf 16846332147) (lf 7969759141945038684196) (lf 16846332147) (lf 16846332147))) (node (node (lf 3422773267) (lf 8855139796094808195088) (lf 3422773267) (lf 3422773267)) (node (lf 101717107957927) (lf 9150593984532266614870) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622509769) (lf 882803388063301640) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905641107641) (lf 7453367402570055188518) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14698373275) (lf 7527091322972686172188) (lf 14698373275) (lf 14698373275)) (node (lf 16980091061) (lf 1004421474092253204) (lf 16980091061) (lf 16980091061)) (node (lf 1843423) (lf 6936714439023520940044) (lf 1843423) (lf 1843423)) (node (lf 8658067569) (lf 9002902918560800620594) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1409392645) (lf 3359031) (lf 8117540277710028996676) (lf 1409392645)) (node (lf 6912598055) (lf 1753174) (lf 6912598055) (lf 6912598055)) (node (lf 1679437) (lf 1004423675799896124) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 7305739396888977145876) (lf 16040943819) (lf 16040943819))) (node (node (lf 112709673787525) (lf 3162467) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339638579221) (lf 9150593976835685220424) (lf 31339638579221) (lf 31339638579221)) (node (lf 101553310987325458780586000) (lf 76973061799944) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13724936103172250566708) (lf 828752498637864996) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 3557007381) (lf 98965710602256) (lf 3557007381) (lf 3557007381)) (node (lf 466999) (lf 122607894986760) (lf 466999) (lf 466999)) (node (lf 138003542139083) (lf 891816085010481160) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846119099) (lf 7231925411090868355114) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506572230805) (lf 8855364982673246896156) (lf 121506572230805) (lf 121506572230805)) (node (lf 11953940561512800755716) (lf 1004418176631062564) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1153045214564941984) (lf 801717704855011340) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3187075) (lf 8117414170323392626744) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617319431) (lf 3293509) (lf 1098989367538319434) (lf 2617319431)) (node (lf 162731479318536) (lf 9150503890549486485550) (lf 162731479318536) (lf 162731479318536)) (node (lf 59928820162573) (lf 1098986069003329604) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584211023) (lf 7453367392674450538516) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301723143) (lf 3506545) (lf 5301723143) (lf 5301723143)) (node (lf 64325524299797) (lf 9150593979034708475980) (lf 64325524299797) (lf 64325524299797)) (node (lf 133055538421906) (lf 747687700647411720) (lf 133055538421906) (lf 133055538421906)) (node (lf 8121147479) (lf 909817290051633188) (lf 8121147479) (lf 8121147479))) (node (node (lf 12282159251) (lf 9150503874056812068880) (lf 12282159251) (lf 12282159251)) (node (lf 67623924949035) (lf 122610042732552) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725718605901) (lf 108857020432392) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304224719069) (lf 891806190077001770) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8117414157133615939732) (lf 123156980039726) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12027736550504854511622) (lf 882798991828877354) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1876069) (lf 882782498147827724) (lf 1876069) (lf 1876069)) (node (lf 3408145) (lf 7969903268128231079992) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4899086345) (lf 3490127) (lf 4899086345) (lf 4899086345)) (node (lf 11142328850567594819598) (lf 119858847760436) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 44535523106831) (lf 115455096930384) (lf 44535523106831) (lf 44535523106831)) (node (lf 1974385) (lf 972858890620960788) (lf 1974385) (lf 1974385))) (node (node (lf 44531361882121) (lf 3391869) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702591025317) (lf 9298239990318203011150) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116066455) (lf 846767993437601800) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440393785) (lf 6936777503711955402790) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10330573028832359645192) (lf 9150593946049359642640) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 1126003273486385306) (lf 945832893937762316) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 139103053766813) (lf 118754504278024) (lf 139103053766813) (lf 139103053766813)) (node (lf 974943) (lf 7305757427780161077298) (lf 974943) (lf 974943))) (node (node (lf 1319055) (lf 112162400469046) (lf 1319055) (lf 1319055)) (node (lf 40136939708425) (lf 972875382422962226) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798663) (lf 9002983962463372509196) (lf 7986798663) (lf 7986798663)) (node (lf 3440925) (lf 7969876248729490063420) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1106053) (lf 3244331) (lf 9002902928456405270596) (lf 1106053)) (node (lf 15100813457) (lf 113263388508236) (lf 15100813457) (lf 15100813457)) (node (lf 12175328519692063694858) (lf 101162318291000) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1117024664420122824) (lf 7231889370199221420052) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 15944059559941) (lf 3244381) (lf 15944059559941) (lf 15944059559941)) (node (lf 133602945179827) (lf 8855365006862502707272) (lf 133602945179827) (lf 133602945179827)) (node (lf 62127843434513) (lf 134148204101727) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880243) (lf 801730898994544676) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013707411) (lf 102264245534736) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 9150666047623862812768) (lf 135802102669479) (lf 135802102669479)) (node (lf 1117015867454570696) (lf 1098976173398310920) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 9445854497302812229816) (lf 891803991053746214) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 18143888187405) (lf 8043681221830785957916) (lf 18143888187405) (lf 18143888187405)) (node (lf 516155) (lf 1098959680724000788) (lf 516155) (lf 516155)) (node (lf 1843297) (lf 738667311950757900) (lf 1843297) (lf 1843297)) (node (lf 8657969249) (lf 97863783284786) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630683653) (lf 3391803) (lf 1098986069003436100) (lf 4630683653)) (node (lf 100617059360903) (lf 2031736) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535388921869) (lf 891820484734795844) (lf 44535388921869) (lf 44535388921869)) (node (lf 15772246187) (lf 8117396136133673811988) (lf 15772246187) (lf 15772246187))) (node (node (lf 7526974222789667537028) (lf 3342691) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 64325524299827) (lf 9150512914241415659596) (lf 64325524299827) (lf 64325524299827)) (node (lf 1728595) (lf 765693303332175880) (lf 1728595) (lf 1728595)) (node (lf 139104933028069) (lf 846766895268331556) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 810733704834072708) (lf 7379517363785671557136) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8120639541) (lf 107758515421192) (lf 8120639541) (lf 8120639541)) (node (lf 120410684874907) (lf 972880879511109640) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727732084797) (lf 7231952432688632627242) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 88521223348365) (lf 131951865233436) (lf 88521223348365) (lf 88521223348365)) (node (lf 125358017413317) (lf 90167202013220) (lf 125358017413317) (lf 125358017413317)) (node (lf 942181) (lf 7231952416195958210572) (lf 942181) (lf 942181)) (node (lf 3260675) (lf 7453367412465659838520) (lf 3260675) (lf 3260675)))) (node (node (node (lf 79187223900077411688054791) (lf 3227975) (lf 118754504278096) (lf 79187223900077411688054791)) (node (lf 1342130966965370923) (lf 7527109350565335220276) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 59929625468941) (lf 972886377539240006) (lf 59929625468941) (lf 59929625468941)) (node (lf 7449927727) (lf 9002893894868871446548) (lf 7449927727) (lf 7449927727))) (node (node (lf 11745239183) (lf 3277173) (lf 11745239183) (lf 11745239183)) (node (lf 101716973740181) (lf 123159127523406) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426781003847) (lf 846766893925957640) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130803) (lf 990882084149657636) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429905047) (lf 9150512881256066826256) (lf 14429905047) (lf 14429905047)) (node (lf 103916399648923) (lf 14966161416) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555702301) (lf 111056043720712) (lf 53332555702301) (lf 53332555702301)) (node (lf 1153060609606975708) (lf 93465736773674) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 270359) (lf 102266661453876) (lf 270359) (lf 270359)) (node (lf 127008023060679) (lf 93465736896554) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564549) (lf 882782500026875916) (lf 7852564549) (lf 7852564549)) (node (lf 3522833) (lf 990893079265935416) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1812045835) (lf 3244369) (lf 1812045835) (lf 1812045835)) (node (lf 11745419407) (lf 8265105214304626065460) (lf 11745419407) (lf 11745419407)) (node (lf 113813078204559) (lf 122610311200848) (lf 113813078204559) (lf 113813078204559)) (node (lf 1657386792662171728) (lf 1098959680724369428) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10035389073414974177288) (lf 3539325) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 134702859460757) (lf 136353804124246) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076798002144061472918) (lf 990883183660941320) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13872496543863466033208) (lf 6936804525309719674918) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3959660571) (lf 98966515908636) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860061) (lf 122604942622732) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053652125) (lf 134148204101640) (lf 139103053652125) (lf 139103053652125)) (node (lf 2105595) (lf 7969840214434912895026) (lf 2105595) (lf 2105595))) (node (node (lf 1826971) (lf 123157516910646) (lf 1826971) (lf 1826971)) (node (lf 48933703852101) (lf 97863783407666) (lf 48933703852101) (lf 48933703852101)) (node (lf 1958119) (lf 6567779561946705330196) (lf 1958119) (lf 1958119)) (node (lf 3359007) (lf 891816085681651772) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204359) (lf 3359023) (lf 909834884116725828) (lf 1204359)) (node (lf 1315106070263537668) (lf 131955086458956) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 129207314784459) (lf 1099000916973879352) (lf 129207314784459) (lf 129207314784459)) (node (lf 136355549855944) (lf 7231925398996240449556) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 9887797105876965343236) (lf 3318163) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 837769598330101906) (lf 131954818023496) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 62128917192781) (lf 828739301008310280) (lf 62128917192781) (lf 62128917192781)) (node (lf 9224480056519836713138) (lf 6936804524210208047140) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013756563) (lf 1179664) (lf 12013756563) (lf 12013756563)) (node (lf 135801968320663) (lf 81370235961352) (lf 135801968320663) (lf 135801968320663)) (node (lf 1117015867454570696) (lf 909828284765110280) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16980599027) (lf 972868784883367974) (lf 16980599027) (lf 16980599027))) (node (node (lf 51131384569869) (lf 112160655638556) (lf 51131384569869) (lf 51131384569869)) (node (lf 1548449) (lf 1004400584444756004) (lf 1548449) (lf 1548449)) (node (lf 106390194929471084095537184) (lf 747674509326467084) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105597) (lf 8117540267814424346674) (lf 2105597) (lf 2105597)))) (node (node (node (lf 13221601413) (lf 3277117) (lf 8117540278809540624454) (lf 13221601413)) (node (lf 126455515504774) (lf 123159932829786) (lf 126455515504774) (lf 126455515504774)) (node (lf 59929625469003) (lf 107758515519556) (lf 59929625469003) (lf 59929625469003)) (node (lf 110016824881924623630630988) (lf 7305757411287486660628) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 918820095555379332) (lf 3260781) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 33538930286629) (lf 131955086458956) (lf 33538930286629) (lf 33538930286629)) (node (lf 1522279352254488594) (lf 882786895388639240) (lf 1522279352254488594) (lf 1522279352254488594)) (node (lf 1135043461982863588) (lf 7305793448880598712356) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 810733704834072708) (lf 109960827043856) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16711622839) (lf 111057050353672) (lf 16711622839) (lf 16711622839)) (node (lf 8191345281055680184474) (lf 891820483057057800) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366077) (lf 7969822195638356869162) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121506840682637) (lf 9298140883638609985564) (lf 121506840682637) (lf 121506840682637)) (node (lf 125358017388676) (lf 1004403883113906214) (lf 125358017388676) (lf 125358017388676)) (node (lf 1594336947366314084) (lf 828739304498331660) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 3326211) (lf 8117450199120411656248) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355901063) (lf 3424585) (lf 134148204101712) (lf 13355901063)) (node (lf 129205167055019) (lf 8855337974269622157364) (lf 129205167055019) (lf 129205167055019)) (node (lf 121509793800333) (lf 1098987168514957382) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194319) (lf 909808495837659156) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745222791) (lf 3375481) (lf 11745222791) (lf 11745222791)) (node (lf 134702859460787) (lf 8043744299713359953998) (lf 134702859460787) (lf 134702859460787)) (node (lf 135804250415315) (lf 90165322481672) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880279) (lf 8117540260117842952228) (lf 16577880279) (lf 16577880279))) (node (node (lf 2214764553) (lf 123154966773776) (lf 2214764553) (lf 2214764553)) (node (lf 138001394393243) (lf 666609717040283660) (lf 138001394393243) (lf 138001394393243)) (node (lf 12839366271999406604316) (lf 115454224498696) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 1139548161054572732) (lf 6936804531906789441586) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 221199) (lf 1474612) (lf 221199) (lf 221199)) (node (lf 1035945575865450695) (lf 1004406082942500914) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1876165) (lf 909804097791148044) (lf 1876165) (lf 1876165)) (node (lf 3326229) (lf 972878681830260792) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2885902347) (lf 3195219) (lf 2885902347) (lf 2885902347)) (node (lf 1071952929991475342) (lf 123157516910646) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1071978770998050958) (lf 972892974609006674) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2105585) (lf 747687703466000420) (lf 2105585) (lf 2105585))) (node (node (lf 9731956877) (lf 3441023) (lf 9731956877) (lf 9731956877)) (node (lf 9002839869819446395028) (lf 136354072559706) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288983) (lf 846770192460890120) (lf 6510288983) (lf 6510288983)) (node (lf 136905775554745) (lf 828753598149492774) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10537361555) (lf 123155772080156) (lf 10537361555) (lf 10537361555)) (node (lf 11658900734477227950108) (lf 1004403881905946644) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 9298167940976811278492) (lf 6936642381429482881036) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2056439) (lf 7305793456577180106802) (lf 2056439) (lf 2056439))) (node (node (lf 999887088542466190) (lf 112162668904506) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 12101460473106039095304) (lf 882806688410271800) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16040911047) (lf 738671708118220820) (lf 16040911047) (lf 16040911047)) (node (lf 3490079) (lf 972880879511273532) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 872488965) (lf 3227955) (lf 990899676335702084) (lf 872488965)) (node (lf 125356406513796) (lf 123159127523406) (lf 125356406513796) (lf 125356406513796)) (node (lf 981897982156300426) (lf 103360469008444) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 8255283307) (lf 801722104780570644) (lf 8255283307) (lf 8255283307))) (node (node (lf 86321394720907) (lf 3473761) (lf 86321394720907) (lf 86321394720907)) (node (lf 1089973376620322962) (lf 8265105225299742343240) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 53331750363153) (lf 76971182751752) (lf 53331750363153) (lf 53331750363153)) (node (lf 13724936103172250681444) (lf 828752496758816804) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1220629) (lf 138548129792016) (lf 1220629) (lf 1220629)) (node (lf 1107986675685179542) (lf 122606686879752) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 50033349713947) (lf 990893079265738760) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846315739) (lf 972868786225610790) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127663781805736280076) (lf 9150503880653881835548) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 140750106329248) (lf 1004410480049553444) (lf 140750106329248) (lf 140750106329248)) (node (lf 123709890961569) (lf 9002776796880513089548) (lf 123709890961569) (lf 123709890961569)) (node (lf 17248952545) (lf 9003001997752602951730) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 882795696851353733) (lf 3178821) (lf 111057922818122) (lf 882795696851353733)) (node (lf 2617548809) (lf 136354475212896) (lf 2617548809) (lf 2617548809)) (node (lf 59928820162629) (lf 990899676537126980) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429788191944845590604) (lf 7969840197942238478356) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 3154255887) (lf 3375473) (lf 3154255887) (lf 3154255887)) (node (lf 64325255864357) (lf 8265105227498765598796) (lf 64325255864357) (lf 64325255864357)) (node (lf 133605092909203) (lf 972858889278226440) (lf 133605092909203) (lf 133605092909203)) (node (lf 1135041812513980596) (lf 882795694166409252) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 450583) (lf 7600977371862391160848) (lf 450583) (lf 450583)) (node (lf 33539064487979) (lf 115455096930312) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810525) (lf 972885277557686280) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672121417788) (lf 9002857878166480322602) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121508719730837) (lf 109962840309806) (lf 121508719730837) (lf 121508719730837)) (node (lf 12027736550504854519879) (lf 1004423674323501094) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 1925351) (lf 7969840193544191967244) (lf 1925351) (lf 1925351)) (node (lf 3260685) (lf 7969885253729721565240) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1140924423) (lf 3260747) (lf 1098997064119713880) (lf 1140924423)) (node (lf 128655344099466) (lf 8265069185507607035956) (lf 128655344099466) (lf 128655344099466)) (node (lf 120960037978252) (lf 1004423676739420234) (lf 120960037978252) (lf 120960037978252)) (node (lf 16040911055) (lf 81371108868116) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 3539321) (lf 1187857) (lf 1187857)) (node (lf 103916265447589) (lf 8855446074954330406990) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415255) (lf 90167201529864) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577650871) (lf 1098968476817391652) (lf 16577650871) (lf 16577650871))) (node (node (lf 5973155849) (lf 8043744265628499492880) (lf 5973155849) (lf 5973155849)) (node (lf 138001260044443) (lf 882782499154460684) (lf 138001260044443) (lf 138001260044443)) (node (lf 139103322218715) (lf 134148203872264) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056863) (lf 8117396152626348228658) (lf 1056863) (lf 1056863))) (node (node (lf 778255) (lf 131953475846196) (lf 778255) (lf 778255)) (node (lf 1035945575865442438) (lf 1004413779524010034) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15369543845) (lf 76973062357004) (lf 15369543845) (lf 15369543845)) (node (lf 3473689) (lf 1098979471933669432) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11476770955) (lf 3342675) (lf 11476770955) (lf 11476770955)) (node (lf 16107552912) (lf 119859250413626) (lf 16107552912) (lf 16107552912)) (node (lf 53331750412365) (lf 1099000918718709842) (lf 53331750412365) (lf 53331750412365)) (node (lf 7852679251) (lf 9002758795676143108132) (lf 7852679251) (lf 7852679251))) (node (node (lf 1543675923) (lf 7379400270195359711248) (lf 1543675923) (lf 1543675923)) (node (lf 31339772796967) (lf 138553498501216) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288969) (lf 93465736462344) (lf 6510288969) (lf 6510288969)) (node (lf 141303956283609) (lf 7969840207837843128358) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12550627475) (lf 7527082315773431414812) (lf 12550627475) (lf 12550627475)) (node (lf 16980091067) (lf 882786897200971796) (lf 16980091067) (lf 16980091067)) (node (lf 794719) (lf 7969660049559096819724) (lf 794719) (lf 794719)) (node (lf 2023647) (lf 882803390747803698) (lf 2023647) (lf 2023647))) (node (node (lf 6509830173) (lf 112163608428616) (lf 6509830173) (lf 6509830173)) (node (lf 14564270279) (lf 101160438980664) (lf 14564270279) (lf 14564270279)) (node (lf 15503777959) (lf 6789149498030877360148) (lf 15503777959) (lf 15503777959)) (node (lf 3260709) (lf 8117540273311982485564) (lf 3260709) (lf 3260709)))))))
set_option maxRecDepth 524288 in
private def p36022 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5ec0e451c38c5e022c12f51c1a36646f28dfc6610cba17128dec07104a516a63cf85a8a377140c54f4aa789f613dc27c8aa6a36f46dc0af815b1ae946de6da81591afd37566ea91b71b9a10cc6f451b79baa46dc2188dcea37301c421d90a0a36f10dc6eacdd71baa11246e251b58c4601c48c38253236742943dd50a18c4a42848d651b1887210d481651af805646aa8d6c07904a546ae2e583aa8f4f11342e5862300e200ac3d34847912e211a10fc5df007a087a3eac8970fa946a633b86750f05086601a8218a34f0cc435151a58e9a1aea8d1c44b032643c487e91a190921f5e41d87d6a33f00f410e519d8b7e170439450858bfe42128cdc1f104ed11de2c380d108ed46663d18211073d465e3d185a6a32b1e5c3aa51938c92464644f88c5118619c28c7c57f0f1e128c2cc518d85e245d28c5c43f0b960e9a8c4c5c9004644428c3c071116946162e487370c7d460e2e6862300e244541289181a14a1fea8bfc81d0fa145f68a787910f0545ce3d19172a2f71bec3858782a2f301e4128481d91c220728bbca150c6a29028bac039043d45ce2c382110b513bc606880fa9ceb3bc412182411ce93bc6778823f1d3145c68b885d10b9a40ba8b8cebf0b923b028b7d16f2042173c82b516f8b92172c811516d82361322181c391060545ae01283a6a2d3014c06d83dea2cf01648b2c271046d458e1839084a2c34074224904ca2bf40742268ddaa2bb020420f515b82fa05e420f44bd897a2b328acc58b2116006c0bb81f6a2af128c245893ea2ab23cc40b515391361f9647487e4a2a322fc432514f8e321c5c2e240b78c4e1992059c0b3002202da8a6c0810841452e6e99021227e40426e9cdd3086a10cc6ef4dd3a07e11346e95149847e3b428a3cd3b1aba10cc6a751458baa1c1430851438e36159c3aa514182e2148289fc43b0866371a89ec6490ce142e62c680db217144ee0408422a27334ec6ae844d193d44de89b90210896377a89bc449089e371a89acddd20a6113480f48a191462282899c5d9226300d410e512f8e4a44b63298782a25316243938782839b1a5408d829a8397072c0f181cca23316dc88c863ea1fb0ad40808128a1f717ac02683c48f6b171c2ec85d71d463ed401887b521f6085a3dac5d71f6a3f5c87e88010f6a211c894512b8c423f1a894c5d71f6a176475180310b8e0eaa87dc5d71f6a17642ea8fd721f636d47518fd905420b2416282b31c5a3e947ae9127821e449601981bb025d448e38e8782a2431e4c3a7511fa20a1ff288ec735089e18fa45ac01f088e039c04b47ad8f5a22d431d511b909620fa88cc8b311c2229a88bc7350d4944560148216a227188431d5111858a085a887c6230c75443639b85aca21702b40d181af03ed44261d3863f220f210c882c8d51169440e333827ea20316ec12e50ff858a43d639b86a4901b43d440650fd887e3f323d8c7b1119e1a9287dcea300523f642e385bd089a43f487d90eb042e3d7471682a1058a043c14e8fa5067a0d3479b80710c461e9e129880d0f4e20fc1d550fd889a171c40087b5108e0eaa87dc5c70bb217547518fd921f30acc10b50f78dbe053c18e485990b243d6470883ea1e706f409850f18b9e00bc1d550ef88ae0eda876c103025143ae2e882c9042d43a636f814f09d9439e09487ff0fa722f43e950e590b223843dd50e38dea1bf43c150e1806e0eca86fc193089e027286ec1410d8e436e0b490d98de2435e3f088a311b943561c8813f0d920c14869c6f1104e23cc46b50d18e3614e209cc5d9043504ce09c80130265433e03f80aca19b161c2d450cb8df21c243c146418bea0c3431ec055047116b632085ad0c79432685d812ea18f188421b863ea18b18bc0458420a187430c72282e71c45430e17682df1c65430620083b4a17f01fc134825ca17b04bc00c90bb01f202b285dc10d021607da85cc66308ed1d662c6866308f51d5e3ab876f0eb142de02b801aa0ff0b7483f50b58d020a12859c58d08ed214e44b8852a16309a413f50af8c7642b63338612a1571db433888f1117f23cc45f50a991c22162425c7a71095429e2ef83b69d07188c3108e82a14b2384406487b8f52216a426c7b110f520863d888208f531ea442650a385ca0862850c40b213f2184409509d8c7e216447088b2a1371e1c33850998bb60eda84bc10f026d21863da8860a12b176410e481f903e203e46a880ea127044409b50918bb20882847c0f5211b227c3e5c8c50f95422e0a4814d003542260a581470035421e38d817d0a71421602c823891cb20b447988e4a1070b3c360c10f05351aee36085bd0d7542062248d5aa0ff043c345829aa0fb07940f581c8a0f705e40be8422a0eb11347f1507383ce07b40e450679fba0b147524f57a0e641d47ab42a3a0ce41ec15182b71d1d41ee7b582a51d5d41e66d08d870566370a83ad0751d6a0a947ba5073a0e60aec15182b71d2941de3b7817b06c941d615482bf1d153d5e7ab9073a0e60abc1628e88a0e73aa41558f629eaf3a5c7ab82b31f5541c654284a3126541be24e8487155541b65528499127541ae248849508fa252a834c493092e120454650679eb63a7c1558fa2a0cb014402a81f6a0c300dc8305063806604da6b8d06320ca007c0118d70a0cb418c65580291921418e0108027005a324a830c453076d) (ReplayFast.packedGroup 6 0x4aba434c7ef10d14abe3b787730a764ab60f690b2a28303cc8a0819c8fd71fac41947ed82de1c543f6819e8f731f743dc48ef91de0672955c03301594aa60f6853aa54f025c952c7c310914a8e3d98812a4ab082c92a52a1a17604d2075c7cb01d53c066988f01047e3aca94fc62f21654a762fd83dca53716ec2e186bca533177410d5101a122086c0089100a52f0f3423c52958a0e1302949c5d50d794a462b485a6a51f090c767528d910a226a945c20b0ad64952944c20100c603ca943c0c101e14a1692583a88adb1e542b652838bb21852940c0a522b1495e0b79256a4ff05dc0bc801aa4af0dbc92b527d827e05a293dc17d039149e60fb831104ed49de111831ea4eb019c3e752738b36484c0b552718ee21ddc3aa526f8c7e49b63e188baa4d71b5c3c152698ca211a2347c68f0f05499e8c7889f118619ba932c8a10b35498e015809aa4c318b4130525f8e4a0d9a92ec7fb042d496e2a892598f12166292bc715069549563cf85a6a4a701940795251840a019427f924f8b36484c0b443b1806e0ec2926c7950ad248223e4c7dd0f91492e4018848a493019427f80f5248f42342cd5245a1120c7a921c7270a79490601980ae91df1f943f847ed8e7e1fb4477523f8bea08da91ec17d0a7548ee2ff83dca47307b407d523782e2152c3898520a46b173490f911f0c7d48ce20890b8a4630ee4201522f841615ac2d3475d879211d2339c3c908f21df4277466f8ce61d7433751b18ac2169a2b6c56d236148b68a9819ea4571f2c07952298baa1852913c0810169482610785a6a393465c2cd51b18416169a8d7c1c10b4d468e3238670a32f228446351798be618523e7c0f30f9e19c28a0c7cb0fd144fe4268844a26f463c84680f2a26b211c3fa512d902a1fda88ec0392121445e22f845b082215d2847c4a3211e463a464c1e111591f3e3e788c8a223195c23c510b8b9e482287fc3c909dd43f606080f2a1d7046c34a829ca1bf003c00b8136a17b00cc85e50dd8066442a86ac4fb21b9428601390de91fb0cac86a48fb8b92445a47cc5d121fd23de2e4911c91eb44dc89a48f3887646c2478c44d235d23a638c912c91cf01e485048e387264722470c587232d236e01791a291ab18948bc48c58b024502451c02d21d5225e2e89110911310b489f483d805e43f2132c39304c916662bf8598860b0e4418242678726099a290c5810a4111a62c284688fdf20f43f7481b907a206a405c83d10151f3e41e87ce83c3228c0f047eb91461faa433c8a310cd20ee45188888f9b228c3e647e191461f82006c83b0019200e41d88028f8720ec3e14825907620923d9c8970f65224e44b88928f83225c3e0487d912e21f22f6c8c50bd9013e462804e918723144614807918a201a42bc8db10ad233e47488e6910b23a4442482f91d220ba454c8f311511ede47987b6910323cc440486591e62192416c8f31059209e4798826917b22f44674891917a2242441c8bd110520de45e8836911f2354447486f91aa21ba42ec8d510b91ef646a87bc90db238c43647f991c21fe23d2c8e10f4921d647088748edb23e43b648b191fa1db2457c8f50ed922b647d876c915723dc3b648a991e21db22f6c8b10bd916de45585b6914f22a42db47f9914e16da3fbc8af0b6d1fd645685b683c31fdc0f047f38fea07823f7c7f903c11ee63f981e08f6f1fbc0f0404f8f72013a006c7b700191ece3d9800c8f5f1ebc00647ab8f5600323d2c7a50019489622f8422a4471724888522180760eda1a4c38f06910d2e1c7834a89a3160c26844d38b06134a235c58508d541be249906e8b2f15fc2cb45958afe1652868c58921a116a62c385a8a3b31de48ec51638bfe458a8c7c205231d46b631291aca2db1a548b6521f8b9a445290ec5d72181421e2b39086a14700e4851447b8b1a11ea29ac5890a6911d62c6847488e7163423944798b1a11e2278c58b09e113be2c584ee89db162c27644e98b1613a2275c58b09d516962c385a48a7b162429e45398b1214e229bc5890a6d14ee2c4853a8b47161c2d145a18b0e16822d3c5870b4d46362ee918ca1d3162c874521b8076426290cc101050a45fc0945217837e04ca90ac165242722743eec8db0fb948462fa8238a2cf17fc8b347f18fe20782907c02f0751483609491a10751482e2ea86110b821ae2402c8db100920a646d8828a4131a8c903c3a9240b211c468520384d64806041825ca3ff1f5446851fd80a2034c11b42758f0609d40fb51fb80b217fc1ef40d78e3a1c5c14f40d381ae034c00d5157892e455a8fcc71b0ace1d4a8fbc5f5212a003c11c51f583fe22940ce87ed907a1fb22cdc57f0b3547ce2fa86149b33381477f81911b3147c632a86530b8947b644e88d991b62362652d1ed194a06540cb8c90994b33040c88ca4a3df17d430851ed996a32640c98d30a3d709a412d51e9886611346ec519f8bbe467a8f3c81d107d479634a811b098924f6031893ca3c718bc2e251e18066433a877c03721dd205641d8814a3bf11441db51dd807a0eda8edc111098d09562c585870a25060e14f801b04aa060c1b351d98ee61d528ebc5890b1613028eac5fd0bf21e0a8e9c1110989474638e8364a25b1e4c89651cf8f2e0e7a8e6c3ff239717cc1ed48bf8bea08d240bc671117e205a8e4c0bf04cd471e38e8366a38b)) (q (ReplayFast.packedGroup 6 0xcc486a4caf9a960eb421385d7007a00ec0078cab198a174433f8caf08a232f46618cbb0c42446485793b908c2118c1ed8cb8a15f42a445990aea23318842f085f3114e32e442e8463277132be01d8cc50cfe00f46558d4b075a109c2eb8037002212bc6608cc30e6a117488c861b0c4632bc9ed85ef0be64f96901825f08f24bb421253db8ba21854371869f119a441485685aca2331cd42e8911911ee178445b88bd0d3e1b8c30a4d4b9a9600ec66185d7075e12bc20083fd197e32f49ed8cb8a7c70d3412f53e1858e064487653dd8db617129ddccf3060e4eec2e08238a7870b0c0c890e7042d352e2eb83af007a0074257840107fa352c6b78d691abe4f6c6a64d4b820619fc9ee93c31ace352c26684b527bf21fc40188a2a7871744164867f0206487c3fd88010ffe21d43ea88bd096a12dc87688fb0d4a1a8c28d818b0e5613ec9e153dd895e337c66d8cd719a64f6e22384cd156213a427587710da6079455c90cd0a022ad29ecc5bf046d4f5e3178422a7ab08dc67953d384d208da9e8c0e720ad4f3e22380e701394f36039843b012d4f2e3cc8782a79315c40be857aa78f15c42bd817d0a794f161a6829ca77301cc31093b8a25b188c89691bca78715e46b253c1858e43d40c888d10faa43b29dfc30704714ef638e8750a7770a8415e829b060e348a9dcc43b08154ede33f81030592228c3fd87ff10ea22f425a86a309961b8c28a53b5889a0e9a9d9c7770ee24ec635a8750a5af1b7c96b53af8062085a84ec0730c4210ec84e840aa75b00a40118c9aa747042415582872746085a408c02d067e04041298811214a20843fd82870b5e085a95ec2dd25794eae34493a98a46476a9d3c8bd274b0a1c41e836f0d494e8e40e87faa743042434184b6a73f175435f539d8866188431f539b80160a1a9ccc7070d754d1622a9344a72f0a1c41287f6a72b207441a537f8a464dfc2635393889246aa9c8c033271f0444098538d8b764e2e2e186b6a713175435b5387884e02d29c2c7a50fa14e0e009801901614e0600a80b0a6ff004c00c80aea6fb0eac883863aa6f7188c31f836f235943d633f90f4a6f316f42e08614a1e700cc87953778c4623da9bac51d08194dce88f863a902f01c43fd88010ffa42943e0910504a2025c45a863b0c7e19243c3881711c54c7e19f931ea6e3177c898487b90f6102a9b7c00f07694db60c89314a6d71a2426253698e764d2a9b3c1bb01694d96381860ea6c7003c10e536182121e929afc10f053d4d7686b8164a6b722f435153598a46130235cc5c30d714d5e3dd8092a6ab003c00b8134a6a70a6414b85c1002e08ea9a8c071012d4d3e317808b04c14d3600783b2a4cb1894205482ba4ca20aa960c84d10a12a36960906b151a120c49c534b8b9a085c88f90c6a6931fec40087fd21521f04882840b012e123c31d53478bae48829a2c52322754d0e03c862508194d0603988b4a67f01cc04d533d8802185a99dc5db21dd4ce641587e102c94cde3ff88bd0d414cd620083aea6671a2435b533188024cbe2eb83aea65b046c34a829ea657175c20090e0a653175c993c037076d487601d921ca64b441431f5323a20a18e2990d311012d4c7e001800504a6207c14348b18a4615e240dc81b11614c762ee821ca637096c12c93198b76004410e5317807242528d3c68102020c9c142881d1196469a98ac07101354c4e19f91bd8c4646f2988c7bd0ff94c3e0de9062a61b01fc12c530b80920f12984c4d523a54c1e26a83ff260b17cc1ee53038d06042425a5301822204d297fc2170d464bf645e87fea5f71a0435152f98d12476a268c4fb09a124ee1c78715115124d649d8935151a123c49c49358946122c49a493b92762a3c2468aa4897f12fc278468f8d261a3a97bc7150e7d4bd67158fd305923a7a979c1eb0a7949a60649268a5e302a410381c8a16f07dc96890b6a5df1b1c0a0878d040643640b252ed830e1c9c29c52eb8f361c3a974c0cb019a006a948c79525214b9e0b7871506914b9610888e0a5c71b7419052e18416169296fc20f21994a1e102848d250d1b36102849f0b3505163668145060913460a086c709a14b762a987eca5b70a0434c82f8a5b3174c1d447ed86de1fb2916d177147905c60ff81710a8a48b42cb52c3865604fc3648304a37713ec5754b0791ae05bc1b7871525852a9e55391bb160d35fe51f8503140d2a8627f8aa0947706540cb8d7e92f725d451d854512f525d62a1855112e94b5e0a784f0a49f080c92752d5840605a2550c4f70a022a824f5c13f028227aa969c177038540566ea88f3202a113482252d1823204540fb49b78a9a153c2a089b695c313fc54c49678f1a080c280924e929f2b844b3847f129d2b8624c848315c14b3e0bd81f6a52f036432b9296a59b05ec1b352cb82fa105c29d527d80ca49f294fcad3091a256a587c25d0cb64a7a572d2cb161e25ac2468ae4a5974b2c251848f15c14b2e4b3848b129d4b2633180db08f14b169628a42a58f00ec09a52c5947e128c48e52c3905a0d2a960c47f0932124449a52bf82f6474295ec68b0d7918660f6920306cd185e30b85b90c311ede84680f082ab08142bf80f30f8a1f2c3db889f02aa166a95dc62d04bd1fae3f5819ca5731ddc36c86df23a614e295bc14706314ad60878296a567053c27752b18822) (q (ReplayFast.packedGroup 6 0x51a6044852908454f9e01893e6a8cf01fc12f54658ee61de43a75463840e02a4778546180c6245aa2fc209073d48ee323923aa3bb177c8ee545d85920ad45cb545b9912111c6375459899a4c0aa2bc48b140151562ee82ed0435514e44088d6a8a351445cb82c317ad514615882ad1735513e5688afb091a256241dc34d0719089e28e82271075513600083a8a7df4cec9f751819146460446a544b84d20d9a9ffc5dd27fd51263a88574a7f70b1c9fd544787061d4aa22c1bb2555510e1f083b4918b20743fc82870c362312a20c1bb026550fe183829b002e4efaa1ec3350a254fee0ca873927f550ee173821ea873210c8828636963f162c2c68b3523f62c7aa1bc2cf269150d6167810f286700cc09a543180fe0972613cbeb224e309aa17c70704a929be2808a6ea85b16242c68081084950ae01b83b4a85316242c6845322b9423e102908ea84f0b7c848531d806a4c72a12c0390439508e00c8011026150862a5855115e5507e39a869ea83b4ddc88388f0a83719fc351541990921f0c9a85417854204caa0ac2a10269504e23193fca28307f48a05411837e0b84099517585d6177c8ba540f80720bac84852a5a54a0e9a8dcc5870b1246e43a6857090d3161c2c5851088d321a4234540d8f72058a923c48d0182081492380f2a817162c2c68bbd23f63142a04c10f0539501e5df91fb18a95016345810f05ba0a729d7c5d3275d500e98a92a5235522ae46c88aaa80350042c3858b27f34fe457754018b0e162c8dd51b9a676161c0f481ef0b12486c8dc53ff85ce086a9fec04d0bd60f0a9fdc67f23fe43b29fcc4f715f94fde42e93b8a7eb080c3c6859727e747b437851bb8a0246ea9f8c141040613dc3c492150b2d4fbe3bd87750b0e162422b85710ae607043a853ed8c4210dc28e8406a7d71ec442253e9886a0eaa9f3c3ab24964eba9f2c5870b1226c457c854515fd4f6e39b89e2a7ab16242c693c3811618bc21253bb8d160a729dbc451018d4e9e00a80ac818f16242c6841f083a00442dd83b68187030c06387a4a6fb162c2c4916ca6eb112c1d55349821e04d28ffd1ff0d4948ee3c784a32322463a537c4fb14dd48e62c5858922fd474634491d6a373070c2b9517f8222130a896c68102020ea441f8849108a20743eb93a6a2470bac8ba51198a8626aa873c727030e0d9a857c5cb26f9352e02c923a99ab0e048e84cc98f26448a657d17f050d2d460f1923896871e6c90448c5867a097a43ec87d09f612d2456c70d0c29229e2fa93be907701cc21c93748b6f22bc4178348877b0ef415982b519550ef665882c91995089e2da84b681d301cc3109348809f00f40748ce1195e040c6a58427003a004c02785af0cf21a0c68793c31a6a0ef46aa84511ade35b40c9883b0b6e1eec15090a5053a0cf41a68226877b01cc20280e9003a32bc081803d19c2013c2d793c31a6a1a0c68786790b6a352c1d684270026003c1de8d5f1ade340445382a1053a0cf48dc846108c6472c6a64227a37a3402027c03d01d2338465781031a96109c00e82271aaa01cc0278d350586064404d81290fa61efa027c0e9009e34041138caf1a960ef66aa8073007a3384213801d002600446af8d6f0b9a18841de88a7a692487a1dec2a10562343c1a6829d0457170c12f414388c62522027c0e9044e35545a88b53007a338465781031a960074009800f1ade013c15888a71a1d013e2e6862500e6040c90f85b723061fec0c7818d10ea1e943fc822b096a050c06283bd009e1fca453c2bd1a46109c6b793bb0b9a01cc11587bb024e026a115c625214a1e943fc822b11a9089e01e80e919c232bc0818d4b084e007400784511ade35b42e68193278634d42db82b11a1e20ec3dd90a5114e3404311807104a21fe413182270bc24f52453c0110c5e4f8a41dc193262a340430fc34d238516de873921e8b2721d43e840e9995e19fc0818d4b007a007400980e90b82178430f8cdf0b924f04667883b0b2612d44268875119623ec66e845119aa18842db45938cfe0eb401e801d001e132c2c988cb11a242a43ea90ed0326337422888a68b2717241d6803d0b25229e66b8cd52772118423183d919a520ee2e482a1056a332c14e833d069a44b4664459389961a8c37184fb0b25187e2f0867f02060eb400e82c90ba2229c9db921f0ff620043ff88750ff21f5445e84b5096e1874310861f21da23ec35286a30b06231439884fb0d8e20ec5a188ac914f174416483ad114d03a66578d4b075a00f40748cdf05921744453c8a70ffe228a453c67f020622f442686a3096a1b8c27d84cb0a2a359a2c9c51519b503a62e48caf0cfe040c6a583ad084e00f400e800f215e164c0748cdd08a2335c66a807322324ee4431885f10ba213425a84cb07ba334c00683bd114d03a633f810311ee22cc45c88b710ea224c45e84b50282172433f81930e6a23dc47d855b0d3e03a41608966a233118423183db19a5164e01e801d0b9232bc9e08d4b215e333c1d685d70022003c257861b0c4618842e28cc919aa114412f825d06aa0d34136869727ca1b5c1ee40e98e6a064c2e4867f020622cc45c88b710ea1f543e08893117a12d487690a10ab61a7c16080e90b264352857c5c90cfe040c1d684270bae007416493db243e1cc43fd88010ffe21d43ea88bd096a43b4351818f1977) (ReplayFast.packedGroup 6 0x56760f2831eab0f3564ac38fccaa731de43be9538ab37053c28a55998f02044ca855589810e5622acbcf9105563b4aacaceaf1ed60acc7fe5593886a3932ac8c0d108e9239e19f88e6ab1f033402d558d89f62a42ac5c4f90a062bbaac4c62904c140c66a48d59203a0f9c818558782b2396aac2d2b31541560e2ea9550ab03006414e557f8bee0f5aabec0cd0296016a553c5b92af92a865508aa6834307fc0d0557d8b7619922a9c5530a962b02abdc627084155e603e807b03ed55de01b80acaaeb003c00880dcaae7045c1a78296aae3014c1ed556f8c520972ab6c08703ed55ae0d180b4aad307ac18e5567801e005405a5565806602d400c813091cb239497b55638c52096aab0c035219d557e3bc87730ea155762f78612aab7127ca9e555989761a5a4e1c0bf1385555e2e085c30cc94d7609f86c926b94e569ca8376aaab0c7418d814b046d52c61b194b106c953ee3c481270aa253ea3dcc1410f71543ea878a2aaaa7143496f54fb83f6165c44e889b0fba1f94a7d8164a5cf17bc30847eba5ce0dbc0b787eaaaa317bc30754758cbe51d2aa7c29306c9484e9098162aa9b15ac904554b806604c2aa4c6950b89551e0d580b4aa8b0a3c18e5543858e3b6aaa0c05706411d6e27f8a2a8de7422c27746ef8de61d6c377553f81ba07daa9ec915090a2442a9dc3830ea1546e277951b09d154e629e81eb09e14856101813f242948f62b3923ca6bb4d7437655378912125450755358032005c06e55338a0e16a290ad2150b2954c614590f6aa5f053c190552d84224a42a95c38702d554a64d7812714d5549e4b99525824e275a8fad1f50b31548e2518965891624520e7c1cf12c954861bd829f05ed547e0f18538aa3b081ca3e5505827e0caca82809caa3705242634303827e0c0a415c78d1055134e36384d29057080c41555198f1e166aa76d4ed0fb120ae96185011055545e01883aaa06740cc6ae5515a1760542a89c6c906561bc2a88ca310a9a2842a87c501145d54361e486648f731ee40b2550b822e07daa84c487093a287aa83c6c9027e436aa82d0d702d1540e39d87371fb9530ea6187fa878f17ac1e35323829e0c7a869c49d12311b3627f86cca11b4c8c3fe5033a0420f9c81940eda11a03b20a2d0d3028954060f284eea9ff3ec468c83e71f793d1e7a08f4707ce33eaa7ec50311f953b64138304a763045ca7643bd8e1a185a0e7c213077a33141588d0e82d71de43b993b082cf05ac0e78166a9f707540ce54f985924f9a0d0c55124b6454c0d0548ba4fa0164331948aa9ef00041d354f594c224ac2468a70a9bf01f4a6f54c18382116275fd0eb0641363ea608ebf0882363aa79c5630e9d53c6a7894f307ea0fbc66854f39d760fcc66b54f199b63b341f88ebca9d753ac580527d80b208da86cc6c921b249f24b2c3bd19c125364a6896508fe2512a6dccd729b63aeaa77c05709ba0f72a76c34f053953ae2808a3ca9d31b2409f88c8a9cf1e3410185010b354e9e00793a6a9cb3b4c1548e8ea9b33a64a6c8ccca9c7123c48c54e1a10a100aa6fc1a901593b16219916a9d6f441c8d54cd39d8a3adc66883e519a53ade1f683f31d6d537603e81a901693b1666d8ebd07ce3b12a6dc3e71d8553661f38e9aa9af008466854d586a6097aa69c9e30c6a274aa68d2150b35533e1dd84d2a99b070405954cb93ae28c434e8a2ea993006405654c7a5a2132227ec4fd27e74fcc2cd54c58e0e146204ec6c90de1026604e80030131530e08187a49d7311548a648ab91561bc2460c8d91181362e6c58eb9087636226c5c44d0866362aa60c43f088e36229c2d385025152fe8179047086a37aaa5ec207038552ee0178681221552e63408101050d52de094800b013552d608090b4a967005412e54b1810e0972a57c8c5107d52b62de85b9060e4efc00b829ea7471a0c9d14811855a2042074c42d01d1469e16091a6a4e7080c939524984024922884c5cb2211507e2e4941ea1eb0b1c87a53c18b924f029e7c01f279d49f6100927ca35f082c8d75251893e4942a3dc1ff28f54fa601593e8a7c3009c9f0537580564dd29cec5cb27392b862808ae0a953174ca5453ad80624eb225fc6d7097d4b9e1b792e6a363082c8d852cb8aca4b2a92dc1ff24b5238610688e0a957034488850878b12421aa54c031074d529e01b8453244d4f9e2e993e6a94b01c43118250a947173ca50c3f30751527e291842285d700e40df82eb026d4ace36f92b2a93b17bc2f88782a9371a2c16886bca7a717d49e943038d920c0aa47c56124a924d6a478934a93305f429c54978416168aa4ac2bd05823382a49c71f2925402e02b83d89a9335241f883eb201535266a483e31a7d524e0be84bb0aca14e2a47d48f292612242508adea927523c4a5848712c952463138424a91f127c24e8485129952362b284c6a91717dc1ed548980a607da835d06b2912250c2448aaaa913127c242893ea90f521c24f849d09222512a43d48712ca124c4a15487894212545625485840e03340fb5483866a08d240bc623102d520667d8c9f1aba460c66b42cb859e0b2c0e3547f8d1e0a72a3ec58d01a207daa3dc5450b2d51e64478878a8ef18bc045856f0ace108aa3ac65b0b8951ce2ae8411256251c62d381e303ce14eca37c779216551b6060848f0c8e11aaa35c2110b45)))) (q (q (ReplayFast.packedGroup 6 0x2b3c0b98c47007648742d094970b461dbc9c7951eacd705cc623803b0b02160cb34966b0b42525c2d18771271e07942768ae8acd705cc90e8c46acd316042bf8af2accf1e7c2d0566587fa598e5a9966198ae595e02483c09917595c6458c64acaf10b46474c8ba70e322c5b85387888e323a645c081270e06f46458443191d4e1e0b98c4700764e1a0b9c5850b06595c5d885d316a605ccb308c5700920f04425883f2cba45aab2fc5850afe597ab30d65d2cae2ec45a9823f178601640b985850b0215fca54883f108242a443a886d094e039c5b880332cc2006c035808108123192b30c5810b0603f408884b318f9597ea549637094d597621f8c8eacb71a0c25c5657acae2d4c01584410b0a15fc0b980e7094e21b44209659a316323ab2bd13316e105ce1f883f5188e48746414077a14a01dc12981730f4959563418284aca7188420656518e6e172431c465181921942acfc4a3091e297a540d59f151a2a142468a80848b157c972409d844a0274122880b9016237a86cc6d50f05140e28190d8997708040318cbaac9f140ca8953d781164f5a2ffc0590bfd593630386010b89592e3cf86570b4e079c23c5065a0ca08eab24c063124517fe2ff83daac8f1b6c27752bb86aa4aeab22c5bf0b761852b21c68f05313366649804f19b14bfe2e892feac831a443468782ac7f1b5c3c1869109e11a7655d8a590d3a2ae2b1ec2df027158ee0318932ac7312b4b1bc86f108558d634386850f0558ce1718705234958c689d962f8e4a18bc1b34c07980e07da367c6d10d9e1712b16c79d06724722b15c647091e1f3a27dc6c709f61bc2b14c6d32c4f0f2487f81f108f143969e690e52771134e0a084fb09a547261c2945ea27b472489e56258c0a5892b0fc78f2c3d5896305914eac471e443a7562187924b22b0fc2050946166ab0ec5ad24da0262b0dc6d309dd58662e7883d0d0247faa01c44d2805585e3cd850d0b4158561f090312c2700dcb08c5d70769583e2fd8782ab4352743074fc3ab423f0ab06c5df076949a62b5949687b3014c1ec48198c921e2c33846518ca249a440c8266903716141c986511036099ab05c689098158262b592e4ac0f0f5c1ee805321655816315841cac07180c304914e918319444604ebf829e4acc874927d1d7d219e3038601229d20664338818ab9f1e6c86655538bde4d92a50c021294143d62e490f4a783009c9e05391837a4e42aa2c6d92a890c0e1958302a9470094a5153238f36554a91ec71b24794bbe36f9322a4fb17fc93e44bf829212fa965c72325954afe1c192be88d31614234487d820621f227ac4f525dd49d62509274ab1b1de43b985ef0ea21ad4ae7548bab1a54622fcc5f92915452e2fb85c49baf452c444c8891bad57feaff9601ac0210fc2238daeac0336cc2268fb0abff3f447dc84411b6d57f63c68596a833441c1d14faf885a3eba9fcd419074d484e1019212a37746ec9fc475b8eb6280aafdc5ef0bae184aafcca2b09ee289a913c9e9044a2712903c455244d41be5078a150916285a6ebcdd7085e110480b4dd79b9e10a46eb4adfa40e41bc56f8485155957de0438359022e0622afac5ef0cc957ce40387dea40f41bc5628adfa0de124423e8ade911f155444788429d5b15242a78af28a5f022429781889b0f3ab46c346a78b9e00bc90386a682d719d40b555f1841e3bc2af7c5f904693bfe77f8d2f047e3ac2af6c31f053d57ae2f795e98bb2184a798c6210c463cc2a2bca0928ae281a0b5c16b2bc939f62ec92e699e333c47538e7d19bd33c677b8e7d047a33c277bcd21047e3bda73ec243048239f20b5c33902d5452678c91491ab922264448447087e37128d9d187236652920b5c38702d64b9aaf3c0cf01f556eeadd8a86a4cb01e49324ead9d5610d475655e5841a0e1c8e74ef9848608fc77c4e7f848239faaf1ca2d2a5728ac2458a1ca50b4ebc2e9803125091e06a9587790f021df48d4524ba75e492ca5455e185f656e417955df85f60c1c17c552b8ee654ac3bc83870ea21ac497355dda28e10a421f8d52abb710a478955d98bf208daaebced108663b1a8b2c5f922c95756012910aaba71a0435255d18cfe1a92ae7c6b10c293bd668e8ea3047e3bd26bfcd7f150957366ac8ecd047e3c5aae4d5cd1cef39dcae48cd69cef09041218e76ab9b3bcc74f823f1a31572e32d913b2b21572611e8cea951f11fc54755c78f1623f2ae2cdf902b23a8aae1c02f2215570633f86a0ab471a54ad155bf805a32da937c62300e249bc04b558b8b9645c2787c049008e3c3a54cd58b153156f63148664902301e4408558d8f1e4642834c54515652a66ac68a989aff41a45524ae195c235faaddc48b15012a862778aa0ab73043c09848c1a2aa099a336c8c10cd956de358870eab6b104423a55a98142029c844558983ca07c407d550d89e656a280ac5f72a1937563c0862904c2562404181f691e7375480a88f3089e112c80b55b3924a121449155b18ad2117aad7d0eb25ad56b636388c891cb239492b55ab879213c2524c0c1017e2922ad4c6f31541569e2418adeab4b0b0c7305599ab32006a9f9c78d0d8e13d49f955a38236131aad0cd2307ce3eeaa6dd4db057e40d6811903507ce357aacfca8d20d624caab4c28b2ad20d92a80d50121990f1e02683c689fb08143c6849f09f9) (ReplayFast.packedGroup 6 0xbc0998b16a64b43e48f08a25229a4c9421f93c588822db2512c5850afe28928f0c5850afe2894293852323c24f12a3cc44718854f162c2857d0afe2b3c55a93c50a161b4c54a84930e121e0c32b8afaa78b16142bf8acf09e615540b9875f15fa14641f083c925ae29dc47e93350b0630e46178bbb258243ea8f0c5270aaa15f4283859d0a12527430a50f9a3c2106487c93878b0a15fc56753258b0a2aa28f0d66921f3141c2849644a1e71354291949f0b861302856c26924f9320e2c0858315d1319601a80ac881316142c08408984b22442ab4c0f8f361682437c86f109d2eae2bf8baa981300ac58d8859074d0b6616c934897b316142c085830afe2c0c1e48ada979f1e5496f4bc78cae11da5e1c783175f1b5c9ee45558bae15525cec40718ca305242dc86d10b52dfe00b813096a711bcab848718076425a40ac5810afe15942b58aa28aab16ec0b9855510e220546218447085a42b45af4a33859e04ca446c1bf05aa04ca40ac8710aaa05cc5a985850afe310c4468a330ff621ac45984a7094a037c33385d9173a2ebc22a8c330c42461460d81c1080e218c40a88a316fe47845e3947911a92ebe06f8a33119622cc5d78c330c4253348c28c1a975f037c2dd9345187243cc0594a338b7642a443a840718664d146418c38911b15544468b5e944b10442ae8a1e911b1554621817316a616f42c2857f111a129c43987c3100617645ce8029243e228c9a8922305420acc5bf8bc718362f6408793c4911b155451248718aaa05cc61f888d16be310c5a984430b0a15fc51284a710e2224460a4a2581ce2cba446c55502e62d4c6218c3f08861cd42c285810afe22346198459080e217c42d889110da1564253818b01be02ca446c555165e15540b98c3f1886110c6238c390e6a2d4c4468081188616ec2c2857f146610945128a1f0a5a1e543a74a338b02160c2088baf140a0f24519488d810205cc2aa8c3f0b7622348a64bc18792100a446cc430886311c61c873516a616142bf8baf178230ec60a888d10da129c06f815b016200cc5bf4bc187fe2f0a5d7c5bb0b8e16142c18c2f25920124a1883c1178e213c311932497572d24541850715692d3604080b09693160c5584409909e212c42e883f0812000c1d34b378a0e45ca58dc5850b02547a2aac17316a616f42ec8b49107e21242aa90a910062eac5a68b1b087e101c0188b71166e2cfc29191db11462c5a5d5c53f108221b441f90a90b8e16142bf8025227e2eac21f8063094d2eae2dd85850b022ebc9c3965f01ce2db487c840900f22f3c85f823f17812d262e38b49004a45ac89f918b270d2d265a68b1b0062462a2aac845112215545a68b49087e30522aac025108a224442488030aaa10fc60a8bab244630941218395181115562e38025227e16042bf8baf270e321c2aa8739048630ac1ca8c0ea8f3098c13f5387887a11042149386a27f0ea489f8bbaa70f16ec87ccc8716da31849a28c7a977716042c1867f09612ebe2ec8bae96a716ec5a98c431776111c221842d16be30fc856cc33268a30e46418875119642b4879c1bd03822dfc87a8c1aa15b16ec9a28c39190621fc40185d9173a171c4518b7f02660a845978023042d320e33f85810b0612e407e810321e62dfa5ddcb531776315e61783eb165d311e2c085830cfe3054a3c84b0982b16042bf8bb097772d4c2ec8b9d182a30e45dd8b7f27be323a5ddcb53182a30e462185d9173a2cbc62b8b5f188e016411f8bba98af008c33f85810b06039c62b87fb100221d43e084b90016025a62bd21f057e0acc11f8bf717b2458c5dd4c47804619fc2e38033188e1fec8c48c1b0376315c8318c7d8542085a62bc10f21f22f62623c5810b0642a443a8407097230cc07e8081003530565a983e1178630ec1fa8b2e978716f42dc8bc296a70f841f883ef07c62d4c5a68b450bb216f42dc8b1b166600c45b88b3f178713541ee801709892dc62c085830cfe2dc48d54bb18e6a15525b8d13f09612d4e21f8b4c82e705cc5a9965d188d2d4e0b9842726524e1c5b8417396a605cc60a8c7d188e090c8cf8bb0895701ec04090b2880f16142c08621080d05ce63e8c4702e62e445a984ab0b0a15fc5e1884f10de42b425286670c2e10046414bc396a631f462384ab0b0a160cb308c7d188e175c5a984ab02e62e442c190ad23e618545e185f321f6315a856c70d1907056c6414c7d82e62e4463e90ad190531f60b98b91005e12acb2c8c7d095616142c1883f10960ffcb314c7d82e62e4401784ab0b0a15fcb368c8318fa171c1d388491082200c43684a50cce17645d883bd182a0af49d7566d82e62e44856c15b16a531f60b98b91095642b463e802f0b0a15fc1d2883f1082212c43684a50cce160cb368c5709aa2a42b36c5850b060efcb32c5e10c25547e0398408a15b00bc1d2913f191d12ae2558c4707e22d4a255c3e102e62e445a983eb07ea315c64185d70be60ed4007803707ba2dc426a80e718fa323c2eb85850afe21dc43690ad0955510e0c98556991f16042c181030965322e2048c65a152222a0b9cc8f02e6311c2eb951f18ca322c01d85850b02160c310840710b61ea4a219665076959861fe9660a88705cc62385d70076510aa8fc173188e547c2289346aa3f05cc623803b2a3e59ae2eb83b6aa3f16142bf966b0822)) (q (ReplayFast.packedGroup 6 0x257c2f980010aaa0f7400783b3168b315c61d83f11689315e1fa83ef165d14f65c6855518ae14f40f68b052165315e5c685550ef21c7c2f98472989b07ac0f8946f0a792fde5c68001178e2fdc3be8c3f8ef211b497984ec97ef00045e383d3171a155438f8001178e2fdc27383d30afa1e0c2aa8c3f0f32184a61fc5550f42183a5fbc001178e0f4c2aa8bf6987307b4237853c97ef13b43698614978f13ac27481f10efa11e25e1c2071de1140e1958502971b59a45b6c00122e52bd657a8a9296af11cc23a877d169307c42784b3f83da14f2582c6572ab92b66a3a847292c311ccac8865712c212845824a8988e611d43bc92a888ef14d429b877925590f56074921e82e7061c921400182e616042bf8af302e616142bf8acf0aaa000423b8b330cae1de43be8555000205cc23b8a890afe2a5457d94750926128425d8ab512ae54e429e869701a20f540f181852b32029c7784a898b0a16042bf8acf15e60f245999539097651d223bca7f02e700042c28583151205cc286847715962a44a398ab109261a7c5e38aec88ef2a246414173951205cc64141d9870e0e7a0b9ca890b0605cca398ab103b22a240b980010b060ffc23995910cae254c24d8aec83b32a2400085850b0607642ce8c830aba2ac4565869f15b211da0ecca8903b2000459f92af28e12cfe5448172966711cc85984d507a607b4569c71f0a792a262848507000215542c285810afa4b942ce8ad315122a4c56c847309b60f4c5804ad3a5ca1424279858115a6157457bc1dd15ed2bd64aa84a115e92b4e2798585000214240ee8ad296031e0c38fc71f0e46171256cc5550afa1de432b95a095a72b4c55c8493092a2c045e3895a94eb195c859400180024b9456c8a750afe2ad256cca7515b210f4221844516da4cac6214b098ba21ce416295d095b329d42aa933500022af2560ca9d157b30fc21f8c86953b10f42218c4294ff160c2bf8a3494eb29d453f857f082216145674a7f80024b9253ac00125ca59a20eec06903b9289606884788b3f00ec1da41d98b02160c2bf92e5160500062c0858303b2000457485850b0615fc2ae841115b1077619881dc82e716142c18aca8003167c2aa8a250a464cd41ff83e10b0a160c0008c39167e313401280490782212c41f918b18f500060b9859f07fe155499a83e114ea00044288a7b909a2eea53acc2f14ea2cca000c5850b060efc1e085ab0002012489f8b2e94eb00942e7913e944b0764641495f8b0a160c2bf8abf15b22a7c2498495160a52ac4b0459f83b216142c18acb03b2167c5a4858312be195c548849315d9257e2c1847901a21a7e548849512a5167e0ec85810b0615fc34f8abf0b3e2af234fc1d90b0a160c2bf869f0a4e257c2cf8ad9153e11b45128493160928962aa857d0a1e1b3c9e5459f8a5207642be859f12c611bc2f994ef03ed258e2f983d692bf16fc20c83d68d3f07642c285810afa160c2bf8ad716062a74236859d092a257c34f862b2c8a1be43c1469f8b0616042c28ad70afe2c0c89d95f083b315542c0857d0afe43e434f81d9144a258c89d841d084600440428a7b07662d7c53f847914ea167ca3c8ac094ff16042be857f0ee61de432b95a10a122a8c5608493161129ee2c0857f0a0e2bca4b1c1d90b0a160c2bf842708a211545af896307c20ffc6178b2f01ce0124253886f0781258e22881d908aa1a7c87c85550b0a16042be857f14f62d5c56d8b0915462ebc250896301a229fc1038b2f0a320fac617857508da0f4c8be4b578a12185a53dc1d908a21a7c87c85550b0229ec5498b570be6315a53dc5550b0a16042bf8adb0cae29ec300851894f717142c0857d0afe1854384870d0d1e2fdc87b832714f528960ec869f21f215540b985810afa15fc0f181ed0112108c212845108aa310c5128a7f0cae11e426d83d316ae17148d48717161a1cdc5c681ad18352d5e284861494ff29fc28495510c1e17cc23c4a7f8b0215fc5848aa309423bc44b14a2596be16042bf8507165e2d445ab41d98d3e43e42aa8a2503b207b404484251786141c2848a7f0d3e2f0c283850921f228940ec8089084a15541e9861497871a7cb3441dd8ece074c0ee875f21b52e362ba917d0a312d8e3be846d09e1289634f85810afe167c57941d98d3e07642c0857f15e613542c0850715260f8c1f88b3283b31a7c87c85810afa15fc0ec913b083a2bcc559850708822a4c1f18a7516c50766512869f03b12d5e073896294ff11e432b955094eb137423781f683b3047c29f84f30ece16040ec81d303ba1d7c2bf8af30a0e14242b58569152604cc57b89ab15f20fc40b187db0fc21f9446e819d2c9e1bc41b78a75064654c453f4a2582e6173c34f90f9144a109c22a8b8d1776213442290f1075600ac5ab4b8d8d3e15542c0857f15e6141c2848a9307c645e46264b678b0a16045664a258b0244ec2118085144a2d9c2208ab2944b173c5dd884d108a2894220802b075528962e7857d16ae00bc0fb913f09ba0f8c5b1469fa1f2149c992869f0a0e167428485550afa568432b8bc28d3f15fc8f08a25156a10fc2918c7b0afe47840b98a25156a110421f8bbb10fe1f5c5b6869f0af6062c0e081bd18562e3401782c721d91a7e5dd8875119619fc2e785230e56421c34f95d10dc60a84a8f83e10a31547e2e7913f004a) (q (ReplayFast.packedGroup 6 0x322463787bb0c4649bc40b91b5236601dc3fc87370e621cb490f82830c9e179c2db473d8bea4f545e685890b1a107c6448015046e098c8d98c6e89774a9c8b541438b16163411f8bbf23f631545b581f503d2163436d8c6f01f6050a09bc137076b162c2c680470092501a09bcb6b28b62dac3bd81ef076a317c9ea8bcd00e21cf462085db23a231e437f80fd0976042409b8b88876b2dac039873d18821bfc25d83b4826f2fac01d94050d160b7409b836707061afa37fc0290f561ef437f43b58bb62dac0fa81e90b1a2e2401d83b507fa31bc07d8c5501ce050a39ec0290ba61a148b588490f861bfe04b86db81ce31ba342c3e10b1616341f3896318a9198663783f11695183e1fe83b48b470bbc0994555880247ca25dc103020212ea29ec6810cfe12ee5f5937d18f111b6081867f096d0f4e0be820b0ac2071a0eec6d309d1076619c81d8830b19843c140018b0a00041e98581097611b42c18ad70a0e2a2c279850903ba2b72000c46d00021574972400180024b94236400189760004381846d0ac2157c23684bb0002160c2c283d30aaa30fc2ce857d155214f435b96350b4602cc0c245a384f209f4aab45558a0e2b2a29ec5bb07a62d1475c8184897745cc236418589764f146214181830a060225dc447087e2d7a236c3d3270d106e16d836487a72db42d183d309762c04236855508361dcc2bf853d0d0a183c2e2841921660344a438aa48c1f0f4c20d860f00011a161e9855508361dcc3b780010afa4ac43a390e30d6d183e3cc87930d6d168e00083d30dfe106c5b687970d6d11c628c8513079211c22aac3d30aaa1b8c20d80010f2e4e222aac46d07a61dcc3b780010b0215f42bf90e3161511de10785a288370f4c3d1966900021a241e9876f0ee2160c2bf841b0a7207ac236847709da2baa23bc60f07a61dbc3b980010d1211dc208841b0a7207b423c85551581183e23683d30ede1dcc000868908ee104420d853903d607b423c87710b0615fc55f84ed07921bfc28c45938b8216f4307455587f630fa20dc41b097711b453f447788e630e4859446d8f460f4a20dc3d300021a242de85c10ee61dbc3b88471079230e4859841b082211b4276908b0aaa00043a387730ede15f42bd90e303160074344868b0cf2160c35d8ae1054204b45f38c77170a040425a8593025111b637f859d08d911c65a4847888db0f2428c43d3800212ec39e83d30b7a1a1c344868508da2d5c1e49669189a30e427690b30cae554a236c4bb0b0215fc5798411083600041e9868908ee1cf425d869903a61d7c2bf8ab5190e195c236847116c62a7c57d92d703ca0534279849b092629dc4ab8a950a162bf407d832b25024d742bd89ad0f02049c53443d38e7a1d8c3b38b6d28ea2ccc20c85c50db60f4c61747678002175439e87630afa51d429e895f0e3e171420c90b318c21e0a3b1c4bb2cd111de25d85810afe2bcc39e80010ec611dc544868909c21d9c1e990b28ecf000432d8c328ec71cf425d80010afa15fc208876303da11c4237963507a61ddc29c84d7157a2ad23b1c41108321cf425d8001185e1d8c3bb87790d0e00042bf85c50bb62a7455a47638afa000439e8763185e104420c84bb0afe17142ed8ac115691d8e344853903d62d8cb1a473d897629fa34fc33728bd12ee25d92e50a7e000434c87670ec616043af858315d251cc2af8ab115e21a7c57686350926126c39e8a9112a623ac99192df11b22bbc27983310dd91a7e25d80010b06175434f895325be52ac38183ff22f11a7e00086570b0612ec2c08ae928e62ac4972855f0afa037c34f96350baa183435b44bba5ca00042c0857d0976037c8b985070a122554a39856918f62bd24aac4bb12aa128424a91730a12000497285810afa2acc55b855f18f525568b985090a0e000497284bb0b0215f454994730abe2eac24d8c7b152d12ee00085810afa2bdc86692df03ca079c4aa85d509752e361e48bc695ef160427985070a122e3457b8a92971b000428392e50abe14242be8b8d189d43e61ff8514a1b70ccc8cc5087830e1c9c1b24c878afa58d2641c03707960ed263dc657189d2af60008abd12bd2a96542893909362a92630c77709c230e21e9c1f10afa1e0c63083d30002175438f4c6189e214b42394c578e06146255ec5db15812a762be8a9d0f06149c55e4c4fac6a4e2261fc5db075d30ce2ea914a985f197c1e9847897ef069c0984b8d8002195cac14b6d8baa00025a2c0010bb62d14630842918852a7e3be8c3f178d12ee29e8a9f0efa51d425d84ec953f1c7c3c190b30dae2a7a5a2c42d087e30ca580c7730ee2589a2aac79f0f36183a29ec5c107a6257a000cb6d270e14f42c1857f160215549c380010b0615fc5a24555a70e2e3400085550b0615fc5fb93870a7a160c2bf8b0097ef2bac25d895e968b2f1c5754b0187922baa0c0c181003525863ce870e8a7b4e1c2bf853d1529257ea3a847308f210640f896470b8914f629e8b8d12be12ec000855512c22c041d7841115b12c065808c3b07c6313a580c3e907de30ba54fc4190b8925864af83d30a7a13845c685550afa2c1430986150f322c024afc0010b0615fc54f8b450b0615fc54f8b8d12be10445fb85830afe25825fbc5550be64dbc1ee495f8b0615fc4af8a9e8a7b2e342c1857f17ee2a7c29e841112bf) (ReplayFast.packedGroup 6 0x10926c2cd911b0a08fc64b567f8f36169ab3ed0051d660acc7b841618402018c0b056779e0a3ad411f8d34aa7f197413b54cf86664722432c867235111ae3bb877106f654fc1b243bb87762194440846b0eca533a96dc37d21cd1bb65a880a524fd0c0e364813f0fba20a446c816506061bb408f92daa8a713546a551a78b9e469a27dc36506c218b4a1844d389f6514c2695241837a0204920503194d2128c4934d478946125c4894d37a06234dcb3b83ef07ca351ab3dc7210e4a5932b3ccdad1f2246d479652ff85664bfa69bd6771a6e0fa469d567787da0fd41f99008aceb009488456739b7a3fe40c98e3aace31464959566f96a2070a671c5cf0751331e6798cc70566338ab36c67f25fd59a636a831e8b2f1e242cb54bf86fa517a8f4c8d92a254066a5f91e9203210ec6e842cb841205ec1655663865213f2a68c20329a159861ca8e44acbf0cb419889e0acbb1e848e456598ede0e7ab06c6832c19595621a8ff4ac6f1b54387562b83fa1faa412c1ef0f051a8e2e78681157a209446986a2ac4f1b5418d560d8212207e19f8287103e46b2b02c3e308c6464442c93b88b2b05ec1b044b98b06160425c40ed893208140768594ab9f0b141618e68ab6f45cc2bd4de99bd23f9a7aecf5d05663f625a2d1730ae90c66145831b06321ddc5a24ec58b963b12ad7cd3f1aa210cc6b3511ba2360ea2accc5cb0c76441c8b555838eee1dbc38755718f2256daab6c7770ea103c610280f0978f02fc3dbc2050f6e16625dfcbc7177d554e3c580c12c5555461878238aa9f050427b924eaa7f078c1cf553984120e248e7503d886640f2a98c339233154be3c58cbaaa3f3b7474982a91d4954560f581e5038d542e0f38276a9571c0c94954798cae11ca3acc0db0eb10b2e1b383610ede0b2c8e45471858a3a420a5c3370daa0c7418d81f3029645943c1546f8daa0c6c2fa9554a8b708241c281c6a8533f4c76982b71ff9501e7608fbb057a393a9ecc013002206b40c453d5a7aa0b145df53d5a7aa37f41578deea7ab0ab41638e94a79713fc4e8452d8f0614b461953c586de23924d5d637095115062a0854f13554ef60448424a73712145385387841e573a9aec501027e0cac96a5347aaf254fa99ac6890d7d4c9615f82b720054bce291857494ef42e453b52b1837a525a35cc5bb0d714abe08d90e8a55b10cc7e250d18ac64342954c14922954a9e34484c6a51b1aa435785c4a4df0524276526b8da61b7c19d52678f2e4ef2178c5dd05e21afa921c25d04b218b41b251e18bf61b4c1ef5191888200ac1d35179888e364a8afc8f100564a9a8a5c6d309d944fe0398096a27b00bc1d34ff381a2032c2104de99fee10a47f94c8d867e4e6c1294c89a2e62462643d0eb21ed31ee75782431a5531e63da861087ef1274a8c889d10ae0fda63bc78f093a13fc89e43f7893a0fda637c06918c3018c4884c5f8dbe54ba62ac5232b45313e17382db21ed29de53b91fa97d711342238beb1ef5313631585270845310e30386ce9883022c317825c986759042634c2f8a4e58125f5cbeb088e109c9a38e1a984f0124266800d10fe12d25f5c42726622fac2238c0b82b63e2a5f5c4471a112f9e3448bcd8a46131a5e3c2b3058a0b2470a4bbf977e0ac41618f74977f39141558e20975b05bc1b7819e975756bc87b4b898b76170c35f4b85a6260aac85287fb243d08b640e868102021fe43d2822d21692db62c5926a96d71a3c14f4b6384de08da5afc4e707bd2d2e1a7829e83a31884216863e81eb09a49ec90be81df03bc0e880f496930e4409f87ee968b07ac1b24b338b324a342904b138a1a45ca585c7212a9d2bf6279917295ef0f24ac84af58946499a34fc79d0d3d2bbe12c80832ad9166e27f859a95bb1e3cb0f84a323212b5e3c28ad687ab17341ea4ad7844a53f2565c5bf0b860a74aaa4ab7956e37ac6e8843f1bc10cbe50c832f13a52b06ad192d6957f17042de8610888b11142218dce957b0424b2a4ab7956e11042269056956f40bc2239022955354540fb46ff887e1bfa552d5a325f20bca54fc441089a3b4254ed15f088e10fc6e543d580520f52545c5bf0b76184253bd0e92109257e959927d25dd25563cf86590f0523ae0a3950b102f1b5418e4781851a0c623b3c5d70be60ff430a4763807a177c1d9473d804e064404d46ff874223d4220843d1bd11b6e38192288cc3211c1f083a88b6f188c31f43b5932e2aec2a88ab4826f49b498a407798de01dc62083b50b6e2dac0158b4b01ce198442487c3026d198603b8c410b6e2dac01583b50cc20e921dacc6f08820ed45b5407780ee467c5d6466187c201dc5d686610afa3102342c0710f4916de03b9133175915f601e960c8a7b125c50f40778a7a31042be807718a915f62c5858d07fa258a03bc53d188201dc637942918be118c2c68a1c8a7b01dc2e98b4b0d0a14f4333857d22d6210c11f9105177e3224887863b179a186c85f453d80ee14f42bec3b518dd14f65a586850ba601dc8b58849047e090c4018bbf18164ebc2fa82a1228a323416482c50566309c5c443b58b121634213842922ba317a0a1c48f143d01de03b8b4a826f025c9a88073179a4f5462f407796d604dc646814318be4f545e680710a7a17441da80291626162c2be858d047e2efc8fd8c550db61cf421386ff012e))))) (q (q (q (ReplayFast.packedGroup 6 0x3c9818ba119a65b2a5fac5dd0b0e162ca688ba8974f5b7c5d34bd1860e22fca2592b4976f1cdc8844ba7858a0b1c5b98545172e043ca0a4b6f858a0b1c5b98545172e043c15092c6895f5b7c2578ba718fe0b1461044af895e474491c8b6e8bbb0cb415085dd182e2edc5fa82c5058e2e6488e8b76976f0cb42ee8c172dbe2e64164941716ed2e1e00c825e8bbb0cb42ee8b7703de07d40f981e920d22d86b638c068bbb1754196854517a207d40f985870b1607a40f792bd0e0657e46034545865a0a842ee82af055a0aac5c38b610a8a2dda5c3d6e117252d86382825502721c142c3858b170d177614082a12c32177409c94508bbb586415882b505020cb415081f503e607a40f7877f16c20c7460b8b990bba41a460392c1176e58cc90852c1865a2c9c8e88c052c7a4b045fd563d854217749819633801e0882960c3ed25812d86b0c963d023e0a040638b6100ed5866140832d018e01dcb0c941716ee58f45b0d63316c15b8660b90a31765505e0638077037e505ab0cc32d17ea2df4b70961921462e6ab70c32d17ea50bc61185870b161c148dd56df854204e2b6ec00f046d449e16a9126844f42a443a8226adb7207455e535ba1e220fc40e8681296a173c878884506564d6ab6cc2ff15794c0e2c5858d0be60f7a960c4cd2d964b049814b7583ea07cc0f481ef16e95b56b6a8b4707ce30f2b6bc3e9168e0fac6355619ac3230b41558bf2adab0fb41f28b30ada7175438291f2ada317d430943e987da0fa459e53a3867e4e8ab67c30706752ee62c5858d12c52cb65dc823f16595b36017812923420e92b65c4cd21f5586615982c517ad50b607384ba9707276c4ee854313c52dbe2c4858b16c245b45b78b82a843162c2c683ff12c54f962e882b32ba5446633f868122322e9a9c0c6812d69475e35285b5230944669be8b9697c70ad4b0c4b87a3762ea25bacc07168e05645c34545a31a2e62063d1190a7e1dec3ba8755070e1dec88c87750a7e1d540638b7523ae4e040fa81f303d207bc2a2942117c5031e8eb85d50e0a031c17186bc97c704ccb64832d180d031e5ba80c70a7e4f925bad1d7223214fc3bd81f503e61dd40f481ef0bb62f8ca1696c9168e2e1c0ac8c070e0a50eca4d8b750a8a0b8c3aa56c98b0e162c8dd87052d8e2ddc0af8b18ad8f056c0ae8b26a85b475c88c93810a7e1dec3ba813305de1d525f1c40110d12f765ef8be308c62f72a10d1d7018e14fc2ea87030d7a4f962e1845f285a11628ebd1190a7e1dec3ba874ea2334e049f293810b0e16248eb91191359475e2c38589284115169c085870b1229a4533854513012f9633c867f0d02475c5f256c58e1e46eab61c011003204d2a68c70d0a254e062c48a2929a228c41c49380a9a3161c2a18a2aa70316249c094d12d8328c42a18a28a9a3161c515545d95aa12344ae53818a7e1dec3ba8754a0d3161c2c58c738e06144a063c0c7142131166228ab498c713dc5584c5b828253424cccac31342150c4cc4c459576150c5594ac38a8a15445614b7597d20ac45d44b6f98fe0b245d34b6196c22e4c5b982b316e92d86a2e8bf305622eca4cbd069132d10ae0079380818f031c2158443086e316a215cc63085631ca063c5890b1a45740638b6f188a113c5b04b6f8892112c5b7455f8abe4822b46c77d0ee6197c32d95698d661c3a928c78924a111ae199846b2ad20c743b7968cad7f1e74b46881688370bb420d46b38d661aac2e256bd8f4259021edc5ef0bae0ff49b783daad7706d486756b9821e0b7409a56b78d02172439b86230d4a232c852881d191912d608184b4ad6b173c224873527d646aab51d6a3029213aab59c45529995ac61648e12a9e71c6ca7956af8da61c3ab56c7052525522602b9488ad57182c30285c49d173ad415a8e8aad53036400d54bd814a52f2b53c0a929795a9693e90b90bfd44de2518205226d5a8e27492b30dae0a6a35cc5cd1092210c4019105275e16dc150872b0d715a866b3902907e2413ab4fc5f50be6016c00d556b8e361d42976c07d2ad505ce9768eb902e5165e45488990b2d5a7605080faac1f00ec98045f78bee583a537ca6f13c11a4634885250991428639a85ac8f7f428439a87bf0f8622f445d969b8d4a16d447b52ff8d024bfa783c43b089a3c1ab4bc3ff0c2523862ae88e0a72f04043409396acc75a5c22d56058b9658129eac6c92cc541ae1b493d482971e740a5459b8406166a63bc20318ed302621a8c08950341ac54056298a1658a25afc5fb16bd2d2e08b8b4aad3300a444b53758b9e4dd20ecc79d03b125562c389548f03051c3c04b8180fe4aea000c001170130de0008c369677000459d4c6d800231b2600c00118012e960008ba496cb00045b24c71800231c262cc00118b1319e0008c6698eb000463a4c4b8002312a634c00118d153a61c894e8a3eb07fc8fa55dd874257726bfcadf1afd572eae58a24aab70f84aad54fb86e253ea924c49f24915a5e22f856508495a56772823f19f518de2e58636ad272fac6d1569181a242ca181c50129ce0cac181889c979700045e54be180022f8260fc001183d5a3e1ff8a24a7471a0c98f93a2ad1b07941cf527b841249eab45c3370c21440e1319102ad13090473c568798be144ab42c0c10c8e1f3e3c782050f9d5a0e62f8514ad0310048b94d918aba) (ReplayFast.packedGroup 6 0x97a616d0491f163d2c7fb960d2075308e38f853a98430d7c13045dd8e3e177260bd67b0ee9089e0818193004e089c3e88128982301cc0fa4c0788c64392602ca5714a2122c52a4c0389ce4a725fec9dd139a4f544e84145844a0ca40a24bfba5d203ea5fcd0e72b450fde101806907ed2fd65df8e8b1be52cfe1f88e748e472ebc379447b88321c8c59f847a97e70e4409f940c88d70a2c1bd846a97e3478c22d4be9869a43aa5f2c5d32a2d23960698276919f09a462047f185525b6239fc05500a207da38ac1ed22b641ec32d84788097173c0158681020243c415a8bb9107e21140fd910b031a207445e94b5050e1a9409f87150f0a1cfc47288cf0d0a012c3f844b58cfe12d25efc025088250b25eec2a1043d2f5e1ac81f697a34bbc8f2453d890214f25e2c5cf241d2ef615a94b4977320f48d08ce2976b21a40d181f6976713b40a48134975314043c6951321ae4d725d3c08703ed2e86060864724e92e7e104817b06fa070a5cdc2c925092e5e5cb8b999732057c0ad8df0973333340ae8caa972f571466d407780ee5af25cac077291117de03b85f690cb01dc4324b9380ee590a5bec077268d14b603b852c96ef01dc6194aa980ee2aa25b9c07725412dae03b90ca95df01dc5774b6980ee2daa0c2c077030923ae03b88ea96bb01dcb1f4b5580ee51fa5a7c0772b412d1e03b9578968301dcb204b3d80ee58d259cc07720c92cd603b90d8966301dca424b2d80ee5272593c07723512c8e03b8cc88d1f01dc3474b1f80ee42da58ec077259d2c6603b92d0962b01dc93c427580ee09d2563c07721b923a603b88e8951b01dc8ea49b780ee45ea4ccc07722f9253e03b90e2928f01dc897486980ee43223c1c07721751dfe03b90bc8eeb01dc3c141f780ee07da2eec0772c82531a2c6d1c90435162e03b81a3219116260058005012d161e4db8998881716c420544af887e4f9a1f4c463078109562da86a48443253c5578947091a2b1a0fad21f00524c820f7c5c10b7a184a0f4c5eb0ff1031ea09846327ee213a03bc0c700ee08840f48b3103ea12bc99d8b1483d3088412a8b4703d20c8c3ba85870b161dfcb6281ef006208840f4823d163e09545a383e923a22d0496c883f10ea51640ae8b2316320b7459344af844207bc25780c700ee07d48dc8b4f167a0f542288b3883eb088412a81f5168d095612a906910d21b8c1f48221095e2d542008b310b1248e49be8b1917ca570a2c4c22116aa0fa45a0867f0bb90fa61f0886904420fa45a3422183d2090c0f7c1e904422c740f7815f175107d60f483230eea161c2c5877f2d8907be1108b1d03d2056412a86e304422c742578b7328421c0c90e8ba117662e7c88c83e72ba907a60f78b2d03de2d740f481f5187a31ac5a382211752008c25780c700ee16242c68a8d166a2da40738b7718ba114420f8c8100d6025c988921e96ef12bc1ea8c80966b07a40fa8c3d018e4fbc03b4a8d818e01dc54693ef16d12a362238c8083eb2d1c1108ba90742100c1dc823f281507a61108ba9168e07a4400823f177a5b4c6408c8523120e5461141e998d608845d48b47166a008c063807703ea07a4423823f177a5b4c64285d1151a03ec54892d918792a3625780c700ee161c2c68a81151a0e9c6408c3d152211445b483d518b92cd61f08bb92dae31421f4c3e107d117761108b1d166200c42ee43e997720fa459a4b61880617cc3084b5d83de500419c8b27895e161c2c58a6909ee2992548c4570761151654a84f7152107ce22b90e083df07d40f981e903de2c9c2a283e110d2301c1f68bb917f515160f481f30a8a07d40f78b5d10d22d825aec1e903e6151425781f50b1607bc2c496c7180e10045fc9069182e09543718b928a8b08845cc8b2703ea07cc2c3858b03d207bc2a28c070a262ddc91c8c05004612bc37187032842487460b8bfb17f219fc1f3910a8a8b08845cc87750b0e162c3bf84f323761c3c5ae8bf90a8a12bc9424b5d895e031c03b93b726762ff46088b5d07aa300a3bdc2d3027108865ca911d172a12bc06381f50b0e162c0f4858d0bb21dec12a85110c1a088401a80fb16eb29a452e8927247629aa3bdc77b16fa1dd42c3858b0efe1c3c8dd8b74972b1dec3ba81e9073e1dec3ba8587018e01dc2c48387239215d25c9d5c30cf219fc2608c0496fb41a45be877b231a2dd25bed18d2d911dee899813905be0b9c85181e903de070c06380770ef61dd42c3858928912dbe19c81388a8b0f845dc854496b7170435e4545adaa151462845dd895e2cc48858b54895f12bc1ca85dc8a8b0f845dc8b3507e630c2257c4af0bba15141508b5b16461a2cb564b5b895e5b7c2ee85450e0a17545ad949b172d2d6e2578b6f042a08fc27985d50bba1c142a282a1018e01dc2c5858d0d76526c949872b176a2fc49bc91fb08064edc99d8bdf17ba42745ad4b6f895e17542ee87050a8a526ca178be8895f12bc5aa84af2dbe2ecc61682c3172615145f985dd05421dec0f7823f17a22f12596c70d04a912be25796df173615145eb85dd16de0c1c5964b6f895e5b7c5cd82c916fa15145eb810f05424ad414d85c116de08d45964b6f8ef607bc1b38269165912beb6f82c516de2e7c2a28b970bba2fd4610883f109612bc5ca88a7001e2e9a610d4a3163912beb6f82c517ea12bc5b78ba709e6)) (q (ReplayFast.packedGroup 6 0x4f34936911298873ed46da8fd71f8e172c015863b24da4f32606c6010f32310cab4404ba83236dc6068fdf1f8238c40258f60aeb7344c2268d20828b1b243c28144aeb30a441b057578eae55ac2b95755a11613b2608c43b18215d4e43396caaddf5bbc64e8433194d5bbe22684351aa52c6658c8b76a9f747c43ba4b6d96da1dd266ac867136d1d56a7d89d087031e4c1c0871d2d961d5416896ef19a95d463c98754ae9f3bf4757823f1a554d9e019936685b300e416c5363846a4d8c119574d8cb257baba5c35105315d26044841eae8f4f7414f57458e7e08daba1c6090b895d0639b8d5eae7f027c052801aae7b10b469c5511aa2228aab9dd51114295ce651f89ef1482281c56b89c6ae6f14942b85735844a2732b99d3cb13b95cc60a69280ae5f27bc11289c6946b28d42a2572d967a4a4ab95c71d2d955c9638d8774946b5c9427c8a34ae5304ac096801aae4f081c05480faa5e34bc40548b50ae4b13fc2a25723999e492c6924ce799ce090c1208e7299cf333c11e8ce6ae433fec6de844d1fc95c7e65a8e01047e37caac2c7772b095c7621f84471b7553ee5068a0729f625c2b8dd6ff063d5c66674823d19a15c5e21f8cf08f5b186c3d654198b96506431d57159172211c8b594a919995c4e73a8d12a11b423410b5711848608f4676450f8dbe143ab87ca8d0469550693e85f32a820f72b86cc5f24fa4b5a4a3c5bf0b861b844a3570b8f3219d437d8c16ab5303e486e95a929395c2611b801520c95c1e10780faae0b0f3c1e8853aae07060429b4aa9a4fe2aa2376c6ed038d206e1ae8117053d0326064881aaa2f2d447789516ae031e0c0984997956a15062a08996adff56a4ac456fd967a1adab7dc57508bd52ee69a8d25196a52ec68256f988a64532b1cd191088258e2b38d6710a2d5bde3c1954aadbb086c84885b92db95bd62dc85c10d6d5bce212852908bd5bc6b7883f107ea3d0ab78ccf907de33f2aedd5db1e315bbe0c38572abb7576c78551e7a3ce2af2b76c427076d5bae28093f490df504c231886e90f73c242198f108c4b189403c846310f6504ab74c62d04b55b9e2108dd6adcb171436e868f2aa95b8e316877490b7118c9dc885b09515b866ae82431da15b6637c8799182e2dac3169466a0eb10ec83a53638b724d8ab6bc5732ad615ea98cc41d2632107ab6ac00f247d5b4e2f886e0ad971e4c3a856c9967a1a3c17c517ba2f641ec15f8e60ad8f0804482542d995637d41f88df6a673508ca2252c3827e4ce4961540da85a5032a6ac08729a95b1622f855d27855af61a682990b86519ab56c6dd06415a8e31885c4ad43021c12f56438e4a1c84b555641965a4512b1fd1f325c558f62fa873f237158d63c586f0ac671e343c28b10ac3334347c283e71efd57162e785d32b163b7a976c03325d956ce0ac8e5e8bbb17743ba55a18efa1dcc38752cfa59e3482957d2af21ed564e2f99646a7bb1dd44a393dcab0b18c45d75579ad4255e46a183ef1ab955e61f983f5204155663bb9558aab73ee469083e71f814cd699a8aeea7b30d5c29593d8844f38ac7e58db31f8a089c7e75281813e4a021aac62d06a9556631886dcaaa3044c602554788b6117c20b8574aa7b433c03f837d04b1545e5ca83de86ab0d5412d54c79682131220ac4152165321e64390e89807300c23781f6a96f1e7459a54b5972a0f72a4ec73f046552263bb835106411d2e3a2874aa90b014411c4c6398c62ad2a3fcea91d120ad46f854598f222cd2907d0910436003c907545189e65612a25ca8d047151261878774a85f0734b5153dd8e4217125b6cb6d27b950b68db8c9102ba328aa10c71f2ab1505e29193c2a82b2d0458c84c48e971d2c3ba540da36e325aa05d5931cad50066bc8d81086635ea9fbd2c927854bce2bd92f308b5255e28089568dbb1b7436c85c48a771c7c0c0853aa7ab455c9ea53ef8c561dd29eac4991299484e909859aa76f1acc17b47018b76519a37bc6f70e021dd29cdc2b31b4d4df69728512a68f1a3c841533586a607da990c4df02a14c46a1885bb22614c0e34987289fdf3fbc9818d2707c63492981c3eb07e23f82968c71f0d0e1ca2967cfb907e23f426d8cc971b5e0f9c6d84c0380ae300a960ccf51e660fc479751ffa3fe04a295ac12b25d14a868628dd6a53b01fc27d8258a4f301f405652398f26580c3a8520f8b7208e28eac5fd2aa1474603e9546a3831e443a851b9847249fc84481f6935726ac8b551a983da079c0e3517d836e06ac0fb5031a06229aa8bdd07b1bed21be43784a8a2b7175434591e2a27f3eac1648e22a25f043c6024c5d98ba3ff27f7cfef1a560f9c7f251198d9e266275ac2c11d69438e5a380b0a1c3043c00d50dd81f203dc0fb50d98bb64cd286bc927024e240a865d1c126a143268a7874ea0cb1c7c6194e8b9d16419229cc1810a7142f60b589988a6b1c7c29a50bb804e1f543e094b6a16f044c0a8507b857a0b0476950698e761ce482b4e8ba0d23a2c5005069aab6122450f5065aa7a246281dc34f03113a2e2468a0699a717342e88e6e9993422c2754c85805244fa640c6c9028931fe9a886850f7531aead9892898bb0b2471d4c518592400a602c68f053529866028a61090e4e6a530cc0514c2127452f4c3d8cea5572619c62b084914c6298882497fb2ff44854c3186be) (q (ReplayFast.packedGroup 6 0x8c4b2f87b50426543c80a47b58462597c3da96378462543a3dac7b523de3bd280ac7b504363a8a3bfc0f70efd3d8603f8f5d84da55ba5c4cfd305663a7a32ececd04863562118c65d2f3619747b086050c1604e41188d1d1dea484445f8271002e5684751879d04f230147ae86f580c6242a32ecf610c0a04e411886d50dea1e743878b8929c6197480a54e3ae225a2280ac60d065a277c4858063094635625c4c32d13b91bd6302860d0c1604e477a96370cba09fc13895a08cbb1b5410696c504f21972118c6f504625e6a37ad7ad0dea3d84302860b046257e4b238b890d5254e44cc8133237e549c9138dfe97133d84bd694e32bf218345c4891700c628b42518d18971309e4302860d0c164e7c5c495a10d1240540ee54e384625eb47b08605027257e4b2394e32a72549c0998b971bfe08fc65954e38c0a591c3068a3d0272182c9cf8b892b421a240ee83c9202a572450f827929c508c6bd682311ec145de8bb8cf0af5b1e74bd6512f999a348c15982c91a0644bc65957b3ac5257e2bd6c70f0da657e2bd0cef91d5108c611895f8ae6751d4b484cad847a32b29ddc1472cd14abe39f923e959748fc00b8aca8cbb48fcaaa873f0d164ec2118c60b25de257c87b92af21d208c49dd865d2c86253ab23d0850c7a586aad0c6fd0dea591a94cd76d02653d86bd697a12e6627744e88f6125320c9cac195a10f3a2cd44e657a18eb65ecc13e8c6f1a3a4a64bd057b38eb60cb4bd956378f3a58dabd9c7b504365b4477a46878d0e1d049cf4a4b865a292abd8c27d12455ebe86f9304af5b2b84b2f97a51a3913ae874908509d213ac2fe863caf574de494957a987e60f9468a564793322cf49cf5299a532591cbd4868710ce4e7abd4c6f5164d591ebd496472e215ea666d82411cf2591e2ea96d08467257c119927d046a0534b2357a780c624e2bd2d40b18dd5e8e24f8d58af4335a415f82c119b6447465f579f9a3e1cd4690579d8be6184abcdc32d2f2d5a26b448cdaaf33033c9005797864e2732525c32714954c9613e96c50c2d44fe9928eb105763b6a74bd13f1d2d5e5603489d09fb31e84a2f4fa59d463e941628fd8af275c9414e576d8f3a517ab62c20d0f3a0e7ab51c4411fd5569e0f68366ab4b470c85c540b84fa185a816c45f08b6149c6194eadacc65db26e6d6c508b5317622e85750d5a1d04b514ae39ed60ac471d48f5858a569237fcc5d1d5d111647a86ff088925b624d95a6888b111481684471b992526240849b129125a62ce940b0af125464b6895112d2123c57149518916128c4a849ad9d5a26b2bc8c50b25655e3e285961aaf1b2d04b55578b8f2258943a85789af120b141558f80af133b041578e8c94e708945394bf5a0d62fd2812cf7d204a404cb068f429b1f1e3c3c38afe953f363c54f4aab9556085ab5bc3cb08261712510c1eb2d6d121651e84851441556616193ae836b06d40d481f694ef29dc93e52b7ae4a4ada588c77d2ab12b9e560851292db25b4588848d15cd4836017920caf0f11fc510540b8e3e1dd29dec47927795006a00940b08761134723578582820cb4927549fa93e170c5e657838a622c62b92c117022607daacfc9450845189e313862b136e2a2a54fcebb153e36325a1c55d168553d6529812713194fbe3cb9724928b189c9f74943928a250a8abd47514492ab629184c2928b455c4a2848d15592a1656f8a84924b53d4acf8925091624a2bc0ce9f25ea4f9c7d8577f855e0b14747577d966a512abbdc32d13a51bde31686290ded5abe3ce96aeaef32b146204aab80622aaa6eecff91bba064472e52a1a5924a82bbbd51b23755dd684393d69bc7378c0c88e6494f30cc41938a78aee716fc2dd85c317e1587639d81972c395dc62df85bb0c252b1696490c4955700a40168d789287250c555848f1589351e50b8d4714295dbe9eb9087269d396e72d8ddb03223fda34bc77d0ef21a5ca3a576da5e6117aaddc90d094627ba542d5bb1509505e22d941708bd5dae6c8845e93733f9c9258eb0934f409c9258ed6920f269c483848d13715da6a3a8478aecf467454657658dba491284fc8d5213e4d0aba5ca2b122e123450e496f92de278c1b789cead7f0b1492556b783ca070a60bc799182d2f7e1f88bde8b1b1e842c6535b856a4d6a62dc4f718b55a7615796b6a34711348d143f789fe0fda5dcc02f17712b0e2e685b68a9f153c561563381965a72a01c02b28055666349974a8cb71e2cb19447b8cb611ea2afc7950abd560619b96bea5b300c496c524188aa490240dc69310352d7e02b8b5eaa93148c22885bb084600642de84c689770b4c1a685bd0b76560412f4329804a12ea04ec3290139468e3119598a0871e2c8d14ebf8dbe3afa81bcf53206e3c748268625208508c687b82312a914ab616182c51c654a8621392a0953b2a748148de50882413a7e4cfc9087e4ab27e4cfc908523f42bb1c43f283144ae7f38f43205640a4b5b8f7c9f8344ac7e0516da1ce45b26c8cd9108b5110e814901d0886409a97ad17b25e95bceb79845a96970bdc5a582fa9d270b141578e92aec3422418e563fac7e1852895d12b087a110c7dc575f802a08dabaed1070c713eb61f68faca2573f447d884491f9d310e621912b1fad3f1e5a084ec954313cc5504fc19fb63edc21f8fce9ec313fc0348d1c9b6f) (ReplayFast.packedGroup 6 0x354667897130b5a172cb8a4d499d023b8411f8cf499df005cbe94c7985de469262ec0631225310e19389e8981b244c50c8a172aa6283a5ccd31b06f644025cbc62d0e512e2654697449357083caf34965a2e601621ebc5ff07ad2586b92829a92bf2e247ad47b5a27e3e92359c39906aa1dd232ec5c52da62512119c5f3296908c638f8b76830308f467441318eea2cb433240598262060402c8961030204c432e823100b2185c1198fcd1ab231bc3da85f30c2617644af42338262016430b81810cba08c435987b50be6184c2ec82331de91ace09880590302197411882a118de09fc6b38d3f259210fc2f986130bb24f9c66d4059830204c432e823104fa19dc33a8c6f1ace1acc8cf85d712ca30342e18ef500b25da49648051247d016602c977d0c565a924b2c5d7233e47cc77a46b384fa31bc6ac8667054234fc2e5843f0d66303430d863b117222ec4238803275e336c89988f119451ace13e8c6f1ab234fc21f85cb0cce59149bc827b0d6622e445d884710064ebc66d91330bb2328c2e291910be634da359d10f222633f46208d508cbb197413e86b312c3467c2eb86130bea3bd2359c65d04fa1acc7e68d592b0e4c5c4afc2431d991acebb886170462515c6a485f312c61accb57465d98de0a4e7458d58845f283ca739197208504c609885d9262e44cc8cf81810462100c54e85f3045e184414995870cba0834778465d84fe351c3ce90b908261b3cab44293826217648cf84030be608bc3089095001e08c41ef91e1052508be098919f080617cc0c091330bb24c5c1f086770cea1834117958708c2199c54e865d14f20cc413d8a192dca104c22d465d9a3a3f5c7da80630b9626aa117c60d0cea19dc098919f080617cc84a8011001e176498b913307c206041ef895f0cce2a74a068a791a3a3f5c7da80632346310c79b97e123c504c611881310c0a258411782338f3a09e4b6288bf0daa555416b870e845f31e41fe81310c1a09fc964818112ca19740c081310c1a31e41fe827f25922594193896104e2098c118962d0f3a5eec30586050466513cadd853d0daa08bc59a8b9920de55c4387871f26d631742ba97d9172e090c67e8d511ac2359428e909e92cb34747e697ad00c62594a274c7992c204c43058605046608c4201805923f649f4842916721722e6636a95710f3a11acbbe894525a21c3a098c18112c217d409885fb173231e2627c33114312e66201927d04f2197419892c4826308c4150818112c2182433a867704fa17d4bdd823304f65f9c8e488bf247e5b940078041002e4a5c2e184c5026235c45cc83312b0e4a7c51f4b999fae3a8c79b8db51faa38b42e6821700e2530a119c181046618143058ef52f22591c275916721ee568c38f94b6846706044b085f5046609ec54586110bf61754119826f04e213ac11897bb07c20a84b10840307a2421427084e321ee568cbea8b9905f656e4096801100664bcc7568a9d2e76269a5ccc39707322c7ebc181f692c3060477a46ab88f2036491f41818eb60604118950f2bf2181430683fd0bae1b4cbc8961b03ca07c43559589006e0edcb1986f28d5709fc355896083031d6c0c084028d571accbe5953e8303543c11895f90da618140c097ed052725842ec86ab189e1acc17690852f965f3c8df950a83031d6ca87860b0c0a100c5cc84030526543c30297ed046257e436996af2ae21aac37e86b32c5a251458f857b0302116a58fccef19e106061e886d30c1618142bd85750e3e253c8df827f01ee03e405380a12eaa060458f4cef99de11649164293aa1e182c30297ed0462100c14984032a1e182c3028b99a10a01648b395f921ee13acad1871f2f910a4e1f082a119e25724b8985cb087e492c666916b107e212440e87c3173236145ef80e7230e16240398e811d3a470c8f1833d0cf20a4c1438e8897330f8421f82a1249657e41e883c920de5f645cc57ef97be3332bf6d50f0c1a1d6abb1ccf12b925d8cb8954e3965a171277ad4e31de9402e0dd80b28bf7175c8f743d7a5de0f5c80585fb063d5fae10680faafb7198cbed57e98da60f72bf3c27d0f4209ec8e493a7247d5f6e06d827696975f6c3478b4aafcb09ec91f57e38b860bd41cf829f03c6497abf0c5c30dae4f7412f57bb84d24f4cbdd801508d60962befc46b26195f760408c32afb70bdc99c82f2afb300ccaa5812b0146006abebc0e719995f568b393eeab7356e40c08209162917de3ba85f70dc15f4e00a81890e7d2dfe0078b7e96970bdc5a5829f0026006408990dd01590c6e36e831aa9674f4c13494b2aa171e74b62839f2a1609fa73dd555117d33be73b859119bb39ec66e823d19dd39ee12182411cf55f46012802f19655f3eb62827eaf9b175430857cb8c5218b44a74bd197a24cb2be4c79d2ef95e46bc89646af8f06fca11554baa96508c086810b21ba4aaabe2c1bb2c6f00ccb1b90ceaf875c9414f57c1a846097a99cc1bb00664ce409880f701f21e0abdfc07f01695ef601d9610af7709a445f555380c60804aa957b9a33e17645b057b7875a029c01f568d81021162b1bc0f901ee5bda777c23f1ddd4dae9b591e50026006400b976124211f263e481608f6b5a34512423184621ed4b2f96371a3a5ed6031827d122d5eb60318918ae2309ec93e5689858a3e8a80ac41308b1257e13d895e8f6b)))) (q (q (ReplayFast.packedGroup 6 0x59f2297c235293a206c5464119823214ba52dcce1055e332a527c09101dd25fe52d897f06de293a748c2992aae2e4a743ced51d0e3b24b068e909f6b00ac6c64f37aefe565a749ce931dba0aac7cf4f319e623cdc15794709e6f3e6c1558eda9e63400c7b782b31d6124164838905091e26925fcd2c9210a5f6a47acbf926591bfe37f88f51da60b1c6fb4eb7829e1b7c58f92d69aa306dc0d5873f1aa13646315914c9aa306dc0d58b7c9a3b4a1c31d4c31810e30c25c3c62d06b62e1c5b44cb98cea305a621c1ed06c12e9e48c809112ed2e6696594930b892d768a78750969717cc36d48739d6e16b23aac083174d1256248849512311ace00994c88cbb2d1c955458d821e2d5226fce3b087e390a252c4d70a590ed679b8d1d1f7e3ed21d2c3e31971012e1da879f0422466433a85a712ca012c09c83a50df2219460b838d0ad607046788a110b1a58021d2c3b500961e7c10885a72332469413e83a5071215ac0e0965f2bfe250434e80631a450e9602581392b9233c4b2f9713087e28441da804b027233c4b2f97132b9210fc3cf82110b4e46644b292172fa246ac420886d0b1e199c1d2851507c212b4031952719650e96025965f076a1e7c10885a72332259490b81392e265f44ae48cf1087e09ec2839645074a116c620929f1a910e961da850704f650c494b404b876a1e7c8e48965074a19d410885a723320e1c30086070df225a4213827b00960a8433384a52c4e5b9416982d50c3633c426f9419215e4f9c017942c894b310c02543a580960cc4517404b876a1e7c10885a712ca012c284867504f6466437c86b304fa47241c386010c0e25a43aa860d0dc60dec1508667074a116ca9e89452c9a5b9433c8b4b212a003c00e83dd094a2d7403483e31a290e9613e83b50f3e47244b2804b0cea08442d39199070e180430386f912d2109c13d86b30c1a44ccb598cf12e263cc46a8404b876a012c3cf82110b4e466413e94cd2bfe2842025c3b518021e7c8e49199070e08442d3853f12ca0da433a827b04fa199c2138fc9074a4bbc28a83e10c0618241ff96e50c361974899931705a6245c02580631a25197621382a1076a163c3338fd72e2633c4213827d0cce5f7c9d397d92d665f449b543a5876a19d43cf9199070e08442d38fc9084e0dec8e4827b0b1e199c5a591330bb242545cc845b0022007432e8d9108c212941d283e1259e4a7c96044a5a44e3bca1d2c4a510e621b43e18841074a344c7dc8daf230e3cba32ec79f0b7e170cb2295330cb92d2e21382a119e25724ac597131696116c6c28c410056352431180711faa5fba368c6d12fd13f6e09f92509a9b540c7ef87391fb52e5e1ad8b9692eb1e6460b8b548eab1c0c4b2457787c635321dac3b512ca18344ba87552f360ed44b294b72c5a1d5433a86f90f321dd430386010e3e2664a858577088a44be19389e68eab0ed44b2860d0eaa25d697785108eab0ed433a827d12ca1be460b87990eea09ecb7487030c1a199c4ba81390eaa57fca9e8c6f192e33346908cf5225e00ac89fc6231fa91d561da87990cea09f44b286f9182e25d45c981390c0e18044cc87030c1a44fcb6c87551fb207047e092968eab0e347ab89dd12161d54a61c49f2b9125d61da860704fa180433a879912ca1be43ba871f13321834b1694b72bfe530c2bb8c6f142a286c4ba8d1ea987181c30086750f32530c4b24b5da2162d72a9ecc6f1a25542e30386010f32530e37c87750e3e2664b7d54b7ac5a19d43cc86f9182e1c0c8998b4aa873113498d4fbf87ce3efaa06d6e328cd4dcebad8c96a6d73cc4857535f8cae12aa98dc02b215d4c3631190aea5a30214211529f84fa199c3118c6f215e344a221c443087a10fc82d43b5876a016628c8058a52f33c4b898d490c46354613e866718de35448575287a20e0e9a937c39f0dba56728cac3870af53a8e4069190941f2854507848d12252f5e85b8bd697e311bc22c49c381e24a1c4e14b5d9fbe3ce47dd8d23234636e25a5d54b16950ed61da89650a264bbc53c458d99e2572421f84df9cea5c621dac9650a264bbc26f9095002644ccaff8609043619dc33a827b0b1a0ed41c38b5d16db117c5084b5d8c123a8c2bd954716d90ed64b28513262e182410d83ff0c060e7c0f28b5d0b8a0ed4bf193892c064654474853f0d8628acb758a2e876b09f42e2839f03c61634aff821b26362fc4316841b2d9615ec1da894100c6347a916c0251aa300c466644dfa45a25941ff86090cee19d41f086671aa2259428996fd04f6199c67897132b92562c21f84df1b0a464442191050c76443c30d8d4906aa2db226fccf104f609f433384df1a92188cbb144df872e3104359930d2a7a11cc26f8353001e2df2312ce9b1d023a7c73886251d3948b64b2851312ca0ffc30486030cee19d41f0839f03ca2d749164d518e5633c4b8995c9087e3542916c5c50c36199cbb151978b9650e48c5513f89e6259284fc1eb03da016a821c29f265a49ba7ebd71319e257246c285cb24965f5cb1c4fc7ab2617145d78fc69fab17349b982169f9b348c1648cb29f932cf49c44faf9a5610fc6924fad9f5a0afc1548cca9f5b343c1528ce09f4b0bcc9af82fa9e6f5ea47d68d129deb172cbae83a89dc30f744b18053082642ca751c6030c12580c38f85749b6b3f247dc8faf1f61) (q (ReplayFast.packedGroup 6 0x5ec390959d06cd5a8e28983d10a315a2622b8756961f01fc58756739412125c503566f8152124a5cbc3d1172d124e103966e892359cc2488493147959f613e853d079246eab39ca15093a285a02bc05702a15956183896084570c2411581f6972f422cac749898d1e2e5c3ba497f931225fab06c1911b9d57f664a8beb1a191d3ea798c330e9d57ce4a28ff2abcf1c0caebcabf2525573e8ed955716ed5716974929eab7b28445168a310c6a4522addc6052b7a26daa24d5d71d7550beb77942e984347b4b1a4825811251244124087810e20943168c20ab73188cac2502fa05e35bc1f39038ab4b56945fc4ac1958243daaced431253a170c4b055978e8e1d044125521aa420bea8b8d5c522e156562009612ab27439c9338574aabb176c2cf4aa7954e5572ac5c7030c2d5126299842296b716e45ad435984e25122115c08706b208acbc941178d16045a640d725190139461f38e50ab0b172431f910721e155fe87a8d5694b7296c15582c51a1d55a69828d36a7d7357c66b82b31a1132064b095571809284e2df85c30dc225124e0ca191426285c4e08c8113cd4dae2949748a2db0acc8b652658be6545a82ccd4b04ee5f6cabf4f978b9e4faa7a9cf531ffe3e5c82d8ed720b2191631186448f7f17243df506f8326156a4bdc42d24c914f6837853d2f0e28f22a5c97b0a9529f653e8e8f26d63abaaa3c1f1023a50b29eed3dd0b19332e79b8ccb087a3aaa894d1290616421aaa1c67712891a363468b2693f7243448e86c913f554f603182492be605a2a81d71d2a0554ce21f8ca693f72464b75891c92ef25dc520836f13f5548e0168fd4aa175cf46a15503ad463702a64cddf1cbe06447fd54879e8a01c46e74f8d805632427a6cff920aa414c7c6969d1e9951766b784491ad950be6a18d390876326a9d1d45d14814bae959942ea55b3cc484185529d575e24755527f87922b62566c54315992b7e00d8adf015920aeba5882a9dbb0acc6824d6194d6554c52e4c51801e005c95649bb85c61c14905499b8cb257622c3d28d0d9e06122a4d6f526662b4a2a3c5490b0e266c4dd854713690aee28692ea856f358462882bb056e3b721e5c3cb2ed12fde042976895bf49fc08e4a85857250247ab454f95be2a122a4c54f0a9104360868bf685970e14165526786fe499a139c62904e508b615a822ca72f1df4ac246ed840e1bb2909c4ff24252ed60198bb48b17078c2c54a37856a4e5a322c2ab2745190e32186450ff1152e5208a370a9625daa27c663255a1052a14c55313ad25364a685bd23a5466e15c86c11ead1b7614786dd063e46fc8cd52ad879a24aa927c5511455050ea27952302862462483c2032bf924161b789f89203241c48284a3120e24044825215882a0f7a900c3711461471e7ae87749bbb1acc8314a87950e3772833c10f20cd42be74f924b1f61419e36090af052d40160488916899313bc26444e789ce07da754cb870ee9351e6a38ea90932125c48d4eb582ba057c65e4eb3a3763cc208bc29b0532045c8e3482b945627a44158a2e84e709cc9004ea99232126c51e4e9793e2485451f46d98b821b64aaa4c519d660afc80242b99d2e314415c8eb51be50ae615d82b91bf93a5e74b92ad1d520b1c6f84df99bf250a415d82bf1d5d37e6a1496891d3d35868338fa698a30af415b82bf1c89295eb9282969253018c92745539252573caa18df88a93154c2a4404f9ac2013c651465f8796197c23949299c7e314475849239252248c52b53d5a17249f49ea517fa8ea42ca49cd48712712a1e5439672929b45fc0be894ca41304446644b1f8da61bca538c4d909ae2c7a495d42d08f124a6494892b093e29c2494c4a1093a24a220ac01b285a1052836c1e721992c363ca920895a333bc11b4ac99fda3fc41f38d34929325244ac848315a115265648549161919b6363866c95c7590c1b24a87832a065c6be42758c8209d49574a7d95c60b0c1558e1a855b0ab471d8ffd056a3daa181c203060524e6543906d0936125c49c498994fa2622554c12d155152de1679086a02746048094d7f804a00bc6554997a3ca265c17c4a8fa53e2dfa542cd7f150a125c5475353860e4d4a9eac47508e60364aec494da3a645fc2e08c22855b0ab470d82c71f210ab615682af1cc1250e4a193d51299524e0f681e7038551c6184830b1fae20940fb536b855a37da4c4c9a106da26226c3cd8720f23aac21a936b05663da2621c2c5250925b62089769188646724a6c96d129612044a64a7d86e20dac53e46658cca1dd2a16c0d52d513bee77d823f1a4950666af9071847e3c6a543d48720e22a1a97ec6ff28123cda8b6d3ad0ba2085c97e93e4a04b45b48754e87ae4a2da24dcc9b91d0e492c812490189162402491c923094629529b5d6551b853cde79b9594a66f09bc186929f8366069c0fb529798be3a4c8744ee998be3a4c96b4665951a1992746cd071dd208fc74652879d763c2411f8d3a99031e2c640466d8f1619b4b1a5251847e33e28d2c5d1266e085a755ceab1eca0acc7f650af8d264b327ebc1f706ba5e4a7dfd089064126be4d784a1120526b6bb38236932f2d048e9492f80c624ba2a0c541135a265a786d0e923753b560be85369d833b046a2823f1e193b2693e8235293a57bc2fe81eb03da5e0c2784e93ab46439c8754ccb9d26) (ReplayFast.packedGroup 6 0x462a6a8cdd506d91dfe3bf8ddc86db38842fa8235247e005402a805106da36b46a8833305ee0bcc9b39673158d35461b68dad1f4248fc0288055001e17d411a8f751aa217ec30b8f8107c23d8abadce211d2a2fd4bad924a9ec7388474a827f21ba597c2c58f911ec610fc1ca97669aa30db46d6923f00a2015400b8015001e49f4710827d2ec64e9c56382091aa206d492a8bf5255e3e7c3ab817d17053dd619b881686db343c7ba836d17d63e82b3cc335102d3dd668785f5046a0ccc6f1ce211eea3a521b6ce211d2a378c1b68f7584863d8a6f1cfa11bab098c1348f2d23663e421b6c3950bea5ba46f18e211d2a3e842e6808d00463dd46ea8f2d013609fc3fe8b2718de487c7c896792c06039c1b6891e9bab48fc02885f5046a5ba43208e211d2a0cdc1cd839d255e021c33a8dd50c2e17ec7c083e1163a437cbb3cbf524955d8e33a892a9bc7388474a8fa10046037c3208e211d2a1734046976703ea025c3dd90a52ec648fc1ca8051041a378c5fa81f7034e21a2bb1c26304d25d8abb3c07300e25d9c7c4573392160c944865425874e026c4214e218bb2343cb998f6302b25094710577d8bb25e72bb3c8cf1e595d8ea528f2c9bc736b47ba8beb1f3e1cec0cb875312e63cb41048de2aebb467c22c575b887e3e42b99c1391a1e0b9471097331f025d5c0ad8f9aaeaf10042be573385ca388416f8f75226636b40c88fa11a1e056c7cd973307ce22b47c357338b962fac8b588490f864f3c7c848ad8bb217cc1ff88ac8f7b172c21f83f11a39026e038880f0f7a44148de809b06de16da7a4c6230c423d22b98c73f24213f6e4e689d113c627747ed890aab9f175438193f327113e361d3916b1f1956f6017802b1b0555be977927d175555b68b792a4aa9b50b43ae5501a53e1d5aa71ccbd193e357c9e08d5ca9ab1dc4ab654d18e8e1d04358947b965a18429f9c7470e822cf4a715197887e465a55ac941093e2ad283ec1ed02ee5a7a65dd1f30095276e2eb96d091bb519ca6a81c491435cc483e4753a62a49b42db46f18ace1c6c3cb83890ea5134e1018cbb13be53449f984a3092e122c48589d313aa034436385010f1a134c37883b911ba518cada88a112e651ec4ed54d18dc6597a65dc78d04fa32ec48554719a1a341439b8d0ea00b20f46614f05a00a2842739cf051ce60acc773543f86f60622434c22f10d10c5618a8e86a7e351c44b0534d8b7a16e4a1f4ee1839628ec4b944e18cee175c1fe85f3168217144a284e107ba3b849a647c5a7e21f1258cc1bd2ded14962928b1895fb0f8457e875aa457227c0ed922aa3ff1a0408091fea9631e5c4338b34a0db1e8c59e92e50baa5bf435e86030e821d343ba8b01a1b61b823e2c50707922c0483684788777030487e83bb0f894fc61e487730efa141ca804971962625c2956c78d0f122912932c22f041a4ab45b951599e6227644f193f113b9290e1179265041a290c04f8bfa948708bc93292e9073a09e4106827d22b2290c09a83331d922e5c30b4a43845e290c932c27902560444087970d06761c3493252ada0e604ca932c22f23c34c04874833b255204d28e5c1bd2a953a5e1f0861695df08bc1068b7286bf2bbc1af80870c5252c2521c33902690f3eae28774845f09e4117839d0022003c1e78c4104ba55bc31687750b8616ec13e973323c22a2a1e7c22f079e0ffc52140b7a05a116c05b877494870f3c4e0c27d07790f3e1178033041a499413c822f24fa0e7401c83cf0da609f430b83c925be543c32dd5e32b990f3e0198279045e49f41ce83950072004c13e865b07920f3c96f91452b1213b44e08a430c1604ccae791f9173214f4ade4a43a4fa4a5c19d49c184fa45141ce8395007600cc0088339025a2a2ca87954d153a3ab4508465b806608bc007820d1de2472a117c0332b1200cc1068ef1072a09e401c827d045e185c1de81ef06720cdc382961b22e628d49568c76845f0e741ca803304f200ec008800f023e0834191827d247e03ec5a8840309e61c3455f8a8b2bea0974a68833b21060ba40968361045e5b4c289877525ca5dac6178dd7138108be27985072a9a196c7f98dd7045d196e13e845f1d5a14fc27886c30cb65bac13e8a231486122c74b554d8ea240b4bab54d184f2004413e803b08061c34545825d001e48fc1ca83331dd200cc1ce803b0022534497281330ac25534baac41f2e6b375c5084c7784fa31da8bcd735137927c68b9950e9393272411289f0942f3c248bc8f0a845f09f450c8a17142a14f41174131928a04c28e3d2bb238d5d2631182529e073edc9258ea48cb728fc50f972f1482271c4bb865b1e063c1439680c8a54b00ac9529262ae7b0e54a9c4c7793a226f44ef8c7713b94b5619692d4ae3b2fd44eb49799472291491b8978ae3340848088437203d40f6224903c825f00cc054812eae2b59847195161a2c2413a3fac73b0c7d08a63418abd04521fd2a5cc2b529715bee13497bb22015bbe2b781caa96f0b84a5b4a09941224442518a06aa8f07b4aa356e9861e08d2181c78d06055b8e34091a4adb31cfc8ea56af886a3c2ab54c78d2d5159ce054954aab8b18b412e4de3a0fa471457741c9840e0724095812d2b891246248967313fd28eeb578a3b1bc55abe71f8dbf03263ffab54c78f1485121e4ef89d5090e2742aceca5712c2))) (q (ReplayFast.packedGroup 6 0x44143e1883f103a211c88485431cda08a47318063279a162404c8e5906de18bc6208523050e109433c92c90be6478a0a5c06f029625923dcce6f04c2393c0378e69198a0fcc2e58d8327e259820fac2611c9e0094662406f80de396473782611c9e398421f943b0b9633148b588490f864d046c191330fea37f2037c06f07fe17cc0fa406f9cde09847278e61087e172ca1d8e55198a45ac42487c3107e212c2798b91171e216c6fe91331b06461c45a93cf1c2201b403781fb119e382412087b921f5216e66287f5847e090c704814b1c6507d666281f50fea184c2ec8dfc8feb07d412183bd1c65149e200896484c309842008965198a467c6fe823f02963822130c57d1bfa33142eb81f5047e5b447044231887636da0faccc503ea38cc1218dfd046239847378cc503ea38cc1218dfd2266360c22382411c12199c2e5943b26ce5bec70841f59cc239bc66286670296382411f8dfd2266360c00f81f51c22467c84a81391c9e004415082cd0b962f7c3de943b23160db400585b10b6a52ba0faccc50296382411f8dfd2266360c737801f1cc2199c31181f50f7a393a118d19f1c9d052e0a5827b14ed052e73785f5046a0c1c1b6923f002a0e5472282310fea273c0a5833f0b7609847084231872a39142fa8235060e0db417e923f002e0054007927d1caa5ba466286670cea19dc59397631cc20fac2938d83226637f45fa80230b9a085c3fd8801103a211c55e918b1cc6393c2eb82308a4f33141f5844701ce587442d8e6d1cb2149c918842494ef1fd419e832304d209c470891fb06da0cfcb8a47f59cde33143fa927d247e395400a814b139e16ec2eb82611c9e38441f394271b0627d453b8e60939f17d4b458234829732ec2fa8235060e49f46698779139e052c30849cf8ef239542eb814b1c9e37f466280230646273a669ccbb1bfa331401185f5046a0c1c93e8e55064653042eb8e4f066e273e30b8fc71092200cb8a906b275d1fd6662826304d209c44e78e110c46509c6c191331bfa008c669824f214a1fec10b82a129824d343fa54c18bea18443099643136d509ea608cc4939f09c48fd89cf04d238446c18cc5298239ba4e7d1331bfa0e5417c8bbf139d47ee18388a7295a005c5b4870b0cee47ba0faccc5236a111c073918723661eec13181f51bfa00f48fd41f5a14a0cf40388cc5003e188c11f81f51c120a842fa935306da001c1418684a3f7509c8fd833f1c8953068da8e60a463550c3134fc7a4620f842008e612316393a613c5d721dd29de1f091331bfa29dc2fd91ef1cde393c21f924b05424d341ca8bbe94ef17d453b8337046929deb5586790e1a39a4385860b0c8244cc6fe8cc5004617d47088271136e5e347e3868f0e3e398c1b6810914ee44ec22a96172bf129de7318e69198a396453b8079184e3952a1dc3f1198950965b589b712c95086854897aa7e356f42269424a6cf188cade8d1ca6cb0a941b646d78dae5082543ca8712e531ae50a8913093e27fa52fcc6b0912127c52f41c583da079c0e2535785d25314099856d2731102e854884b0092118c20583c2a0b307c418e948487b3352cbed83d920b14cd63bc949929214c3e91f804a935b1e8413d89aca5c3012c13f5251837a1d5a18dd1ef15160c6a387c7990e1d3eae3cf92e0833305bc0cc4fa982224c3a7d3c3ef231535366a68fab1f4e1cd47d451fb843e50ec166836ca3430404848c1951f4300bc09491a10755283e2e585429233519cb5081c288ff283c7d0891908fe24527d0c4830932287a7cfc08304e657144db4f9b88e609cc23a4f95a982116a65cc6f919713e4613695f49f1307ac99a44e789ce1dd27c3c39512c93e063cb89869dc7348c1598d02933f4944771499d8b9e1a924c3c20d073d25f6b068e4c813b26744cf897d130e1e2c04e4aa995525c027bac68f27e13d8e155924a9e5b00a49a84eed80e2009c08081910d0a4d5a18ac1f706ce0c543ba483b854220ec15c49d99fa236cc7d18fd31c564f047e544d393c2277426989d8851f0a3c36c4ea3aa065c8274ac5d92da1001e003804104a2098c11b4e218eee1dc454696e89bc71dc41858c048d631ac4ba94a83926e2a0c6eec499152937561c3833a9b5b0b3410c4d518baa4d92687c19112e532ee2fa8237001e1764848948323dd2b1e1838279117d281622b91dc90c332ec30b436d86da3bb47108e95047e343a429c70d26791fd61ca8bf48a8711243fa436d86da343a1f4cea329490db61b68ddd1f4219041378d511b5a0fa42a185fb0c2e3e041f08279099a01f41ca8ac72eb5150e13d836c87d30fa413e860d18dd0fa61b68ddd1f4209a4796826307d2189cbb88f8907c22354409884710c23b147c083fd1f223e1c231897a87d30db41378ddd0c8209c47d08d511b5a13343868f9b136e1c2c37d8e211d2a008c1348f2d0c46098c1f485d70c163e041f985431f1223544068ec48a872094299842708aa281488485a11f3e150c50344cd873607da1f4cddd0e1a3e6c1b68271136e1c2c37d85f51f4235446d682691e5a188c32082630b8a1c7c3098fc716823e541f4881311aa09447c4806b2b3e11542d095f887d30f846a88dad06da09c41378853108e37547c490b323f63e1c02484cd07d23e426eac0811baa567a6eecde31a1d37567108e950046114c7c88f8107e2) (q (ReplayFast.packedGroup 6 0x40434093a48b2f34d46928bb91a0912b67cb8ce28953018c47f409787363bc45b7404d8e0244c2003c4ad000e0b9c172806f059a0a847338e1f0d02192c726804d0dc6165c661404d85ca001c31f8e530bb212a48f98e07009a18542f084ad1cce192c72683e505ce01bc2e78e5f012e464441f884b078a132c54c464b895215f231fc4a905ce0b940378007059a387c34084ad1cce176415085f30c2a330c37185970afa39322cbc3f32ba912a617382e500de001c1668e1f0d0212b415083e10b2e18342548e530ece393466195d51cbe330c13e8e6722e644cc6c080e712ad12a61dc82e705be165c91c800705ca390c256806f095212b420144a987c2176401e8cc32dda397c3338e67095239acb33863e8953477450284511b02395c073807308c6102c43584a88b2f0ce42cb463f8e72164457f4597af7212b600382e5095a109c1d98e4d1cbe110404b43b38bb200f420083b2895b0b9400384ad2eae3932256c8ad05ca12b41d2c3a507e23942256c2e5000e0b9c45685d905be0b3404b82a100de173c0468f8d108221b442288bd107e212c00083a10e1a13cc1918cc31c3e390c5c58e531cbe039c34080490b2e47bc54586111c0e07a4a0993fd21f6192c72b8461095a0e6c1ce80fb165a032c8168ff2895b397c66180e70b9e02347c6884110da00ac256866d221512b625684f512d5165e38684f30646199c13e84a9095a2504232858f0406117c289853f09960f142f396eb0d421ccc3978596812f44cc6c0400785ce0b9403782a1000e1cdc5bd8097118a18fa1d2c3a5197923162e486a5240a23c231fc09716f644cc17382e500de001c39b85c9054235f421f86a511a2211c2648c90812f0b9404b9133233e35e22d8d1c31882421c9fb409785ca025c8cf8cb6812f2dec04b82e705ca01bc00387370b920b341508bdf233e3924073844716f2022c35284471196234446687c1220a162431f85b1118932369eb908723852f7e17282cd233e385a5bdc09722660b9c172806f000e1cdc2e482cd0b6a1a046b98beb0c7e22e43e0884711e2385c01e85df23be32c470e8e1b032e4f3a04bd13305ce0b9403780070e6e1724166919f28022dec2da86810c7e35cc70c8e17117201cc84e802b0f82211c04b83a70912386a5bdc2e52266467ca0082e700de001c39b85c905421a9446888cd108e441431f86211af623c47234b799c2e383c477c7370b92188c2db88b3050f429440e828689930fc48b542878d023232083c035240d0386317977528cd001e89982e505be041c71a8d7701c238340388623196a007c173806f059a385434085c9050e4294a528263000e38040f48e3707fa15f2003d0a50bbe0b7c17282cd1c2a17d4320800726c222fc65d927d1c4248fca418e3d2c7e19dc33a8b27002e10045a0871f09910a1e3dd91871c75041e16f82e51aee03847068cb505ce01bc03885c9020d038616f82e51aee32d4173806f0b9203848cf8e35238638e4039810797be38ea082d6650ff1038616f82e5067a0384072d19f1c69038616f82e51aee32d400f82e700de0b3470a868116f22dec150844d2d6a23c441f8849103a1f0c143800b020a1624083926301c203944774e6dab4a09fa727ccc31a1a35bc5dc8d4296df280c1ce827d077a2dbc96f84851c9d2dbe5b786169cd32dbca054e4f84f209f430b83bd06724e1c3828e4f18ed0c36186949c9cc7116c8b9976b0a0e284a730d311220203ec5a882cd0196490a72cc9c122e508a61148df70042335a72acd370a89393e1ca8f370dfe043c11792e915dd39164b08bf49c67027c0d18e11a1124372089c27d052e55cc748811328f9099e3248266918f0c9c11282468ce30cd4b3443298dbe23a207fc7a7280658ac9a8404580e2172c5ef8623031e063400f9109139e45ac1948787107e038485294a50c9219c446381e101fe01143424e09917a23e26fed549076e0044009949e9bc7173443f8803042d19162e686448a7b14f413e847e9b07001410b4d1d85fa08ea669c5672b45207e16381010d02207a1e9c3d3252933169ef846c90fb1ffc45e8801059219fc43e941a990707b47c44bf78c523e425c8c43f20791fd63b787f48b1707b42c54b638efa378a028c05116c505fe0bf9758971f1e4ca7d496d8b7225b24b4c9690af52e1ebb58eac959713ccbbb4a778baa5682530cacb117d129625294c694ab0a8497e4a518e063f224e7c5cb1a3922d6103928086570cac96148a58d263f5a36bc5c10dad216e2f996068feb1de45c347ef8a165e423dcc6570f3e11cc23c964b03ce03542d48b412b3e135c9ac476d8cae5cb21c9c89922aa22941c987ef04ce04ec93b448d94aa2944530848d2f61150e1c887850d921db221ec03b2125108e2118bf7083910a621f843d08524112242d50909090dbe1c2943e84c325cc9278a308453008c0168cbc815b00740568d7083eb05f42088459184611746418a888297467c17b406f80de216c6fe406fa266052c7048cc5048204e4861814b1c1233140378e6903ea098472783f31cde172c6c1844d074e21241208e3302720b341b682a1212a00443dc8e110f8620fc11485b10b6a231400588b51cc108a60a58e09198a01bc73481f504c2393c1f98e6f0b96360c22683a7109209047198139059a0db41509095002217643dc8e111086) (ReplayFast.packedGroup 6 0xb9c172859723ba393a2cbc18b032219a465341078112477417382df020e34d412a868107c2022400382cd05ca0a841918d250b2e52ec0178bc52d6a178c0c5883f03f634c43958731103a2ef4a8384f32b6d041e1f082550112001c15081070d02172439b85e3226647741ef8c9a8c971344a1788051a71178e01784ac820f001c12a810101120b9c15085e326e20f846a285cb0c96062c0ca8d6d0cd234042f3913d107e210c852910526f6041a335d1d1240e0d846aa843313ed19a601a97be8c9735142e583e102020a8490645e7887e357a2f1cca9032247746a285cb099f11347d043df804e06448ff4107820e355212ac089000e0b7c16682e70542192c12a8d0523ba0db4683913311d9095604482cd04aa0f843b183df07e20fd41f58f7d115a3dda1efc2cd04aa02241f0876307be3dec7c583e7115a3e0a1efc3f31ef5095604491dd04aa001c010864b059a0b9c1b6808905be3d9489988df0322368a12ac007059a0b9c1b6864b0bb20b7c150832307be09542f188ad099d178e5e98bd5004217241d4883f10960e847b3804921f60f049858ee70c9a16cc2f395c3095a1b8c398872d23e622ac279840284ab001c16682e706da008432585c9075220fc1ef8843220a211445e884b05421cdc25685b304aa4c2c2f191331b49178e226870084ab0a8400382cd05ce0db432587370d4e1b8c01085c90752211445e85d9115a17cc12a43df859a0b9c1b680070042192c2e483a9108a22f42ec82a107be22b42f985e30e6e1a9c37182558c22199c12a8c0a8bc70f7c45682cd000e0b7c267c15b1edd0f7e003815b07bd130e19989e687bf160c16682e706da001c010864b05420c8c26183df0e6e064435386c7099e0b348998da6899f1cdc256867d0b920ea442288bd04aa19ac33488ab22662d621efc4c30b060b34173836d000e008432585c90752211445e883f10960b7c150832317a63d9c02483df1eda5744a0d84cf0e621cb445585e31ed611941e143df859a0b9c1b680070042192c2e483a910921f0c1d0808905be0a8489983df1b423dc47b59605230e3da479284d18a464f5a261c4cb000e008432582cd05ce0db416f82a1064613447b782cd05ce0db4003864b0b920a8490680fd00420ea442487d721da0b7c3868f6d12e613142618513291e2afa268c5c9075221243eb90ed0e6e1a9c25686c709a216d444088d72c6a3bd2325c2cd05ce0db4044800705be0b9415083231ee634345f68bef004223fc7cc83b3115a1c347bf96191f0a173c1d48049107e212442587d70e5e0f142659095002600d46d5864b27c23e4c34687571f3a072c39c844b13411a3634884c50d1a2afa397c5b30bce178cae184ad0f0a1cbc45548ff800e0b340ad8d0c91db1cdc64a95fd0cd9237e39b85c91b465a4c3a988051e4e32347bc403d807a022485344b5955a00648794075899612d2021cbb903f62074a5c816f177a0404017815b11da0d2c46f804300ea1e92476d1e910611fb60b792f70fda4f14476868500860782443cd3108a234a2415d395297120163108073230a49b439e46d7867e01e4ba4425584aa465a04ac7370d021a9446691050b5901763e1800d00ba0252325cf73032236aa124c24905421cd48ff89951b46341c03387be87bf064c0ca82491b76370c6e093811b41022604485d90be60f7c19c861487bf1764898808907fa116c22f82df05ce22b4325880524720f842f985d9000e0b3413d821d1882003c415818b168a1b5c20883de9057165c0ad8f3d1b7e3f9ca0190008c9702241fe82e7100a0b7c45685d9000e0b34150833304f644c422d8c4107fa09ec8b9860d07c2109c3258887032228146f3464b84fa109c32591bb079220aa325c64b225509260138248910f0db408096cd2056056c6a24805811217cc2ec83390c211ca68288f4b1f16413cb4e8ff6811317648988088895325046df41459a5e35a439b8d668113467c2ec82df059a022457f8339028a0f84b2293790c2a24bcad8879f08be116c2ae8b2d11fe1ca2124c021005e326a0a2c93d09520b9c16682df0bb22bfc19c827d04260c8c4c295b108be116c2ae8405028a24dc54d8a93246e221c402806304910516279827d04260c8c283833304f607ec4f5953d12b625744a98931028a24824c2c18b08be116c28c92390c0615d436b8512927b2bfc497928b12e524be25482e505ce0b3416f85d901122bfc19c85192472180c289845f08b61b5c5a485748daf105c36b85c489530b9416f800701122bfc19c827d0646100c1998b491a6e45cc4978985132626442548ba8925f09f45708a3b16f614fc497893d0d924fd4bd34b7b9a5e06446514b79a0521cdc8154aff8672176430885f108b608740088aff04f20834778839d205a04c25a4c20903852bfe1ce827f165a4b2481648df9692237ca894a0582b632a24b5cd3502b6400a4abc5c90b9e3faa4a0cde70e6e379247fc5b106c1022647f808908b523fe0f685d911fe17042e196f308f2195c58286110e1a100a47fc5d903da5da422d96f30c4e176422f8529292240b44db85bf0c2a2d44199827b0f42398c415d22710551cce6e381911fc91c0639b85c923ad19b646285b52b0904a60c8802702021a0419f8caf0251192e8788845117a21243e187d7107e2074017863f1b524db4795463f8b9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10c02e85c90e6e574a083d133020d025639b85c90d020cfc311828711961a8437186110bc228da030c05d0086095415080950c460a1c03040958542001c12a804d00ba1724021873702b61a0401e81290bc602541f081530e1a5e920a9d133153904a609482a1000e0954021805d009a056c8998153020f17240838dca82a744cc021805d04aa022416f82cd115a172415080951bae4a84bb741298542001c12a804300ba17248998d9d020f1cdc1ef40e18876201204ec4d509690186459965080bb001c02182e7013a44cc6f58061009a09544569039009201747aa93d11dd9017604e82e7011201841d988ad207240bc0038043226637ac0c8804d0042095408082df059a3234823901900e65bec02e90571e422154a09409d807a0274026808905ce44cc55b8c5c813b02248ee827d00c213cc021804d04aa022400382df059a0b9c17282130bb21c3430891ef0c2e17c41f0913316a2562455b849325c60e741cd8279013a39840fb81911b3e57cc6e88dd91d8a203436b406181120b9c03080e123ba40aa070c00702b60132057c191279d0186003804d05ce01840ad905e80c30134173806107e60fc48284061809a001c0ad82e7000e095402185cb02020a8490681912266379a021c2df05ce010c803803d1fda172c0268089000e0b3403091331b8611348b588490f8625ac4568ff11ffa461cb028f3f191a3fd2030c2e705be010c01e8fed009a2b241f988ad2005010e16f803d00c23fbc03082a105be001c12a804d01c200f44ab810700860ee40578fe480c30a8416f800704aa0134070803d12ae041c0218061115a056c7f3406185be0a84003808904aa0134070803d12ae041c0218fe1025201840108101059a32340248f3b0d0a1eec9e78fe482530a8416f800704aa0134070803d12ae041c02180610042040483a8fe300e6017443193b902523f842318fe4825300f416f82a1000e095402680e112ae041c0218fe302020184010907500e6017443193b90d0218843fb864d11a6306c1dc88ad1fce1a9497d9219270a1cb43728543008e17b2030c2df01c200f40468ea3007a0a8416f80070112095402680e112ae041c021868100420404166806102b63f9c35288cb11a21f044568fe11fca01248c387a51e7601cc6468fe280c3001c16f803d12ae0a8412a806111964bec4358089009a0384083804302b63f9c0a9872d0e621cac0c98fe9031a063c0c588ad1fc23f9437180e70252502c49941299fce306460d857b0b1e141c2538ab108ce1194ad6406185be00f415080070112095402680e112ae041c021815b1fce01843868ab880c3001c12a881d177a1b2416f803d054201340708957020e010c0ad8fe70e5a1cc460c8c1b0d020c8c45688fd11563f8430e81e880871a040108101089a23c44628fa1107e2114398881d117a2ef4a5c92fb00c2307c021406180c2593c3428b06820f00f4070804d04aa001c16f82a1011a3fac46d8feb185230ac4ab8681004204047518ffb21e23e841f8883f02ae054cae184ad103a1e143f694b881c30b7c07091331b81038607082df183e013412a8089000e0a840ad8ff7076622b47f28fef0085038616f8c1f009a095404480070542056c094810707660382094d1331b7d041e1f880438d0200842568bc52b861cc43968043107d03868998dba815f013404482df07c20fd43b18fe7115a3f82026c00704aa040404482df059a0b9c1508323020e1d8c057804d1a6a2cac59489571a4a04a4125806d193203843348d29031610cc7d0406d805e1a04080844d118a23c47d087310e5a20fc42281fb031a207445e8bbd29724bec09f92570d9220c4419882f10520784457830500da187411641298112041c3b182df009a349405782e71a6a001c01782a104aa1a04b5a895716522cac080832319ee188c09490f11f4220fc422884303f6429440e87f9117a44145de94b90d4a4bec09f8347068a1cc4124819f0d0a443ca5280c50c8653a2124c6cb0fce1f8c41488a90bca0c12094c0af05be013404481070ec63eba026c0af0112041c3b1800704aa0b9c02682491a8a179c17382df000e022412a8107015e013412482a10ec6351408082cd0252172c7d0412984920a840c88ca90316340419f81010ec604a46a280350cd509263b182a10d021cdc124969d133a234442390f1087e33ea124d69d19f101360578089020e1d8c003825502020b7c16682e705ca0a8402687570252172439b84cf17c644cc6a081cb0491133e0c58669194904a66a28d6d28ba172c848404d815e02240838763000e095408082e7054201346a285cb226632a40c884ce809b02bc12a82a10d02172439b804d11961a92026c0af0112041c3b18255000e0a8440e887529720cf4026812919364f043258d3c82531cdc340899d118a2334882939d193a4f5c268851b08da3282057c089020e1d8c12a800705be0b9c6b78d331a8602bc67f859717c620f439c87d10fa635ac40e8875108a52e4878833d009a50bc9eb84d10a3611b46b140af85ce35bc0038089020e1d8c6a185cf04aa0b7c69982a1067e04a4a5c8ca71046207401a87d5119620f497d818b0dc6207c6a98081281602ba083c2550112001c16f82e707c2041c6b78d330d1a33fc19f94b91046211c5e291dd1a851a3616f81071a660f840448007059a) (ReplayFast.packedGroup 6 0x1c1431983fd2a5a19a42b7874d08a21d043a3964128f219ac174950f12e609f4ba58e5a8cd31c14a96866905c6575c335c6750c9919a638291d90c9a0ba4a878ee08c9b575c325c7932e5918ce38285d72a5a5574b2286150c2e19542f8879327e61dd43a18ae11dc1187638286168bf351fc2fc806f05620db22fcc2b32d6117b60b783488bcf049c05745e58bca11042268f188bcb366c21f8d968b2f07b49b594690b865da22c4d27123b211cc9f7959e8aa33adc289454f8f261c6c596454383465ca40d78b9489c3484402544dfa6f24e22268c2dd212d133e2a881ff24b6454c5d644b5aaae2d02256c2bf00dd11be4f08d61124d11a6100925282631c2409844679d6a561a06ed35501ba2dca1f4c54f04fa2a021efc10f059e2d8c1ef870b07d20d0475489b70b1a119c184948887d30f7c13683e888cf1c2c16789b70b1a1c74167810f16c64d1c2c6912913110f7e167810f16c60e6c233839d07bd119e184822b0eaa480c13581050cee2a2a232c67512e90fa61678f9f066e0e6c5778a572e1609fa1efd083268e19d455f43cfac821d0c4dd43b38d5a1ad42e24391831604cc1c8869d0d7601ba1c8c12714b10dde22493e686ab5adc8bf430188de116a17cc2c7089a1cdc3364253867e0aac2e6873b0c460ddc41a8837214a1ffc1298003042d0bd6155911485cf2e4481f843120a509ce17c800705e904a69648c411f35039632b92c90d5502be1398e350bae02bca1582731c6a02bc71d82e71c7203942eb812908020ff465a8e3f1c6e118c9ea830108ae39042c883552cce303c8f7435580c6252a180c2731c6a0b9c0728e3b1c8638e42168cb527aa0ff471b84630252018c49f42e784e638d405782e58bae4182144c45316990396072971e815f35dc65a8e3b01ca37ccb8f82431c4619041398e35015e38dc1fe96a50ece0b342fc8d4b0e1a13848a540af81ce03946f98e430512090c711971f243e00a41398e350bae02bc70682e5180e38e2172c5f505ca478a057c04901ce390c22380e51be60a241218e23243e0a84b8f80290c4646d48d980af067a098c9a98e1485cb17d413488bf269e3884183872117ea2c9c8a242899c8603946f9802904e638d42eb85cd0ff6200440e87c11c76111c07380e9230e162471c8e0d2e3e0b942fa826923c622fc9a7867905fa0c1c19e82891c290396072827384e632d216fc5cb07d109ce17382df1be6390c2e583011aee11348b588490f8609cc71d430185be44cc6f942df842604a41808e3f07e60d541c8827f07360e74b8f85f500a209c48a282df250a1a3c150965487230c044b24355860238fc1f98213004a390c2e586670cea19dc71d8965087e462c4219105221e38341a0971e8603084c0128e430b96137c71d83f12316210c88283010cce19d433b82432e3e388c1a0910f1c190d069e98269002a38841e743019c8638ec1f88025231620fc85283011c82084c0948e4304865c7c13f8e2304c609a438683bd1c1a2a2c1ff94a511aa4b246bb8eb91c710c067218e3b07e200948c58843220a137c10985cb0252090cb8f827f1c4617d413491451c1a01bc39a85b685cf0fc471d42e58486388a16fc21317ea4a12166c5d70be60ff430941299c8604a42138e3b088e10fc6bb93291c6904a671d8129196a0f841668df305be38d411f8e0104fa17d41218e23158e4514bb342df859a5c7c09484011c7e0ff413e85fb0bea4c8c3f795f8859b04a465a83e11c86467c71a85cb22d621243e191331aee09ce8c38e0d2df60b7c7004129825209f42eb96d1233e5c7a094ce431c6a172c1398cb522d621243e1827d059a35dc5a891871c1a04a4700823f1be60b7e12080211c450b3665a827d226637cc11f8e012da217541218e2324962b1c5fa427384e638d2141ca0921a6246a139c3f1196909967c0827e84ab09a41aa83970732320c5c442498cae216ca3c41e1872a36f20cfc0290b9a1d4a0abc03b0066117a0a9cf0512e504a62fa82692e8a083413f4107800e0862082c273079d038630e8264818711446fe40afa1960a0c63f409589aa258a049d597279102262fa8e7a80c347c432c86d92e9901769759024809b001c10f4043a85a11d201ec0692c75008609c800785ce0b7c0038089009a010c02e80210322056c01e83b3226612a201ec0430042025403082e5226625f2010c09500c2001c0268021007a4034456815b2051008604491dd22660134024809500c2001c01082550202022416f82cd1b9e02bc3d287bb2042039c04940af9b9e521c0398c8d202d017604491dd012a018402e8043000e013401082550202022416f82cd05ca0a84899897d1b9e02bc64696fb202e3c2c0398047270902be7a2833f10550256150800704aa0134010804300ba01a42e7912c80c3176412a805d0d02010c00382a10b921cdc03086670252232c4688847007a02542f190f107c218cc082409584aa010c003805d0252232c40e94b906822ef41c888cd220a23443e0884b054217640308667012a01342e487370042040404482df059a054c08388ad0e1a185c30891ef07c21784899819f015e371c78790091e1203841e1830102ae030c23440af83a202bc6468dc4833f36740578f40820f0a84003825500860174026815b020d054e09488cb04aa017403085c90d02190a094c2a104aa)) (q (ReplayFast.packedGroup 6 0x77e6388c37001a0f845b2857d024731645d2843b0245074e5968614824716149dc90a91166218c3e1876903a6077c3af85cd190a49d4889405f85da087a006c2ef16ca027461b800109720034636819300be30fc59d815b080231a202fc09d0bb616142c085830afe017c1d68123134a26d44d984112e0a2a22091c5850b06268c3e289a880bf16142c0857f13162644a39898e801b00040138585097e109c2288c5918e201cc58d88630f86200c268857d174a2cec90f933f21ca048c02f800c89a316142bf84d1159e114404e85db14fe0f242398b570d1251d2268c5810b0615745b387c515d112fe26880008973000425c84bf09a34cc42688c68897f02742ed85850b02160c2bf881508a215942b583ad15b62c0c5ec954d097e49fa25cc4b9070a072a25cc18b013a20cc63484d518da12e42008c3e8973027459d84270972222c42580c318961c0c3b344d5813a4cc440a84510aca15bc1fd90d90ad616142c085830afe2b6c5ab8b0289a3056c59d42ef96ca0274177843d986e0ff4aae42ef989630dc04e921b084e00ec2c08b3b01862144427884d1122217458d8c7118b21144636844f183e0bbc25c818b087a134463393a117c112e62c0857f0aad113e2c0857f032e1cec2ac444b8d06042425c440790ba101a1e3c4d70e8e567a061c5850b06595a04ec09d186e0f1c0618c2716c902761e38c7518e217240618b650b02112c5d2803109aa319c04e83ab107e42a42f28c5908aa20aa04ec4d518ce10cc62c8523268a170c8ed800111462004423809d089e10cc62c93450b86109c9bf409d88663164213852322ba572c04e8c6929462cea26ac0310b022eec6628de300020acc1628be1224e307a227c18b037a07040008c1f0e6e2f8c5f086950236334ca468c55157610cc62c444b818644cc5b243c798ea31c40618b6518da0f1c61b8449182a22444228be5087344cc5d243c781862d946368c7118ea175c01b83b720c2109c5ce8c58818731d463880c318da1cd42258c37087200041e38ba50bbe48842c2858122ea307c3ab819715aa2be40fa89b088730f1c5d28735089630dc5ee843918b21cd4227857f20de224445b93771796022c317889311a2064c01385c911f647fc2da8be1230a4f8c60f43c7900a319c41188951122224c40188b711a2487cb4c93770dca0a8460f8bcb17d22f82061cc7518e22014633850518d21bac5d280c3186e11341e3800102221f4c62c8c55155a2f8426a82b31896203492547d38b9210d2061c80518ce030c4148c588dd731d4638850518d21bac1e39757186d0f1e4028c670a0a31a42e4808d0b02160c2bf83a1089a43c43f7883f108a148c62a884b103a22f45748b6715e62f8426a87c5056a2ef497d8c4b078e2a4a375cc7518e22014633850518d217242c2800102220bac60f8737213a31640618c55155a30dc5f084d5089a0abc47785b1179514162e4882f186e00ac22683ab108a220c375850517491bae4178c370056172422683ab1092200c04687ed18b22014633921f05661f4a282c5830afe20c428286eb1802428c419cb3b02b60002418c3f3167520be4028c670b0a160c2bf80c318b24ee442f888310522e942be83e10a0a1bac0268c0085d7044417548298b0a4ee443188030f8610ec4028c670052228c90f933f10520002402c805186e20bc62c883118da2eec43f880308a247745d288a3243e5a6400082a1242e307a418c44f188d20be2c293b914f6217a402c02b100920ae2918ab2878f1d7c1e394fc90530a840c5843c900b11345b843c78b0a160c1e3443980e616142c0843919162012411c44f182920361f38b3a8fdb1fb45b248058b0215fc21c94428ff321140c98c248fdf2d9462c87ed986e173c21a444b8b0215fc9ba844b111d10d621a8b1b10b24fa23f3cb6518da112c61b47d398aa2f823e8c73116751eee2e8887c8ec700ac3a9c5cb27691cc62c2858300920f9c1e045e58866101a18ec777114a0c7228bd64526f24e242ea92932b1a4fca243c497291507262f28a1681130c8c4b287310112081c13e8279117e3bc4ac48b51039204e4ae4832d0a2e10042434517840e0224ac48279064625943988b510392597c37c879d01f6032c13e8ef1117e145c05b85bf2cc5145e191813919e257cc28b977a83930e140e48b488e630224103827d064609e44b280fb1de256245a880cb255e59a418f933d15161dc4b3194cf0842375c19745179b16090ca174089840e0c8c07b80a5013e2594044873121124bbc92292b722fa59a43b8801b0b4e016c1ff85168e631cc419196c514f11cc60448323014a02a413e9095070a54e4678832d0e5f534c4ef472d8646597c1cc91c88113027c05280a901ee081c04494dd036a422413c949c81130c8c4b2809f014a02a407b820704fa42542fa963d02f64bb404482fb0e4317543818610811309f419189872d8a09e43b88abf2f2602221e7c9bb0e920f3a372c73527c919366908d19088e325a217c64d0d75102e039842f08151b660bd837d038d1b5e39f89ac8d9706fc8cc46c78ada1aea35ad3ef15811aae0328201113a227c3ee87cb02d2076c23446a587fe1004072804a8d231d94b1a468da12a0bea336c2072e5252f41399725003519ae3c392dc8cd309e44e2452d8da6198c87f83c90eb2052429681dc8c67) (q (ReplayFast.packedGroup 6 0x8241cc85fd0225051e15c85f905420d34a33807f2d7a170c21e829d27625e4c009814721ba5aea3a9c13300dd127624e9518860b0894471876506091d262f996968aef00ac01280311925121624284ad1f99121666694951955002e242800a87d70fac1f885768e630ffc6a846fda0a61cdc82a4695864619dc8e486948dd7175c02546c98a26259234ac6952cbd1aa64b2840100951a5633b86750c02183c60b86072c5a0c8c13d85a30d065554bcd4687a5ca15ac99846838cea305c33b8b9327761192325c5a70a21183e33a8777284917f60d580a5013e38422f2c3c901b6198c75b45db8f26450a1ddc141040201941dd45af86621b249ae813f044a53b2244c86716d50eee24483ba87b31cd4b4d4353a1720f6404591c723860d4c60145abac4209fa25bc2c50ba219fc584851d1196234c43a88031b0612da2d2c1af1769168e11a8a612dc9162e1998ebe8b0b47c4ba343db8cae0f6a2c1c7750e3e567a2c0c7ff0b6a1ec22bfc0232b7d156628d846c87d7408c80783eb1a8914c66af87351ab9129625294c716ee308c26b8530895b0af4256455785ce5c62246ca5f0919141675293e71f6d13be32586ba89ab003c2eb860e86c71c741bf836304da1dd2268c6af0d5246fca2c4155894608143c680630a020cc4a45896724e61dac0ed81d502a912fe3c883932e7a47e225eced3043e408a25cd10715850b5e34582d7252612e4382896489731a2c16b94aa89671a2c16b86bc89632a3411b444f8e0647ba225ced11fa2090c6ae443d84d60962218c5d5086110ee2798f0c88730c4c2fe8239086b005c5b444318726526ca9c440fa4ca0e7a204c0f71169101e136956287271c14a9c400180020e4a1f6c00111550116000804480db000403643e780022fca1f2c00111910f1e00090aa8783000449d43bf80021fca1d7c7490e861dd217ad0e12ec10bc638e944685070a0c504849f094228f2177c71d2a750bb639f823883bf543cbc5875a81fb06ec92840c39fba3a941598f5e813b15b428c400d9506125455a400b9d1609f4a2b40099eea2fd2002c5d5167a1712000c00118d200141ff8b4b0139000659d815b00020024002843d013900160028c4a801313cc002800d013a002434480010066474c00580c303be2d1c07e84e3183a06ec9c741df801a027434491d3022200cc00d935501864e449c785a50a861dc437940fd801a027434491d3006600142c2808100fe5ae45a384e327222f6c6298bc9189210c447340c384164e3a005c57f145500260008b3b07e6002496c883f10ea42a404e85d502be003401980050b0a16042c18c671896300425984b1089617cc174800b01fa16d433c8be10b16449420785c5280a58bc62c400988720032002cc7105da030c0048005013a30dc6348c671676172c0ef86890e623164425883f22d652842248001275231b2176c0c30012203461d83ed165d077e2c285830b9610cc2f2840921520f0441f94f6818702742ea8b3b0186077c04e800518ce002461b83b9001a16042bf802507ce1cc4425883f0e064ccc63885cb1d8a0e9c62c8449010231b43a087470a462d3c55187b9083d030e0048c37167600941f38731109620fc06141df87c202740028c670d12002461b800d16760094398870310964ccc41f80c318e2172c76283a718b211240408c6d0a460f1c9ac40c3884e0e9c2e58c708013002404e85db28560032004c3e1001a00dc04e85db1676030c84c9061109e31c4213840718b100160028c37001221e442e809d001a4cec63685db0b0a418463893ed18b100262c08583191e112c25980fd001a02740008033026a0b745f040058b0a16042c181df07ca0bb425984b1000a0022176c5850b0621dc42687a9108a0efc1e085ab2899077e0ef883f10961f420efc09d0b02160c0ef8c8f089612cc25880050b5e19e41d483e718d22c5c59082dd2955077e43b87a90fa1002600485af22360f02091c4d70ee904565d38a14801b2d9404e81150002077c63882ed05e200345f0907f0d160b6416e86d502461bf44a282ee801b0bc45b28c71022a000404e800d231a048a006cc71013a045400081df001a2d949d58c670896213442288f085e3003463885cb03be04540008b65005602743a98c09107e316443a82f117c2112c1d742f196ca003463885cb18123164176809d022a00040ef907f0d161b5437e894505ba0bbe37e939f0d0e2cb494642ed813a045400082ed17c21a2c16e929285db2d9463881df013a0454000800d0b96161417680fd0212319c3448be718b2302484e81230e560bc2176cb6518e2077c04e8115000231e460f800d089a172c1768ba505ea3d8c3fd812310ea0bbc1d7d3ab18cd0bbe2c085832cb50bb604e8115231a00020efcc71001a0e8463687e7022a00045b2809d0b0215fc47888451122155c227818b0b46307a08acb65001a00ac2c0857f18e2113408a8c6d0ff24e4a08ac09d0baa077c6338b65001a31c422685cb0d1216142c0843518b22f9c9ac8523022a12f4559841328ea2ebc2e295cf0be613ba0efcb65001a323c426884511e231c2006c09d186e176c00683e116ca077c1d7809d2aba109c228800118da31c40c982ef0c2e199c17642ef813a1c0c3828c6902ba3002176c5810afe155c04e85db1116224443a88b7191e16b4633872b2665) (ReplayFast.packedGroup 6 0xb7616e80af005a0a842fa85d50d16171430d8d330c96199c6958fd5084e111c21f8c99264e3492325c72102ba34ba2eec21319ce3bbc6884555812225ca23fc13329ea01e2237d527026601e218bc3230a6a547a15dc47f26be351a113ca6514d240c453589270f1e13dc494413b8bae1552085c0552fca042c3208964821717d43dc80550c8207c40f2846f0bb2484484a9133233e47bc74a814f062e48fc00880fb0e060aec96482710e121904085813b03e207942fa8b6b0bba266438f9065205a15c44a1822688df17d43dc810b02760154320846f0e06192c96482710472509418882f713be2754351890b2dfe56249958d911b6a274a351c063091e3462325c055247d11be2fa8055046e17d43dc810b0276015432082392f9a0c4417b92c904f211ba085c13b00aa19042fa823905fa053c188931712ca4874325810b23de2afc30b85c723a60f843e691cb26f9042e02a923f04e217d411c814f062e19044b287d3243a4c5c32591710e121b8c3dc831105fa098c9e9810b0276079496487bd0f8a1a8c3e891d28f7b00cc8e5801b1f82169c04084590f7a250c719954a8f7b53fc857464b80aa48fc13885f50472053c18b864112ca1f4c90e87b9262e0c4417e826327a604ec0f881e50cee45c43f086e30c0e18342ee86a32396192a351d1710f8a57fc35187bc8fc3144ca0a85150b4e0f848e587cd8f8a1f323e9c5f50baa1c0c28991ef0f3e25548a78fc88d4753647e18db12ab6460c7978f230d463cd23e8c5f500aa08e41888317029e0bf491f8271027619040f881e50b7a2afc0f7870907c217743e6d5ff0f791f162bb93ad1d311ef63de8e991d423a248f383a68f7b085c92587fb1eb25b6c7d947b987fe53ba217cee3199904ee2fa805504720c4491f82a10c8209c40d8813b027217e20d8c5f514ee10ba09dc055247e09ec3de8055247e0a840f882230f72018c09d41a5834a06c40fb47bd85424d5491f82630cd2245a09dc2630cd204cc12388090fc21f3448b811f02c2059c10081db0276050427980f3253e128424784a3292e2b3c54a962115d51ee61509355247e098c33485f5044604cc08f8959065a0804031805104e2091c40487e10f9a05840b381db0276050427980f3253e2bb4a4b8afb29d6050c24f9629152d1ec6150833a8f5300c46bf402f805e00b4a6b43eb87d640d2309c6130ed74674596476996d6074a2c1c7090df2160a3afd2d728790d463ba835116a90026150800905711c8e7fd8f8f1e9e397c82b881f207d17ae7fc904b1d9e415433f85ea8de70b0c162806e8bd723e446988032312228c660453b805a0b0c9b44535857e4d92262d6c1145511de37985eb2c2610042eb90ef08ee4c9c05480a1084e418413e83fd07c200dc899967301f203dc7c382fb04e65a2456397250cd22a2c55f853b04c650c426291bb0a6a152c81b46f3ac26100419c89648bd7584c20085d721de17aca3586f28bd7175c99390610bd6584c20083fd006e4acc391957700fe4e5c274942311ea09ca391c0a30e4633242e192cb2b46476c13946f38bd6175c99396892c2610044b2833923761b66518891700c60512317d05b20ba17247a945358a6a14dcb8185f5213d14ee39186f30df62a2a29ac53b0a6a2dfc8f282728bd7584c2008f8689eb197ca3c8610851300dc14444cb9ff61cd47fc444f86ce57b220dc6b3219e2392205cb0508e50f8e9599646878b0f1411e8e8f1d763b4c8d38df6878b3bac7848e03234e3c6a1d4cd7d1c92113472f4137826e443a07fd10f2206529203cce2b00f2389407f8d75063356544b240ff99660c646f880ff1c5201e4712896508020ea47058c4104d21b621d4ce31063237c42e6844700f238942eb91870f8608fc45d8dff221e199cb68431980f2467c71240ff9c6201e471280ff233e37c207fc44701ce007c03c8e250b9a36dc872866708c60b3471340799c6210fc65983f10b9645ac42487c3107e212c03c8667074203fc6f89095226617644b2800f002235d43a491871c4e382c20593d302522fdc7148dff2ef243ec6e6902d0996509428940ff99660e8407f8e232d7e08fc0378dff0baa113c4b240799c6201e470583191aea44cc6f8803119661ef430d823f217e37fa03cc3c51be200c41d08e31087e188c89f89cf075201e21e2c319226635d218cccb307e20c6470591a31c610c6665980e707e211041d083191be208fca5480ff1bfe212471185f50f863d8cb5f8c851c2601bc8ad8e28863332cc07383f108820e842ec96fb12ca086c84a8dff0096003c00880470e923d7471381290bd621bc714862f23864f0c90181870e4e2dac20d806f0b9e1324b1c883f0b1e212c1bd83c50b620c6426584f517ae083457243a987c20f8c1f78e27169638b207fc7690ed6382c3af82131c4a009471883a91092200c9d780ff00f11dae12a86d88ed338941f88e2a8ebf3894012875f0cce012c33b86751c6217d4715800507e210fc30d89ce8ebf17544b2870323de1b6611f8dfe8753172c1d4414784121b6207fc43f1c5501e60378df11c4a00c42fc828117ca212442187c3220a2b0c39a8e2f01fe35d40a380791c51051e22a8a1080f301bc6f88e25028e382c31180310bf20ae41508079261a2f94333883f10864294882974904a22b0c19e82630e561cd413f838d1c5e)))) (q (q (ReplayFast.packedGroup 6 0x94e0588033286e052495881bb037a068c12982e902560aec1d894b70a6e14e404091c30eee1de42a1892b09b2543449a8728876302c430b8253057606bc0d1833305d202c4019943702924ac40dd81bd09b203f42a18b9500f6028c040807f0aca1d7445642bb85d2052404f812f0a861362129c1af00662dcc15d80f702924ac419d843b037606bc0198b7322665b0c0589437037a068c129927110be3efa15dc33b035e068c0198b732d8650dc0de92b91f7e09bc95742538d763cc45c1904d0286036c94e862e8163052401980b123c20ba407e80b104fa44cc019943702924ac40dd81bd034606bc0c5827b2c5a4a7406e84d90a860f240408b4709c63b5445b40dd95c231bc6b38cdb1aca342c67e82531a5d02c6058803305764d54b61827d02924ac40dd80dd0c1a5ef438286fb10ca21bc40686d881bb06bc0dd8033286e0aec5b98135064244cc0a492b123761e84b968f3109a502c60d7803305765b0c13e81bd01622dcc9aa827d076209ec06e876717e10ec63069304857700cca1b814905d21d6495881a3035e0aec8dd860d076208cc72a42bb81fa0a8413e92b1037606f42528543010201fc15d894d1859129613e961509491d66174827d02924ac40dd80a30a8658b48dd961501fa129625284d988ee100a252ca0d18de05120a4c70d029206f49be43658e1a14620a4c1bb00660d94845808109ba12943ac81bd09b23b54051884d029250cc174943700fe22a407e827b115b250c45a44a5806606f40dd8365109a50dc845807f09b2020476a80a3029250cc17481f1115203f413f8a750a7a22d21b2c8a900660d9498084a52c5a1462252c1a321ba06bc0fb803306ca044406981bd04fe0e7430186750c1212921b2c03303464374a1b81af03ee22a40dd81bd115a13c43bb927106ca14e421e88af05d204aca1688b7ae9622d62628f4c915f22b493584f0915b22a4455c70d07fe1462454c1bd25c9229600c9208886f10dcb2948a18e6e0de244dcb1d14ad22564a68ed4911f0abc477488b846634da43cc5d90042467c43046878156034a2c3c7910b0d09d6b6c827489f3115c99543638f2e0d8a1ddc4f90775105632b841488731a1c8b941058ee210e2041c083020910a62e6910e85cf10a4173430d83d60c32292c76f0a4921de0f58878909b079443b4825928a20921e5c5b9079520ce008883287070e0c426443d810610f2398c5f30e6115fe018857e8fdb00844b245a58bb247ba190c27d0fd9055e174813327321c1c1ca856d0a2649ac52184310676053c190879722864be496b8b5b00a216949ab95ab24fa09ec99b93552d860e6c8dc815707f64a6c21288f318191a4e966817b0d260d82441c5c112d915965548b7283eb15940fa488191ba246243fc00f172d14963bc852490fb17549f9487982f241f243bc1f1114121be1f0956890d7109ca8843cb8b820f2a434c2a12335218e538941490bf09bc13f4313980a0c4c1a842a985520b046f742a780de0db415385f890bb5f0c139485b9a96012a42cc55512390756136825f0e321dd20b2c89d11361f743f2816503aa066a42ac0692c9121460ae8cce909f1e5ca2f8f8101650e061c0884dae5610c495f413b8276572241ec1cb150d20d603f95768f3f175c354879f0cea1da2419c01900fe2392418c5d10b9a415a335c6350cd520be16082bf1bf520ae5e6845a8d5f18a431689b68b0f1abc2c348298c065d0a411ce6520ba3b5ca7c9026903f19d400245358a6a257a40ac815006200a46e348159f6a3aea29cd49916fe14e200fc577275a334400f8d88862f196432a86572ebe55ea061c317018520365708b1f0a89110e221916090130b0c1588d1105ae340a402c43f1a3106c60258d1304fa199c6908d19087e201467a862303624c6c64b41b19a4209f4689804b1a32201467a843f0cea199c3599133199a00c489f82a10362418c2424805919e42b49e98d171a2a4e9cb028c968ff3115c3f9d3a7261d1fbe2ec947a896b12d426347ed8cb2195ca9a47e78e064e223f0c51b26851b363d0827b297e55ba27fc4ff093e1aac36647d384fa28b23a9d5270ea500fe055803e8fa30a0cb1081428f9b082c2b581c6825f39a404b41138226033c52b409784fa185c5b780d104f20e54106827d066e0ce472c8c77012e07bc3828e44812f270472c8b6f01a209e419b87cd0672025c106827d0f0621a40978a43092228d4ae647cda4fa57bc23c435f8eaa0d7c921469788e6010c08786968d170ae417d892288eb2b6423a86890d16551a3e2c41315b11ef6130862e8f731c3409d46bf8e06100499786db2dea1af6a968518895f17cc3dc43d9801e005cab38bfa854b509454541b1854206c20aec21319ce090c1ec84af0d7a0a940ae8d048d7b34cc35e8d25275e200442380310bea1c846978fa71a5512be121821319ce0f6469a82bf095d1af63338d251a5610fc01882132e4644fc7f790ad19ed1a8e018966c895f34cc69284af1a550f661ec83230c974cc44b243d987b217d4191864b0db62592325c3230a4d0f6669a82bf07b2326423b845308ae5a246958d2927aa34cc698873514c6118c69383fd0bfd0f6669985d1243e1ffc3fe88bd220a0f6469884511a520f5469542dd839632944b9415d8baa1a2c16e81b10d7e1af48b283930e06437c697815d015d) (ReplayFast.packedGroup 6 0x1f2c94481db00c6058a000c0651456245c0cc879d145a1e3c25180011302018c19684ff131a142c08b89c50a5a5a144d14117817e192425180630f9d000613f83250002245c51684a30f1e1b4c0cc813300ca018c1a98323066e549c057927313ae0dac4fc81df0e3a0d8c08b86f70b0d0d4e48b819902660004192952700c628b43c780790b360cb41938a53149a5894268978a864b00040cc81330577275c1b88a308003245c51684a30f1e01940cc884d06d200041bf897304c2549c8c791f5113e075c3e59288800304cc4b98369145a1b4c3ce82bb066e321c5d590f709e6142c1eb82812c3e226441689f902de17b438887610eea198c4e280bf00010aee4eb89e9024e0c944564199922e06641c782bb072628c215dca2d03320bbc032838f2c5a0d4c395976d0a7e0aec262438f80ca06641778a2d00c6128c3c7962d07120d4c1c7854d14220eec4eb95f92f0a289a1ddc4a30b56182c302968517322b321c7c063145a128c3c7879d14da0cb4aa78af10a165a1456a852d04fd0d4e03184a30f1e463c89b889d2326076c06087dd138a275c50e92d50cc65eca177c065145506665168065140658b41778d8f0f3a28ac27f83f706460c9c19683b9297e25945268bab0a2101961a9879d245e245c5168353033210ec589962d13ae280c0328afd065a359c3868d2086a7245c0cc8353071e2c4c54d438f86a625cc0fd87c72a620dec0cc8a2d0f3a27e450185a10cd50d4e4b981fb0f8e0ce40cc8a2d06a60e3c3c38ba114390e3e56a83bb15e214244b24353945a25cc3e3953106f60ce425083e103f627e41c7816f22e6142451383530282271405f83bf08d119ae50881530cd51f1e3e489710f8e435c03287c9135e260419691730e1a34623e4d5250f8f1f1c4eb45a1916a14342d047c78f8e04cc19680788f8f04cc0cc8395015e1f1c4d8920114d91f1e4eb837112e506661088a2d0ada0764a96819906460cdc5088153122e5184a9389e9093603bc09f87c8833328b448b952d1422126c2b6821103b2473c1b4837f02a625cc0fd80b3026622dc52787c70fca549c0cc89f8916f31bc28691b6916b14345a296168b37081424f859b2456484a0bbc0ab01b6198ca2790b302ee11540e3439387265e2a457c1332a5201e2456c39500f11636167858c912b37849cd8d8c81d702fc1008225027e33a40b4844101d61f7a437c7072df921963ba827b1c41217e0218132903f0c8c4b2919f0bae4874a1282fb0572217c40f885513a2242c8cc976d10a227744b7849f2cf6169a42fc323233e259490e82b905f6217c8cc8a4b06465ccca6189dc90bf175c2fa936f0471207e2eb879d2ea61c644ed926e8bcf19dc40f437186e2179a426c1fb04065b1a3c8ccd71abe0b249f586c119790bbe17780212a710bbe1c4860f109a09fc1c9879105de0bc42b691c10e2e560c52a962d066e5694516979513aa2774b42890a909b1c34a9c41cf98de073a307c60f10c90bc61c987912a720e2419b97530ada24d449c856f05e239b2295c09f014a422c295480d8a62356a3fcd1f3117e1e6414791f116691e7e5fe89e08edb5914a18475dac061db43a84753a9961d4a3acc5d5171e47ba3a7c27b117d1d168dd89b88e534e5c58896d28db3369c5f58f8e8d3f15ec54346978412051c02191c4852f0a5c5c9428d879a572a08ec28d02390efe3e583be849f42941274635888a4dac6eb4549a79215242b843218baa579ca688544852f0a5c1908a568c5f49f4072462d80864aaa2fcc62d186116862ae85a08b4f5b44ae442999f4a0a62091d737024515e62b7838925e1151638196f50e41150e0d290de8a731a041578737133914de64d953322710d561aa97688a57518c57b83c90e2a5472265cecf250a407a154c95f0a6a5392153c5f9054e0afc15444b1803200441068bfa887b28b421dca310c6a28421a9d19904221e8c1a992c8848b09ec1228249a33e012cb6a9094848b466410887a3048a15b4a5f92e50ac206b436b84390095091610887a30b4e08448cc8f8704f61e8c124824506fe1d1421d879f009510ee67784b0849346647c38249042209ec3d1843b087a0e34998804b099619d49578a510a560bdc0828b268997012c252cb7f247d10f68cc8f870422092413d87a30e4e061c5c49331009510ee2bc8249a5ca15741248211233254b421d837b1f0e11bc65c965e84931aa4108827d18de4b9402584510aba09ec3d191990ff254b42138f870cce33c42eb921d2c2219d43cf8d71001e004c9ec8a5116ee121421e85090c0232e4124838d2aea052c0fb90b72dca186c7ea8cd8887b14549bc92ef2a4229e4237443b99de26b210fc21f2dba012a1d8d199057708240be927b0086071a156c2ad1b5a1bfa129c7970e9d089e167810f16c64f720a4ceb309a504d62658ffc81631a7c1ef90668087010c38281af0066010cb168b73037603dc0a49301026a4aa48999355286e560405892b1037a089c07e81af006658b45b981bb01ee4c0409a92a903464ac40de82cd2cd65ef42eb845315c61a5c21e8895116d089e191886f13d6089c7988f37199615140a18c6317e2100a021c0b10066052495881bd035e094c088930105d20aec04f80a301022d1c4a684e30086250c26c8ae12c2a31846ac42bb8066094c98082e9016205242a184d90c2d)) (q (ReplayFast.packedGroup 6 0x47bc42185e70cce1eb20efc1d7017a100469d82431d75075e0e780c7017a0c8c381840107c244cc8c6883d0642199c33a86770096180c0028a5109de5bec30d872b05b616b445988b9214a211c0eb8fe51ef63d049898dc683af172cb3a913d1979073e06380bd1aba090c7689133231a20f4a6483210d2a25ca063d455017a1c0c2ea80c71cee088c8f7833104f62abc3288a46818f02f41918401080a031c02587030baa1c8497385f1075e1512063c7030baa17d48f782550bce19d42e186312c061ada05ec70307fe10041f08109018e023c7de8049017a3f1431081d71f4651540e741d78c423ec401285cb074e21243e181cf226646346d9807900e61cf20e7cfb1004a172c1d38843220a59d431d90af0e56199c150920a818f045c1f0815706420f3c41e91330802031c0e795e70b960a84168924b1bee3b3c75791a11d1d073e7248ebb2022407c29d8fe4822f055c20086670cea19dc30180050c364ffc11481171d7605041508fd482831c0c94d41178b96055c1f08229074e210c88286370e562942084c40107c23f4481081571cbe0e540108ed12952212440195591ff502f62008fb1004a431479983e10e0617542e5916b107e210c88280bd0e564ccc7e581091b6644cc8a686b91d3d0426342809b02123e8c2598f5a818f189c1908157079e453441e40bd8b6e3cca04ed40319e9023e4b280c7022e023c35f809c811f259406381170cee19d438180bd14a2149c04741178cea19dc08b8a5126621d347ec81b0822f09f468c870309e6175434c864b10c206c402586a524aa088c110824710161bba063c9650e062afc3f389650e064cf4190809d0baa47bc672861707c21c842f887311a2a344c9738d191a420ebc1328263109e325c16e80c705be4af468b8c8d19e9027622f811708aa027208bc459017b25941908675036219dc2b78a50813b348422c80811a26172c68f84270baa44cc6668be5108644149f3809d1a220b0c39d8a0f055601e42db861b1a0600cc67a90bf2eca41fa04ed133199a17544b287030966340c15880792ce65112027cd19192e013caae8d21265e15f403c8451199a345c40483d4809f175c68c8c97265e11446908d170b3e15f4666848507a9007e1f0804f0bea007c08b92290ca6050200fc04f0bea0f843078051003e190431e959b12c9007e027827d003e02749d397e4813b1e4c02783e123e6175c33a96450bea0274a96845f08b653cc46781cf0e9602f42ff8425002a08e42878d36817b18bc07280bd17f1073e027879307c247cc2eb875102c709ec91f862f002a40b204ec3e1013a07dc1cd821100b102769338793009e0f848f985d70cea5914b50809d0c6a284204ec62f01ca42e45fc8d4b0dbe209200fc04f0bea1cac1f0860f0ada59148f9922900a20e0c8f580fd013a06d42eb85d90b8e062c13e866707c21a5400f8c6f02c652b40e781d7092a44e20ebc1d7042e33444398cde83af20043fe87d5220a16b46868d43200a35ba0dac1a52a01058e96792c1192e57fc0cf8ccc81fb1a54085409d836a45f43ab404f84fa0f8402780fd0cea12240b181d3013a02ca0e9c39b252214620ccd1472bba542a0b1c04f07c2058a07ec67501f9058eb09804a81fb0664027816307c2074c5488d3701fa3e1ca6a40fd83a62a44025874b16464de413e827b0736075c07e81db06765e4c75f954083b70ccc42e40fd81fa5bda0ebc5f326f207b403d94b50c5a162c19d904304e5074e7c387568333013c1f081632c8a179c2f996131a6d058e0b183e10c0e30f2027c675009e058e4339424809f013c375804f12ca0f8435e83e1009e21841f0932e8283219c4a74121a65e012a027c3e1009e4cbc1f0867519aa013c09081410f260e54ab5875729aa058cb228d370be64a0c0cc84e32e6a51a496884cc8333007cabc867504fa33543c986670e560f8427681e5219a31bc5708d3f153a21ca0b1c3e115322a745084141809e4cc41f0867519aa013c04e827d07c231bc4b98f050a6e2842090c04f07c219d466a964501761e4c43e85d5000a074c2a785f30e86108c33a83e12c8a00142f985d508164b941f48121187e34da090c1571079013e33a812104fa33543c983e10bae074c38d87770ece54b4b08801316ee146431984e9153231bc0274125a23e085a090c27d0cea3354a96845f07c2023c21386670e5604842f99283024a2b84abc94f107c20e542d68c6f11763bfc6518d6910065a62092c67519aa1462090c67519aa0f8428c8d36822f4a3491440bd8dbe352a05dc5c10b8616f488c9378811f1d3428b400185de000419c8917033201943ce8a2d024a045c4e284a30f1e2134a3081412c3e491c44e889f143a1f7442b87cb118603cc07781db017602f40b18973011e58840908a030f4a19bc41f88f107f1050636984f30eb655c4296826124762872092c91700ca28b409289c509461e3c8c995f92c3d049648b8a2d09461e3c00082a100ca0664426879d04c625cc51395f928c20504b0f954f248e227444c889f064e28743ee882d0f9627a4331816301e603bc2358b35024a04840eb80bb017a06444fc87110f5e1eac1a4834b1042203c14285b504a100060328199109a245c0008a2b0266549c51684a30f1e077c1918c5b144d077e03c81df09ee0cb453241df8946587c44e889f0fba) (q (ReplayFast.packedGroup 6 0x24c1ca8705064600142ea869901ba0a8417481170cce180c2f3861b00b6109c084833304f603ac29f81411cf23c7ca918e0482835cbc0db89c88213170c084405b80b602cc0a0410982121ada0a0c005072a02b406e82e90e0a0c8c34c8ee10a7e050454e8a15143206de37791ed120d0506002805b072a02b406e82e9022e024c30185e71dc2170c38285d50af615cc84c88e90702004413d897304b2396c39484190a79045e38285d50c225bd41ce964101ba1c142ea86110be617c49738abf23de0ba416882a100b602b40498395000a53449f7871d2a36130408b827f084e0f849648ee1281a106c41983ad186626e208bc5411aca3b5c11f8f1c81db173484640eb86661d3a056c705000a27c2049c705072a024c30b800504fa31bc28b966715c20a4a049c61d04fa199c04982e905a2001c15087050baa18542f985f10b8247cc1ca805b000a5da496481290172079c0f880d50b522a84b1f80ad18de25cc69781d3197e33f466d8d6719da06440ca913f01da5cba02dc05b01bb1c14aeb8b5b2536179a049c7052f55016e38282e300b6145c049827d00b61c14b2282e905a2001c171818b000a3eac104814711020372049c7050c2e016e17182e901d6072c382811701d6180c2f386530b860b8c17494931442072c02d83e105a2001c1508705000a45cc104833316922e7c969817d02f24a9c13d82590126050491884ed1bae1d120a0c705000a175437093970ce6107a049c7050baa0ff42cb87290125045e2ea8abf29a21ada075c2e90e0a00142ea80eb0c222d8401b933b10ee516a075c60304fa016c1718705000a17542f386770cea170c07596030212176c4749329085606ac0db8403022e45745af872922fa09ac5be41178792533c2fb40eb8baa1c14301938b0bcd031e7c58f4b2092413c7fb86451d99016e17482e30e0a050402d80eb0e0a031c08b41d39912242448685af1239031e05182e30ade49c48ec84592462031a02dc2e305d20b4438280050baa0ff41d6966f03a6115c83080a32a2a46a408b86ad24e248f4a8d960b15be005c02d969f229e1d620e9c2e305d21c140a0d6ef022f5bd49c685e72f9903ae17182e90baa03ac1fe83ad08ea114422981ca81d717540fa800505d20b440038705007e100c1e48b610cae175433b8b3d06aa582caa340bd924a24041b88950805f00bc6fa40058d7e045c1ff80bd000a1c0c2ea814106421c842a285f108b2117c04080ea8283045c0a087030cea19dc7e486030bce1c6400281d3065254b428941d3809609ecb8741418e0619d433b8fc9017a180c2f388e90d860ffc2ea8005167a1f1427784f30d320c8c17192710a7e15a4289832904f627ec51793f514921bbc9fa88d7138e287cb9788c0822f1c0c26f80050e0617540e9886081d703acb018b2681d74b9c545827f2592031e9f78424817b09f439880050e06175405e840106421c849738a8b08be11642f88a25014210949f796f4817b09f4ac54005800a1b6c38185ef2c8a1704ae792e518ae00161ff82510282045c11080bd0af615cc3a087470a4611ec59680050766195caf340bd828202f4381938d2dea179c19040bd87fe031c0a085d50442165c08b92c90a7e094405e840107c21c0c279872b0e821d343a38b2d041254e4191802104ea0c840ab866722221d742f381c303e2533c30d90e3003a03aa142cdf7197a08fc70140eb81d64a1c77a914881d727ec24c89c713de018c075422187fe045c12885d515b21a245ab8c72822f050408b8321028209442ea87030a9202f406384011bae02cc3a08747165a1d340d584310cea179c318827b2539045e08b82510a79045e0a08c2f0442045c0a082510af61d1c19080c7017a100405991390cea0a1454f8243047e57fc43281c8850b4ffc132c27b0491045e0a083210c061c0c2b38116844305041908251017a10042b8841d22ba107c4749139002a4c6454f8243047e57fc8ea81c8828305042a2860302821c0c08b4141818e0884b018401017a1114ba8860301660e2c0a085e68443094406380bd08021c0c2ea87970e424b9c11084450be2155c9f780812b3d0946283870325ca0c8433a906c818f031c13e825106422c32128c27d0a89077e8408d5c83af56cc6ae41cf9a76056472440c784fa02f41ff84010e0617548f792e715160c845128445229a0b9c899853d250d02f60e780c70e06175405e827d0e424b9c2f883af1f0102f60ef81d7039e031c05e82210d4a14f2110c7970e060ffc2ea872125ce250c2f883cb075e03542c441dfa5ca075e0e780c7017a0c843a686a5233214f20e7c7030a8a180c08bd38d0bcd031e08b8545022e1c842f883210e062afc54585d525ce02f41ff92e5018e289429e41178e0619d433b8603000a045c52881cf0a0e41b20e7c8e90d8614fc1918a192dd6285208bc6750c0619dc002814105c617544378109a4e223a2063c94308e64fbc21140bd817a031c899918d28aa20f419093ff0d49031e1ff80bd0e0617540638109022e1c849738a8b157e17c432f842327de151208bc1170d49031e05e87030baa0c8c35291ef1ced02f638183e10baa02f40e781d703be172c0638229074e210c8828e770bea47bc2f386670c3618ea063c1df03ae073c06380bd06461c0c1f085d5257a0a8c2e585d52496335c73b916b0bea) (ReplayFast.packedGroup 6 0x8ec78440c580923aec45187ff117a1fec43a880310020b2461a901b0cfe040c236941b0fee1eccae887130f0a1b14327813d018a0f920c8c0491d76188c16481911fca228c3fe910526ee407c40087c10faa00a4046833d21da4c5480d84271bae148c0248ebb11461ff488282c9023e1a642e68973035a06e41238a2d0c721cac0248395070a1b5c7d890eb0789091e1c2838929a5064645187ff106e0b2439b819106f101260108fb100923c241208d3a809309448998049048e562409c85a52cf247da128c77b04a101261288049281e3922024d1331b8e009c128824704fe098c3f69095027217643bd874900220dec69d8f7b20424024080804904b23d04136825f25760a9212cc07125465292128c2470126050a123c0210126408c7d891330cce40848b782512022375c13d9113043e22ccb2e881d12e60964399824684a309ec8b7902120463ec489986671882087c7a082452cba188c4b982510c7622cc40e82591fca1ccc4478e4905b23dea12cd40f05a639247bd8bbd05fa0bfc9b18f0884a344cc213844504a246547f24251a266371c6878247a62e3922036c2b500d90886b0d95f883eb0ff416684d50da21c3a0f2c44d22bd02561fd809483ab291418189f2828704e4084c02100ae16942ec9133262e42541398a8b157e39f430880130be204240a1827f130e2d44ac4876f089d050e36e8277053e079cb2c86188213176402b86110be200844b2909500221d2473e8a8b262e44cc8cc85a52406097412f812904f22e7c933814302121a7a0e6cd2b197a343c64f40578f3a024c02b81cd073e07940f381d503ea09ec11081391d2a57a4af582732cd209dc3fa8b2c844307340fa81d52d8a2594279827b0f3a0e7c0fc976d2332015c04982fb05721a2c42a89d1145a25cc48589dd093a1aac3c7859b10a2064492441f58f3a07341cf81e500ae024c0fa9669102e1b542fa8237001e005c110868d08c908860e697ce83eb0734b628195117e4b820eac1cd2d8a07520e6c05701261e7419b8339039a1834bc581dd041a09e40fa82212c86091c64095bb2b4d091e1068ef101a2567415d897284433a440688a5683eb0084049833900ae5c720eec1cd03ab183400041cd86720cdc02b80930f3a04bc01081cb17ea0e6c000970b052d072e19c89d682c315fc10b413f9cfe5e82058c04320c5015e98b8056812f15ec2ba845b222e105c36780b680af024c02b83392c5a0654aa58097009609ec25240978126015c19c96c52c5a54c4150879d01625e2c8e0958d0176499ca6a871904fe508c0ea8283012d02c6049805706720bcc087879d073e079c0f281e32d8a54c40ca80b10b8604fc0b081cb053e1c9492f86292849072e2dd85bf2c5a0a843ce86710daa15ecb68894518460f842a384ca82c3170c22d9773128a497c36a8298827f170c2dd814305060d546a340b18126015c19c96c52c5a54c40ca80b10286445c6a340b18126015c19c96c5032a02c4222845f1226286c031880c8163024c02b83392d8a58b4a98813f016215ea09fc2a1012e5eecae440b18126015c19c82f32c5a54c40ca879d0d1e445caab82712b91025eb55827f18de098ca404057a532072c058870d22e60cdc1918097023e06541cd885f0266015c48589cd13ba080409f806302c21f643ef87dd22aa209c3e58807113a0c1487e8247137a2754111827b2fb642e44ef86af01163234208922528ee2e0c8c740578e1a04cc191805705e23f6a04bc0972d89072e0e59299016302c409941cb9eae560404b8f37032a3aac3868f3107de45cc1cd8057039622fc63789bf13ca089466341cb84f60a0a02bc60d04fe1f44201860d04fe181484291690f06015c0fb81cb2fb6050a0e5c26d0bf2509204bc70d032a025c106822f0c0a100c42f8bfb2a2e4c0495441958f3a467c0ca83230e0a1c3419c81cb023e583c0e683fd2f1607748b9822103ea083442f840f0a7e57e48ac41f58442065438681cd22e61c14bc583fd0c1a0ce48cf827f259207d479b8b751216278c03185308443072c01d8195067202c484b41f58c1a050a0e6d7bd039707340fa8195066e1c34382919f0c1a0ff40008279117e072ca8a958f0dd9072e0e580010f3a083407b827906720cdca53959119025c720e5d46b0eae0ce40e5822104fe4b2405e883c84433b84a3595892f1e57e20fac19506720cdc3868705233e175c8b981cd07fa07d413c88bf21de5624249978f12e657e42a991791b3107d60ca8705039a0ff4306870d22e614fc19c919f04fe4b245ba81430dfd07ce1368ea8839b0654097870d22e61bec19c83370e0a467c2eb879d187a31bc0f9855317ea28d40e6955109d907ce4ee890b13a24f2cbd14195a33e175cb6280930a4e259461e921d103e0ae417d807910aa06540f9804e832b024c6918d112eda347c39c81950eae260a0e9c1d303ea01bc1628caa83eb0b0c1638ce083a702bcb3b82c9199d06dea718d56828357e408b86ff13ad045e01d960f176504264b295c90bb21d2496490950022024c09c931704e6467c89982772ee6097c2358ea90f2e2e1c4ec80dd048235746958d5f197a327c9e08d5681bb3bf46cb8f191c063c549e08f1a815b0a84b2f409380b600144b2405b800a45cc010805b0e0a175413e92e70c2217cc51291ef015a001432d405b815a))))) (q (q (q (ReplayFast.packedGroup 6 0x41944db4087820619042fa921d0076583c09d813d009a031c1348086827b4874081805b009a00ecb359355026649a48ea81408277043c183909723fa082444d411b8082008c08d818d0205046e90e91730206013490e813c820748744b240499aba5d0469540418046467c02080230092175c13d85270b4d012602080230092335c13d885302063b32067c3950dfd0126011804102760a140498229031e1b8c386870b0df65734024826d136e046c11f8d5f11461eec97f8d57019e342208dc15b19d5033e754811b06b60cd45aa4049a292098cbed9695009208fc78d81910592460406791831e2254fcb7c8d9680935f6c1318d5f059201248c09481019e353ca9f96f883233c6c164918123063c441448d96831f0104011813b04f60e6c1ce8853219a04f6a8795cc8277175c13c827b072a07748f74101860e10d49df405d8db23e3c2148f2880930b2467d948123020a246a740418046010402e804881bb024c037405d872a175c91f800f2182259202ac6750cee0d42024c0230082467c1ca95c88083008c024919f00ba010420080552b99035e13f825d286212c202ac40122e60654a87404180aa38841cd839d00820c341af4087873a0e6c71085d7032a4abc8f78675010d017602e80112c21017602a818d2c8a097202ad19f2b924f4c45f80930bae005c02a82fb0a4e276c8f988170daa1192024c0230092024c8cf95c9247e22fc93e805508960174062cc7b1f45017603782fb0dfe08a42e4805d197a33ec66b8623112e03143ff8d09117a3a4cabf405d80de0bec37f822900ba035c7498817020604ec76640d79bee17241148ecb02b64fec9e085eb1d9a13e46c6405d8e6e172410b82430ffe1ff403c8f33117a441431180c521ea16dc7ad8fcb084e4cc402e406f9da6357c1218fd28093008c026809300924524ba7806f01ae1cdca0c8ed281af0134ba780930dfe040423b819507360e7419980d7139627cc0ea82251482380c6cb84391a1d035eba792670ea2035c99692d301ba06dc11f8df71a1e3632080c04d012604f4ae689e3031e48e4080418f859a4bac0ca917314dd040600f89d080df008c026974f2292024c37f827300de1cdc08095cd027b214c20089d1003e278a080c5c90202040c11f8ee51dd6188c062410382b637da080ccfb2d3a3422037d41909790126011804d01261bfc2eb85f5247e22fc93e8e21001e005c18395df0f7206348f791f3164e5d8c91c97090e4601249ed806f097a0db47a88f4910224102024cd2b015e056c7fb4041860e0e6c1ce852e804740840c780411e82040c02480932046040401186810cfe3dec80d8bd1069a015a024c25500ad008e049902300923aec0c78fb1057e040c371813d234a008c69d413d80823d047b0818f1f62040c04990230e6e3f945c08b6b203a057c69d4101a042024c81180491d76063c7d880411e8204f439b8fe504aa040209ed0210126408c0248ebb031e3ec415f8dc7243e1ffc45e881502061b8c2e891a52b8216d433c8681203648d47bd811b027a131a0c7c103031b0e5402b41038092040c2fa9286827b375c29184448207040c33a86771a7601047a080491d76090c94383411f61040e0208f41009218442dd94b3250d010681080411a750316340931f050e4972020c0491d7601041218fb0808301046e380491d76008c08186230b9a04f47f280c505420b3c17482171ef6408c14387fa818b031408180411b8e04f47f280430066012475d80230c46225c16287fb050e425c7bd413d85c2217a020c0491d76008c02091bd214a1fec12180931f62408c44b813c82330a8442f41038206073c7d841039c9201040248ebb0126408c16488a30ffe20dc1ca8fe50e6e0dd2080c23d1e1101060248ebb00823ec41218d3a808304040208dc7286a3924049902302020cf4081901b21d60ccc996410380923aec45187ff117a43d409e41018126012475d8f7b0206392401685cd0562085c3ff88bd0082371c19f8fe5068e0cf43118c3520461a0447d901f038204041ca8fb082030c8c17b81010719040e0208dc7067e4ce47f241018b9a085c3fd872b01da4694321810080830104062c0932045010619e80491d76031472480411ef6043c08182cf053a17042de8119027b0e547f241198d320da4162873713c60e745ae410380823dec0628e4900923aec014808d0c46173461a8fb1057e085c8c187fb0ffe1ff485488bd220a4ddc80f888d1fca0d0c39b96510c920404ae081032035040637386e9078d01060628e4900e2012475d80290c4617341598b850d02085c8c18fe50ff61ff44018263103a44149bb901f28223ec4080901b0fee4d843f88abd0bc2010468e8f088203012475d82b3170a3f940628e490052173410b87fd220a4ddc80f81bf12e6044440087c12306098c1a28281011a0cf47d88101033a07e40fe8f2d1bae04645e68aad0b8243dc59c8e76820300a42e682b3042e1ff488291830d02023431187e911860404395813d0c76109c4588dd6827b192484d41018b9a085c3ff88bd01da206435040c580923aec2e68623005201c41649183032206340c780c504c6228c3fe910526ee407c3fd90a9011a04047bd810398aa568c8088dd70fc104060248ebb1146200c40087fb00923aec164881d020242d417e86810f661fdc11680410bc2) (ReplayFast.packedGroup 6 0x57c2bb803d0096112c120862f0462194448a40b9818e14fc0378789072a01041d086770cea024c12c8667040a496444f87cb0172019e0af803d0096112c0338255048e0a0a05cc27b018e14fc037827d011a5acc3db89c3017229d2063c09304fa038406391212c0631ba063c0e1018e09f4031891e81c3031c020809304fa04d40da8757123e09ec972818d01c106d61ca813584b2010401e80c7012609f413d92e5026a1d5c02b891f01c3272c52080e1148900f601e8cd6826b031c02083a10126096413e813525ea06d405983892cba278a0dac259012601041d0813525ea109c132413584fa5114b46900a81e73b3c82a8b9b1cb9031e04980c704b220341ca80dd08961cd49478fce818f031c09a40f190be1bfa070c201017e0e8412c866729ce226444f91550f9603cc0788469004a023401e8a9f1da2273c8d180e081d71e4c0378093003e09ec93381b52a7225cc0ff80eb03f2180c30485272472432401183872cbe09720fcc27d00de096433389bf1416591448880410f1a096c05f85990f6e227c04687cb007a03cc22591a31d0903ae04981b524ce007c33a879304b21834ba994b1072e0e1c14b82a913a101be07581f9048a0104049801f00de281c7e7825d247107e602d81b584f60e5412c827d0cce5b2cb95801f24721c6438b825b13ea26fc6378a5519f609340208d5d1abe335c695803103f103ae13683950126096413e81b51da2415c7fd82c52292357407586f4836b01041ca809304b209f43338285123e018c6af8cd71a560b1401881b4850b0e54140c0932f6a0122136c093048a2904020806f1fa23f4c39b8fa31f9e097612c8e9f007a0e84049827d299a109c99c978080df091402083a104f6271c33a80930f42096413e8e772dc2088c317923f048e287c4ee86512392101421993a708b6285202ec2871d090156021954a807b00f402e8054807b015401e83a104b209ec0af806f089a53e41d2927d050901be819927d2291015604983a104b209ec02a815e807b0e8412c827b02be00f404980559abe2adc02a83eb24fa41c202ac28124960a24037403d8742096401e860d04b900f61d0805d007a01a489c403da7ce0e8434c828f00ba00f41f09379058a0acc1368055047e3baa02ac2a104b21b04087830b00aa5d3a136c2a104b24fac3c88d2b021e0c2c02a403d87c2591412c827b04fa18bc93e88bf247e0c1c69b80150a325dac01e93eb04d9017614786990ba6057c014825904f6199c14983a724965afc42182b3220a0a6445f83071ed6095402e4299a292443c144969485270a3c1d0825902be11346e99149088a109c13d862f1c4230bc593428f8742096413d815f009648fc00b828f0526113422542938d325afc1d0804b2496031415085350cea19dc189428f84f60e84025927d0d3209640af94ff2066536c22693e685174a140114289872a1bfc1ef8f36850f31047634283889a468c9258e848503199c82b8d5f23463d42136c023227209969f38cd684bb09ec12e88bf031a012a12ec3370daa181c0258265247e005c232804b247e0054303826524fa18bc30088150046199c14787f90516171493097090c36375c225825d139d0996025886104bf51bc45f425d80464c347a34259804209920f0c45b142106d691181f90ffe16d4704415f83c24c5c0af81b5066236ca128c2450a3106d602d8c9f00d237846c68041072a310c6de415f993e06d40af8d8d048636ca0afc1b51b1a010464f802502be376c002870d1bc2078412882a1112a08fcb678d9684a3377c6c689e105c20b3c6de8da70e6e5b8a0f0c15f1bb606d40028de11b1a327c0208d7d00d22e6a0dac021193e36cc0ac93171af9057e0da81e11b66057c64f41e18082327c0ad94a31afa212440181e1214636320f0c041004a377c91181e0848f0a8497a82a91bf2043c189423b9a2a118c68b423381260a9a116d7732cc508a6b13968684430e741cd886284171dc426b94c683f31cdc07641f5847a33ca0eed79708dd07563978cf0839f5c1c06595f10aba116cbb5902d29220a920bcd3312a5a15740bc41bf81f24374844949c8373008c7688eaf1da651247418bb6808f011c78783ff1e2d06de1d0809322dd06d60498de0835b00ac9fc41959dee3a9a0c8c76322d6325a04ecd211a26027464b418fa62e09ca0bcc5d7267a1c2430941578442543a09ec09322e1014e09e815700a603448e6413d827a05e4b88921d009505e60ab805302f104f609e88aa82f309fc06d91cc82af04f410481570376010c0d1976d031e07da0abc2090f0604f40ab879d07321e5c1ce818f03ee4a7c0bc81912d465ca20c8d2c70d76111422f832f1a9a286a0abc157031a055cbb684af0349055e09e815728be063c0d24157841204f40ab818f036a07dc94f817902fa146428983fb07920f44222845f2e52311434e853d20a9063e26e8512827b04f49728141895e4a7a09ec13d00861e8c8d8960904160ffc0a08509266259149689734828307b4119413d8d964b9209dd5e10265046ebde8022818f41a437e40878bae1852026c1f50ecd01060118041009a0e54081404d8082008c08d8103010e013407585fa809b5ef41fe804d00b619042fa921d0e16520c19a83e325924844a4280c704e2265a063c05b08ee00542eb803b2cd62dfc547845d266a)) (q (ReplayFast.packedGroup 6 0x34d421f90f1107e21d40148ccf0fda176410e800f00ea3fbc64c810904c60b7c67b8135282e4f0c2ac8d2c821300842ec821b0492042209ac7ed00421a940a1411980ae218203ac5f307fe4c1c1ee80751a59045e6998d2b1a4a10fc0148ccf22660782074c029233e333a014c0291a4a34ac699843f02ba344402d8d3501d2045c68282b327cd045e0148d251a5634cc21f815d1a22016c69a94f9015e32642e98117107e212442190a50f8644141ef8cf71e5a037c07f41178052349469988f1193103a60148d251a5634cc0ae8d1100b634d421f94f9015e04649f340299a66024c69a80291a5607442eb9221012634d405788a30592075c400402983a2326469584470b9a00a408b80af11460b2440080e9039a221a08bc1d1042634ac4288d11026a0b3c08b41358d32326468281350566114490f8d31036e1ffa08bd21d1a5e084c4288d110076045c4eb90971db9045e90e92692bf249ac08b41d19a6600dc2eb8d2b012634d41db85cd084e115c2298d311a521cd40e888b91176224c4018699114611dc057921d2c1e34bc69685910a3a2ec20eed1350ec5075e0578c99088e0f5469481cd1a62073e2288a10839b32640c990ba82b7024c00f41598dbe1ad208dc32d03b9037602d801f803e03741ca92391405037633a92672a72056409c815b023603720adc01f247202ec54289d082b309141c386b12472016208dc67509123e1a06ed65f08dd0036006801f1405003608d80dd04fa0034059856308ae15a435993a70c1218340ac83ff02b63754270415b8a261e4c96b814f06522b9c5bb899b2d5905667c3811bac065b2c08d805b12c9046eb0180052d9500362b680dd038215bc13e803d012648e400640dd83f2037413e973d016503760498757072a024c89089650f2653ccaca804b01ba03eeb8880e481bb1164bee845e80bb009413e95e2808f44cc106802504fa03ec7c38399233e011c97281cf00ba22247f995f30df22a2a044d5ff00bb4b9413e81cf1421011e8cf820d01f6032c7788279008e40b413e81ff0fdd011e1068ef1006314f4012c089004201041d080310112335c7688025008e2a7c02d8ed304f204bc1ca805d07c22edc7574047839a00c4044805b1da6010413e811b0c2e0f8406e8df7178a211445e88490fae20fc40e884b1da22e8c66b83230fa63abc15687370c7e056c35385e31d1e3b343c585b30cf619f456383ff07da011c76186470785046e0c6808880bb1884311805c81bb015404440318216022406e803103ae022408d80f902b22d1c0408641033208fc43d415983be00c4011811b084e02d401981592509077e044803103ae008c224811b01f203dc1098043013e02940ac81df035645f4845928504fa0f841de888a83bf022402d827d01e6077c1f083f3077a41320ebc0310236008c044805b042609f46ae905703ae062c0218e5f02b6413c1de83e122922ee45638f8e83af00c408d80f9084e084c1ec8279247e452208dc427011209f46eb86271fe65faa018c0230236075c0e6808900b620c401883a710921f0c06f815f1e5a084c04c924b03160a8437f8f3721be0f7c453969483af022402d8831004600c408d83a71092200c0eb8c7d10bd075e04480230236016c4188031074e21244018159042d07361ca808882b3022402d83950559046e04480dd87c204ba044c1cd2b92075c06e808916fe073408d802301ba0964213832d048e05641324247839a091c06e425984f208340e680dd01125724126c3d9247d073684a800f039a075e13c923e839b4c5c06e81d712ca001406e81591abe44cc98b811b004644e49ad80891a121dec0e641d7997a0904701411ba33e037408d846703ae091e6fb82431979075e002917b0802175c0ac8d5f03ae4cc4a1580df02be091c3df84511ab5091e06f8cbd19ae35746a782bd1821046e1d085270235037612c80dd02170e8402040dd92ca09f430b87090dc6024c7e980dd02163a7c01194ff2b92459ca2982470d463f2a085c27d233e5df4a7f40dd92ca09f402083a101ba185c89990950bb257a4af587092bfe00443a48b2d144a40b44ff40dd80820e844b2827d1d3e169c06e95c9173616e42ea824d0c2e042c0288079054237e415487090a86043c8b2831284b3024c7e98d1907c2149c7e8802304b23a7c126823f05424bd46fc82a91de6043c12a9125242e3ccc0af941d1f9d09662938023012645bc7e883e11fa62ffc06f9133262e057caff8079035a0be40368fa30ef63d6a126c0231fa23a7c8578b9b1f8258048e58078846359bc95a972683ff1be413e845b205a04c20fcc0930ead0116038844d0b96011495241b7917a1b920daca1118aa116a07ac73f01e9068625c91aa826b34d46998d05193234a415983d481d71e84a5f829681c3146c21b40c78a7a00f2062c501144502e61f4803c80cf012c3549612807b00f4033828080df031406e8737089500f603380c70a7e03ac037803d011a09f448f827b00ae272c9568bc6807b09f4063853f01d6247c020825900c600f2033c0c70a7e03ac02083a10cee19d4049825904fa199c1ca80b9123e019c1ca827b04fa07043f940b98082031c1ca825d06d214fc037809304b209f405c80e1011a07044b981a1099e41ec487837b1215038613d827d12120104063839504ba06dc1d082590cce) (q (ReplayFast.packedGroup 6 0x2d65e783ff04fa4c8c55f800b016a0e54a6a40b58abe4934ae580f7041e002c0838b0d0f2a009413e874b0eea002438e8a2d142212040ed8a5c812f002c097932322e6025c005833309e6028613c827d145a28bc91395c713d1025e005812f2646022635d875280bb5c1c06595f104fa4cc454596e6809f3964005404780b6002a00dc09f10fe1022007c231025a59ba005c965000a011c027802504fa578c00d8965000a002c1f08527001e025c213805d12e60ffc050959108aa3c0c0ae82b680372d4413e801b1516003c005852707c2083413c80d7255e022204bc04f004a14f406897eb00ba25cc027896500160ffc012853d259204a4ac88a250036003c002852722e20f840409567016a576400e8033032a01e409380c90c4601d4b899285087e462cadc8e711d36286441f869b03d1017613e801b1516259400583ff0a4e00140278025040e017429e8a252b224b245e187730ef21c54ae591c917121bc4a65807480bb081c05494632c66598a00dc01b00ba02a405b405d8036081c4b2870900160ffc0508005009e009413e853d144a564409492c917861de438a95cb014a027ca8e8b8925b612fc02b962d211207540e081130185006e0058965001e0ffc29383e10142013c012846f0542006c29e8a2502d615ec7e08f028037002c4b2800f08de0a84302860b0df20ffc29383e10142013c2138f03217a15d402e80d12b69003e13e804f145a009400796c502320cc404b400f84f2083413e804f0016009400d85f5247e22fc9578051001e00545a881a929ba04d4af140979446122c51f401b86d2083413e804f145a259400583ff004a025c08483852bca25cc08d8a790f0255f400d8c4f092e45da00dd6332f6e006a08dc27d009e28b44b2800b07fe13cc01280b71456023407b878f092e05c450895e32b6a28a2084c27d009e28b44b280252cbe1be405b80f71456125cbbd97272e36046a05bc00b0c0a259438486f904f20834293804f004a09f477884b1016e14f204bc0a1012e485c66e409792ca013c1c295e505aa025c1148a78812f09e4005852701422594027827d0e12182c30294232a96025c66e400b81422594027802504fa185c0f797710df204ec09f84910016034408485b90bae083413c805702623bc4b8d832d18ee0decbe193b72396337209fc965000a011e13e8047028504c6a3193d501a2083413c8ef108aa04c209ec13d0482090c6f6413d995a32aa09dc27904fa04fc55380d1041a3bc458784612bf64c94023804f004a1244213813b08aa472c9ea807900ea5c4c6a48cf129f243c474e9421107d04ee13e8025009e1244213820d04f204fc5538ef101a257ec30b9325008e07bc050813b027a3c0a09fc27d0c2e09e41069325008e259438486f901420014a12813f02125a445128ef10bae12bc93e947d063e209440d842708aa030c282413f84fa013c00580248277009468f83f11f6d04664b2827d00ae261c30b87732d1d03e6019813a814314fc4b28005009e009407c8527027e14f408c8459014202a4129826082bb0a84093944100f104fe4b280f907fe0344512853f000a5194027826110d65c9cb9d40f98a7e2594002804f004a09f430b81ef2ee2002c24880d102125c9c2dc85d70bb2117c22c80a10822152ca3296230e3a289425780f9027a43740c497250f064edc4eb413d92ca1be405480f922660014150877f054e09e44b0971b0263259437c827d04be4abc91f927d00ae0d3c1ec8cef08b256d42998130826b25941ff95b525922894568877d0ee6261c1a797608233149c22f411786fa41dca5f410984fa07bc3a49156811302246c240e98bb2184206fce9905923eea064ce81250a3cba044c0df027a57fc6a481ad2e25013e02780472331013e027820f011226ac5a892ae811303dc074820f2c6659cc04981090152029c9268089009e088c13e919925ca1e8c13c88e1071a481cad4835727aa0d3c5458665054e1b0c4f0965f04fa22bc4e28a6714ba29b43c5871301910426053804f041e0bdc17d972500361cfc470836e81d3013c107919925ca09e40e0824c8113083cb3f804f01120144b838279046a08dcba286d50bfa5554475801507b246645a1903a811317d4027c20f004a024c074879b264659fc0278a9101ee2c64084808923320a8424291af167e11fa084c32d011309f44b2820f01d24c8c0f7804f01ee024cb3f8b190df2466467889d705ee07641bd843d2e365f0a027c27d01d24c8c4b2820f2cfe5c1cac49669011205e4678833d009e46641bd979a809f09f4bb880251b0a013c8da97991a9102264b280e92b1259a4044970701964c8caf8827d13565dc40ff8ff31bae44ba074c27d12ca28bc371861706620f8454580750b1e4cf41ff97132b92173c07480df041e19a46788263087e28441d19633108221b425384612ed659cc03c943125ca11545cd862481d31b8c30b83e106624cf4b8980750b9e57240748427074620fc4258a2d07fe5824a30878b1a2a33949fe90fb091e43540fd890281d35c5c5084075812601d469181f519c101d677c813e805301d40148ccf0126063c09c40758052333c16c80930052333c89980e9015e045c0148ccf193234cc6958d25087e34d4878883f10ea176410e80210fda003c03a8fef0232042413182df19ee2b146998d2b1a4a) (ReplayFast.packedGroup 6 0x1400c850723ca0e54139401f872a1c3413d87a10676018400283ff0c12180c00c867504420e6c03b81ed00a220a406c801f0f8a04fca63820b01063ba200fc01f072202044b940d9800a1c3433a8061044207b41cd801f0032109c3a9808180ee1e8400f81c707a6048c2894061800a10041ff86090e1a006401e806106761e8496b851325ca08441ca813901b205e42138199012202042cb8c4d04ea074c4eb40d9803e2844945875280c30e540304091835614dc2238d4280c31c341ff80050f4219d400c8179000e5b2413d89c50122141c199839b00c102463af8a2b13d216bc5174061905209cc30486032da6284c4a3858509ea04fc0ed401980c2183490e87a104f600640258245247e144c5bf935501b2517a00cd21d00320154071401980aa50440308005243a428c191827b0f42007c304860307c2047c27980190cea089c0bc802914b6059c3ef88070122278c4e58333118e27ca048d47101221cdc66f96bf1a8502466a28f6319c10216031800e80c302cc030921d0e1a03ec00c80fd2822146413d8005003e5914191811f09e600a4508845b251615742028c41284604cc51989732ed60ccc048808500ba22141b081fd12f224144f989cb044a0caa07ec03d08be4b9400540fb80aa018690e804b04a21be4030954b006617d40d781a301fa0bb45a3873f05e9018612886070e121be490e804b0bea03ec22d89452c9a01840b18b6a80c35d3432c8061062255149aa823681f703ec90e82510c0e1c2437c804b0bea00140b6888d16ba19d42fa896900a205020b6c6070df2487402585f500c241642448969028303f494f40fba43a038e00c8b6c81b317d416a90f7242218f4a4281a516fd021690e808501f6012a042c08503da29d4202865708f205b490e870d26f219dc984851509b620943ba847108be51cc388853f0646047c01e84f30666014c4b980b300ba07f404887e5110a066c29080e307ce27b2048c7db02cd021632b81ed08f2078c042870d06764de43d0827b26123dd4029970d2f5d02160f6865708f207ac0f1921d0096216c84286df063a2c9a00ccdd7084e006438686010c0e57fc0258695062e508c2c140198cea19dc0028ab7007a1114213801f01b25044a6581410eea2cb404281ad025a04acbb1853d003202420d6c445084e508c048857a81b3111421395ff048a1a542bd4091810a375c21380910842170cb2285071601024698b8a9f08f2039406c81c92e5225cc02e8091047e14da042c4db21f10066222859d02821dd46eb801500320214a1197c7253e436c9904141884e11146eb8779189a30bc0429423028211e20d5c537088244e20d4c359289500be3d4857f005d044e089800a832b40ac7a18ebd2026392a005c00b18d5063e00593a28313002c37a40bd801602f2032c00b00c905f6005879e82f3002ca304001801600020b8c00b201505ae005862c82bb002c42c4153801620d209fc00b2a6903fe00580fe8277002c24641358016303208ac00b022904c60058152825f002cabb412580165d2a08dc00b1a8d046600589488227002c24a410d80161aca084c00b0cb903de005842a81af002c9d340d180163192066c00b2ac1032e0058e8a8193002c93c40c3801642c205bc00b248102ce0058c6e8153002c9c140a78016537a052c00b2589028600580b2813f002c13f4097801624b202ec00b122d011e005891e8063002c48a40258016244200dc00b12b5003e489800b801604bc053809700ba003c2138031004a006c5e1853c803709e402e800b073a006c28980468037028400d404780ba00c4023800b020e010c8dd855309a6002c00784270062081c07b8043004a09cc26c97252e7e0f3429e405d812e00c42b6800f084e002c97291730ac201740d5932b0bfa0cec02d82790062027c05281bf01ee003c213802504fa19b4146915d0cd228b421e848114e6576a02ed173001e109c02e400f8062003cb048a10801f00c40058a1101522d4400780a70af20e5435d96a7214608bc5219349016b144c0a4400f8062002c1ca800e814f063400540a18062081c2958ef0803700c404f80a5040e09f4204908b0036005c59883d11d9205f425a92d6809f0494561403180160e54005805b016a00c408380a704f20834027827d00ae2a2c0508455016e49f491f92af117e4f54066810d06660c1cafa839d17ea3adc26940b7816a09e413e8057151650c4005805b020e04bc02780b7067604cc0618513237650a2061d29707fe3ba205bc00b016a016c050827904fa015c5459431157e02d4027959301ee08340058b1903b5028602b800b00b6013c05b83332a1e028205bc7570ea500c605b80c9001604bc01880d1016a0f2c13c9567247e0e5408380b7018609f47808057157e2a2c30885d7016a5594005820d01a20e5402b805b04fa013c05a810704f22c3c516812f004a032c89d90e712ee076c24b897e8197002c02d83e1004a56441ff967d0886154c4d34031809e00c2064c04f0af502de0058797072a02dc02d956a816f002c1ca80b7009e15ca061c04f04c2002c1ca853f016f002c02d8756816b013c012827d041a3bc4af14097872a002a027c097249a2f3c99880970abe493402795f12e0e032cbaa404f809e011c04b924d041e03dcb7b855f179e09f49918a8b07fe572c05a82792be9)))) (q (q (ReplayFast.packedGroup 6 0xe46908213005a325c04180dd069a470c091802d192e013c0158d130076348cbcf8d210b92175c68b80730b3d013e109803b1a465e7c01c8d21090a020a016c02b0632344a013c05f192e000c013933900f1009e0918027199a00b408f8d210b9a33d401d80391a461214bcf804e80bf34840138ccd19ea00ec68f8039011601e40c9805f033d009e0158d1319ea000c2ef8027224601e202fd79f02b9009e01d8d1f007200ac689806d1a2e017c45c87c1004e0b9464b40278326009c98a405f800600ac02f8d1280db000c0158d1300da017e038805f1a4501c6690803b1a3e4ddc05f406d880a00ec68f80390056344c69088b3215225ec9a184610476147468d809512c9000e03881231a4600ac6898d2100da345c310803b1a3e00a439d8039199a14ec162918500f212dc9a588b31a36000c854960f01c22a92038c06d00765d74038406d80da022c03c408fa33e3332045c02b0206344a038c02b0c96344a036c03b023e00ac68982e505b900ee091802b1a26309c036802b1a2600ec038808b05424d2406e408b80e2333464b802b1a2634841ea8d1708a2192a039d09d07fa08ea036c06d0056344c22b932b12c901b664b806d00e300ac8cf8d1280db00e40158d131a42333424283d5039e345a01cc02b1a263484216864d05ca345a015cd210056348c036918d013500ae0478c97005601cc68f9393108644144228891117a21243e1806d013600e41d080710892172cbcf88f72142431c2da8667281e345cb5a941f0052022c15082af0dc602740cb8d0307c202642ad810f09fa3a542c986c3248a0a6a04dc3a1011e01c464b80731a3e172c666815d2f3e4dd48b683771086340c16291050052431c1a691c31a2d023e0398d1f089244cc666922d011e00a439d81a106ee21cc67a82c50cce030c03a408fa67201b2039c06d016e345c2198073226606f40918ccd245a348c5f2883f10924294401922300525f1467a81a1235a4f9c395833d05420e32039c0b71a2e1884219806d192e048c4788d23108644148c28029281e02dc68b862108660e84036808f0246348c64b88f1108644148c28d1b00e620fc854840d0a3e4ee442487c3005614fc08f8ccd0136321499f823b0182450205bc06d074202dc64b8071005623c442488030246348c05d8ccd243e488c06e861f005102ee03680b70246348c64b88f1108a22f416c8d030a72503c014408f874202ec9b9808f1a46325c03688f1036a211468188bd0a7200a41758ccd01ba4f9a05dc06d226602dc7d48ccd1a2e0a8421993e6813b172c1d09373032221244018c97005602746668137244601d204ec3a10b964dcc0c88843220a01b48c68d23108a22f438082a1223901b61d0815d013a01e46898b25029200a405d8c9700e2092c0368d0305a612ec10d4149813a01e468982f9017f44cc64b40bba266027666681231a46344c03c880529f1026e03893731a26333409b93e700ea0a8416282c9012600a403c80dd069a2594029838d2812101c1ff80ba80e305740a48cf51a26325ca0e80710c4600ac2e5937311e250e43d3809d03ca20fc42181fd02de4294882809b033a52942db87e3017e19243c387eb22aa0f048a0868104ce17a425081dc8293325c67a862326e6344c8789439107e199c8528163294904de6899373192e04dc33380931a46052467a815702c7098c04f4157a94a204c4238be48293095401480571d2e5afa09bd373192e344c09b8ccd029233d401590ad04aa00a40ab910d02bb048c69141579a2622e445d8847100652a491183b5000a348a0a4c02b261904de689802b0b965bec67a8623026e273c0c583e103623a520a0c44d02bd019612280650c2d04e656e95190eca3082099c21f013d04b61be86968247016c047411d8ac20ec206ac5bb01a904163be810481fb17d42d1406d8b9201b207dc83b054d038e0fd816481bb3eb421740d982b626b206ac5c30f89020e2e6921f0b0248d2040c271062501de0ae8a18807f036402d80d50106183406e87a122e60e5401f8767222251e40f882e5292602040ab857b1dc100fe06c87a1073609ec32b839501aa1fb48b980dd00b6182430180830c1a01dc01f808080ef038c2bd93c90ae2070c38f80a908060f24a6393c71872310418a807681c728442218bc1237503664b280d5803e1a92041c67700323e1c32b93170032024c30486030c1a314491c8965044e020c3b3803b222251e42d8976303ce035408888a50b5205248dd972923be1ef2041c6570c12180c00c8965044e024c91c93170c1a100c1e4808300aa45cc8dd8a9d1e62134c09691171421020e32b801918a22594049805508060f243048603044e4c5c306839b22e646ec54e8f3109a60ccc50883010ac902061ca86570042020c306801f22e60202041c6090c1a20a43e284130ece116a040c68f16825b245fa8b8d09a500fe32b8609226600341ca84ab02d600fc1cd81f106aa0024b6489d6807f195c1ca801f095644cc306816b22e6100c1e4803f00ef09cc0a4403f872a195c255816b2266007c8b9860d18a2100c1e491bb0aa6182430191e50d1e20a41aa96b7202a07b45698575007e4854269811d13d205e45158ba9145d0186135875522fa08b200fc0050c12180c386801900c2007c03b8513072a135c13995a30e3e2c9a03bc01f00c2) (q (ReplayFast.packedGroup 6 0x1de413b90852a3502ee00e810d01ae02dc01b89d706660e6c0fb8151073a007c13980a122e6109c04d81530fea3d840f9825709ce139423c81730027543c009403785422fd419d83090999007601b821913ae0074021837d041202dc19d80b3045602e602d8bf4816709ac00f4037803a007c135812d22fa0824003801d00fe02dc07a8f61006e02ac0588455211642cc8dd81252b9900de00e8209025a45f4021837d006e020e02d8272806f02a419980f702a23d841ce87f505a2139c26c8096803b010c096837d041202dc19e8595259a497c3bc801f020e020c199817f05a202e400e82770e7e149405d401d8542098c0c580db01a63ae400e80ab006e01348b881951bd256bc1b980b30cc220e205cc20901060df419992cd0ede041c00f92db025a02dc86680b8817745f413b84eb216d02e62ca82d102fe4b343bc877724be1a4c05c8277210a2b2a05cc2a101b6034c75c801d015600dc29e800d07c22b82041c37d259a1dbc083801f0ef21654021820913ae3dd406d809322e6049404140b7831a2592046c2b901130bec4eb4073873a0e54039839b2a9613cc06b810d011a007c04c8089000a499a04cd0e70e4e061c7b0826b0eea44a499081f681130c8c4b981fb00a6152c02e808913ae0ccc04a8787013228fc05ac9ef00c6541204cc05300c6423a04ac053148a0554520408980a6049c1b880e3231e2902039c0a112e60234000917309e602248cc83230132436c00f8021166e4b944f58455217201740fd806302d21f7c3e5807301dd0226000809506f60222058c17b06fa22a43e640a5812a1aea04fc7a3297e0b44363409d86fa047204dc09324cd026604a80010111025e0c68020812b54b42b680a11422014c02e85550936057a047c0570041022e01e8a10810f4b240924083819e4bd2039c05300ba123c50e406da592007a001c00301d1017e001814280b3000c05e400180060002029c0031459013e00196a8809b000c09a404b80060c6a01fc003023500f600181188077000c55f403980062a2a018c003077900b600180a4804b000c30840218006185a00fc003013d004e2a5857520ba208c7ff8e651aca416c39b8007058e00e2006c28b0371002e155836c8007024c001860d02b6002c00f9173072a000c01e803f001a063ca87805d0952039c0a2400b800600f401f82450249000e009800b000600840ad827b00ba02cc5709739255a081401e849f13ca5414505400b8666002a00bc4ad105e3b7a005c00b0027000c010805880170e540129711000600943b3804b004a17cc00580030ece0034914845b16a619dc33a8017002600841cd8f7518be02d2012c15b007a00c400980030042514401680870be22c9c32a85d726f2002c0068ad908f200940949073110614644388ee080630084065402d805a008400180132ce234da016c15b0006004c04980212ce2514450680b30289005e00188788027004c010800326f20cec049886902f9004e001833b233e483c0254003831a000c4b2800504f6004c025919f243a005c17b802d0cea00f40108479019500b602b837b0f32002c0f886710cea2da4347813f01aa593200bc9650026012c01e921d233e1be400280570006056c010800b001a19d460b838d0d0600b4a3c847908a20712009c27b12ca1be412f923f002e119413d923f00ae22fc30386012c5a11ac3fc871f072e33ba001d71100960f6c8cf804b0126015c303800302b61e6402684af0df2167cb348c17071a0bdc3478013053d000eb168fd904f65c444b28053026612bc33a8093284a59a401e95990d2a000c1539794805b052c153813a8027004cb0840218042002c049928b2a5a09148b980730ea50096005876708a251e2010d1730e1a091200ccf072d5e3c4a007cd951b3610cc6c9400b805a00fc00581212e220394016400b807a016c016803f001a056c13d862f004202cc0058395031a45cc00c9331012227fc0078a1b1432074c3c285030986274a005c00b02263774012402d807a00c401689ff004a120c500402d807a14f4016801f22e500a652d8028801b003401f803b003e45cc092803c801b013caca800d00760d94027400d80be013c01d800d00da01ce13d89c50e1a0ccc5178a3114062b5c4f4406da5161c3402d875280bf017c01d804f0e1a006402d80f704f648fc03682732d060cea036c6770076013c386827b0eda02a4050867500be01b4873817b2c622844059819880db2da41998b5480cf06a413b404f807a017cb0980572c8a09ec01d805b2266199c33a943100e612ac0b5802f0106019ca7895792de201b4379804e8107017c02b91730076016c0068a0d01662b840a24073807a45cc065407185c202c2036d57900ce1cdc03683f107de0512036cb7907ea3512033c02907ea0fc47f3405f872a00ea027c62301d900ee01d8799001a09144b2860d0c0e180400280190df219d43b48c1722661c7c0338051009e11dc17d82f7260618ac85980b91f2a035c06c404f982e181c3cc827b01f900ee01d9133001a1e8412291c91fb208240dd804f004e1b2436680eb0d760a9c0c4404f8e5a3f6201dc0a1021a035c13d8245007a48fc0258037082a149c065403980c6025a018d537001e11f4018402d848a031a015c2c900f1009e68c80038056344c047803b0246348cbcf80270006) (ReplayFast.packedGroup 6 0x14011803b0032275c049800d005e00c41ef90832812439c4eb8031007e476c87480728063084c37980af059259da017c2130bba0b1403a4005ad9e00144b24023801a015a00cc02f00460104010801922c6100a00cc09304260a8401782cf001a010403f92851d823bec8b881610ffa44143ff88bd002e1c0421388f90cfe1cdc018883700320dd40c5833d01424cb40988dc880830ce40174031866600ba011c02f054200c400f83ff259201ec386807f250a0494011402f92ca0034049821305f6001c00f802f00ae01ec1ff8757010e01bc023402f801a023a00cc2131d823bec45080179a8608fc785400589e60014028400d872a003416a803f12c9003616b839512ca0e54020800d00fa007c109801725ea4a1200bc07b07fe021a006c017001a0e641cb801f003200bc4eb825504de09c408283852e4a3a1c3ba80a106222c545a380a727b20dbc29984588083000403f402f84265c4c73a8180802f0e5400b402b811a00ba00cc213095a00aca0340178426006424284ad00f2005c16480df1b72304c03c82132f42095479c8069008900be04891388033084c017917115561fec40087fd214a211c8828041012a090c03c95ff00320e9a04acbe525b2006404883a88083022c020808d848657fa020cc9b1a86111c020408b8426022c1218e751b5e3ee412a80ff1e5d022e0138c9b1a8608f407f8ce904aa33e200cc01917ca10fc0a04019842645c400c808b07e2112a045c0911ab90066a7c8d6f0992415a007c019001d020e03d917281030ccc4eb406b870a275a02ac203092e539c280889d090e2364348405193ae1ed401f808c804b042c012807d07fa0126043801e804b5a0403e4007811e0f8490e809307fe02043868039004a06f4003856b003e109c0c592c9024a598c035808a800f00940de80810e1a00fc003808f07fe487403d8051003e4b24092804d0046057c2269148804b023c03d921d011e0204386803b012600fc1ce96d70106508c1cd8055004a17c42f78b2d08e240b2012c0932dae116c289803907fe009404a809903d601b421290d10091026627881f70efa14a49de409583e213c49d9911700930494023805d00c60122041c111272220aa040c08f2332020c02b805107fe024c90e851301022dfc908916525ae056497940518bea01440d981a7253e144c0a797308117008cab6815e8107023c1ff801f25924c5c09295c8810344cc07c403f807e01ec03e403fa23a024c4eb803f00620e54386833b07fe007c01d92c9024a3cdc52a83df21ce2b9a01fd11d13ae00fc049801f011e0ffc96481251bf100fe90b801d243a117c222803f2ef6021468c407f87c2008200dca3f040a006a03dc50d0a0e01ce0298a2f144e54bc02e4047812a011a038c00713ad01060a0804080cf191ca369151213501861c389d680870dec4eb403d85e63d5c4eb4017802e3a9c0158fde806f024c01ac2f7054e275a004c0930bea0024080827313ad00ce137801e803b007442f89d7226651043bf976d2a7200cc08786bb1ead00cea19801daa96010c1c2976d28be04ac3b9801f034622a402182090066034c0fb89650a26422c0a797311065004e009800d2a9600cc104837d00865db408b88a9037a144c00f810f26920b2c069807f21162c72006c00d226200d410c85b906f611ac00e80d7019a0344064823906ce01ec3bc8277003d00760068219263a0dec1398291020e466423591310b7a16ec01a8013028e58b48e4876f003e18640c1917d029a144a006c0132b2a007403883e1005e01cc104817b00ce00dc03080010162027405480f72c62007c85c8081054211ac0a88b1d017602cc04f8a11007a0032040c0b10002275c052808b01e101860338073028e08240098071003a018419c870713ae007c0408177024a03c2030c0370a26004a01bc06700e6051c0bd8071003a026c00985070a1601844eb833b0d762fd401b8295003e1a1c0404061802601c4283806700e6051c104801d2b2a007c04096210156028c8458b1d00c205fc0694081803e026c00980a901ee020c2b84067802600740334073810200748cc800100e6004a040c01f01ae0434009801d01020014046808387360e7404c4081803e026c038801307c200141ff92c92b2a014c2a5952b004615d4079407d80020082038c013003a00c4033c00501190076009800506fa004caca802f06f6275c1ca801f06fe03ec0868399054e020413180a1084e007409e8078803b004caca833d00ea45c416082c901be3a9c74083ab0c46093c41f401392ca0e54009818702f60074afb807d12ca078c0f5810901a202e4009818702f60074afb896503c607ac08480598106275a00ec09b002605ec03e896503c607ac08480d103da007400f80670ef209dc02c8479210a11ac4eb805b0011016600981ed02f6078c0f5810901ae01f4068809b00ce1de41ae801f04ee45cc908846b13ae016453e40678026061c03e801d003e07b40bd80d712ca019c3319491014204bc5a28458803b0e744b2401392ca0e5403880b7013602ec00982d10d75004e03880b300f600740f381f1021204bc0509173084e02dc04d90e7002502ee27d826b06c101c6083801d021a02ecb1b8071286a0d8205dc05b072a02dc01b89d716160ccc00e80d7021a007c1cd81f702a202ec87383670eee))) (q (ReplayFast.packedGroup 5 0x28fc02987b12376554c0118a1e801b154c2c68f30800f0004003400b801a000c007801100122594b6f809300160e6c1ce80530f6246ec01192b3024a0ee403380c5143d0026008800d000600a4b6f809307fe0022008c021001f015c006c001072a001e00180ad00c6009a001c0030126072c1ca808100e20e74191800722e600948b8805d001a011c3ab956b0ea2499c29f8711001e004ca8782010021004e00e81248023014c3c5805d027202d2007c053147e006c01689fd1472013c57a923b00c605d4599909d211d0036a87800b8026003c39b8014800f000c1ca808f00e201ec1ff805d0092018c006400380060016041806480072594049800300c21d5c02f80070111000e000802107fe01b40248093004a014c023800500be42542ec91330ef6000c0358043073200440af804b0be2005c3b5801914f20454026805500ed0016000802107fe012403795c9000a0e5c1cc800b0066154453c40198032007a014c2a1007d008e2f2801e803b569400f4017830a007a002c0051d3d00560028eda8027001476c400f800a3ac2006c00519ad002e138801e8013012437f4005800a0a84004800d12c900160128015042600240028093006a00f40b893ad22e2085c3fe91050ff642940208015042600240028093006a00f40b88025005600261ca80090016275c19c83950012002c4eb801f002a0014012805b012e0ffc13992c9000e0074222804c80170a8401f8030801306341ca8005042601fc004802500b600e4011800513ae09cc00e802f001600546468016801750bc11f800e80130e741cd8395003e084c13782710016007400980088017007c138826f073a0e6c1ca8015000a084c012805b0c8207dc01b82a1001600a419d8085061e20946c34037812e00944eb833329c1005e0028213250a3bec74680171d825a744cf4015800a084c00a8037012600f201bc015000a084c022801d006d0116012801512ca109c10993ad001a0a840499171042e1fec3fe90a5220a01069f3808a801b275c01f800c802b00141ca8015003a0164018c00500b62efa00ac39b072a007c2138005004a00c41508339066601fc02d803904e600bc9089731210a005496496f2805f4eb410991712496085c00b8efb005e3b043ff8737106e0de41ba818b067a5f02018c025275a0e5400f8263084e001410989d7042a016c04b800b1d5600a41f09079074e08fc41f88431ce64294882826900620acc79f80ff200d00c60028f7302ae3c92017c0050426267c00b8e8d1df6223c7604023801600a411f8e72803348cc816400d800a084c119400b800a0b140054005804a006400682130046) (q (ReplayFast.packedGroup 1 0x14c0018001000e0e54b6f809300760024251800b24ce2952005c00b1461002600480070126000cb6f839b072a0e74000807d00162904aaf9267001a) (ReplayFast.packedGroup 0 0x40018083012d000e002800180ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36022 : (runProg 6 (evenMask 217) (s36022,get4 s36022 0) p36022).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 24] [30] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6485 := (m.poolC false [27, 53] [30] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [30] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h22 h42 h68 h76 h84 h86 h88 h96 h104 h106 h116 h118
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4285 u22 22) u42 42) u86 86) u106 106)
  have u81 := (R (R (R (R Z4286 u22 22) u42 42) u86 86) u106 106)
  have u33 := (R (R (R (R Z4287 u22 22) u42 42) u86 86) u106 106)
  have u97 := (R (R (R (R Z4288 u22 22) u42 42) u86 86) u106 106)
  have u12 := (R (R (R (R (R Z4945 u22 22) u42 42) u76 76) u86 86) u106 106)
  have u20 := (R (R (R (R (R Z5201 u22 22) u42 42) u84 84) u86 86) u106 106)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s36022 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3495,(R Z7725 u118 118),(R u1 Z3 1)⟩,⟨(R u15 (R u12 Z763 12) 15),(R (R Z5374 u22 22) u86 86),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R u116 Z1858 116),(R Z6467 u104 104),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z2678 116),Z7057,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R u65 Z227 65),Z3716,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1235,Z5753,Z1235,Z1235⟩,⟨Z2033,(R Z6684 u118 118),Z2033,Z2033⟩,⟨(R u49 Z2921 49),Z7190,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4760,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1355,(R (R Z5850 u42 42) u106 106),Z1355,Z1355⟩,⟨(R u12 Z2261 12),(R Z6792 u68 68),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3110,Z7349,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5108 u42 42) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1533,(R Z6143 u104 104),Z1533,Z1533⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6899 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3260 127),Z7596,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3559,(R (R Z7752 u104 104) u118 118),(R u1 Z37 1)⟩,⟨(R (R Z915 u81 81) u86 86),(R (R Z5394 u22 22) u86 86),(R (R Z915 u81 81) u86 86),(R (R Z915 u81 81) u86 86)⟩,⟨(R Z1920 u97 97),Z6512,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u49 Z2706 49),Z7106,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z277,Z3762,Z277,Z277⟩,⟨Z1288,Z5777,Z1288,Z1288⟩,⟨Z2049,(R Z6725 u68 68),Z2049,Z2049⟩,⟨Z2987,Z7232,Z2987,Z2987⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4806 u42 42) u106 106),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R Z1393 u95 95),(R Z5979 u68 68),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2319,(R (R Z6827 u68 68) u118 118),Z2319,Z2319⟩,⟨(R u127 Z3163 127),(R Z7397 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z697,Z5164,Z697,Z697⟩,⟨Z1712,Z6200,Z1712,Z1712⟩,⟨(R Z2501 u104 104),Z6960,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z7632 u118 118),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩,⟨⟨⟨Z88,Z3633,(R Z7802 u104 104),Z88⟩,⟨(R u20 Z978 20),(R (R Z5414 u22 22) u86 86),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1937,Z6556,Z1937,Z1937⟩,⟨(R Z2779 u22 22),Z7124,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u15 Z309 15),Z3828,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1304,Z5807,Z1304,Z1304⟩,⟨(R (R Z2130 u97 97) u106 106),(R Z6744 u68 68),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨(R Z3017 u106 106),Z7256,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z4869 u42 42) u106 106),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1453,(R Z6008 u68 68),Z1453,Z1453⟩,⟨Z2350,(R Z6844 u68 68),Z2350,Z2350⟩,⟨Z3209,(R Z7446 u104 104),Z3209,Z3209⟩⟩,⟨⟨Z717,(R (R Z5318 u22 22) u86 86),Z717,Z717⟩,⟨(R Z1787 u33 33),(R Z6287 u118 118),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u113 Z2531 113),(R Z6990 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3378,(R Z7658 u118 118),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3668,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R Z1075 u81 81),Z5563,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z1977,(R Z6623 u118 118),Z1977,Z1977⟩,⟨(R u127 Z2850 127),(R Z7157 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z354,Z3866,Z354,Z354⟩,⟨Z1326,Z5833,Z1326,Z1326⟩,⟨Z2229,(R Z6763 u68 68),Z2229,Z2229⟩,⟨Z3068,Z7295,Z3068,Z3068⟩⟩,⟨⟨(R u12 Z586 12),Z4890,(R u12 Z586 12),(R u12 Z586 12)⟩,⟨(R Z1494 u95 95),Z6064,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2378,(R Z6869 u68 68),Z2378,Z2378⟩,⟨(R u63 Z3238 63),(R Z7576 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5338 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1818,(R Z6423 u104 104),Z1818,Z1818⟩,⟨Z2594,(R Z7021 u104 104),Z2594,Z2594⟩,⟨Z3437,Z7688,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3514,(R Z7734 u104 104),(R u1 Z9 1)⟩,⟨(R u96 (R u79 Z787 79) 96),(R (R Z5379 u22 22) u86 86),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R Z1893 u33 33),Z6479,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u116 Z2685 116),Z7067,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R u65 Z238 65),Z3739,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1261 u17 17),(R (R Z5761 u42 42) u106 106),(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨Z2037,(R Z6696 u118 118),Z2037,Z2037⟩,⟨(R u113 Z2946 113),Z7215,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4784 u22 22) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1370,Z5863,Z1370,Z1370⟩,⟨Z2274,(R (R Z6811 u68 68) u104 104),Z2274,Z2274⟩,⟨(R u116 Z3114 116),(R Z7355 u104 104),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z669,Z5129,Z669,Z669⟩,⟨(R u96 Z1542 96),Z6156,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6907,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3267 63),Z7611,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,(R Z7761 u118 118),(R u1 Z41 1)⟩,⟨(R u20 Z926 20),(R (R (R (R Z5398 u22 22) u42 42) u86 86) u106 106),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1925,(R Z6525 u118 118),Z1925,Z1925⟩,⟨(R u113 Z2739 113),Z7110,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z288,Z3769,Z288,Z288⟩,⟨Z1292,(R (R Z5789 u42 42) u106 106),Z1292,Z1292⟩,⟨Z2053,(R Z6730 u68 68),Z2053,Z2053⟩,⟨Z2992,Z7237,Z2992,Z2992⟩⟩,⟨⟨(R Z484 u42 42),Z4822,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u20 Z1403 20),(R Z5985 u68 68),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2330,(R Z6831 u68 68),Z2330,Z2330⟩,⟨Z3175,(R Z7416 u104 104),Z3175,Z3175⟩⟩,⟨⟨Z705,(R (R Z5172 u42 42) u106 106),Z705,Z705⟩,⟨(R (R Z1736 u33 33) u42 42),Z6216,(R (R Z1736 u33 33) u42 42),(R (R Z1736 u33 33) u42 42)⟩,⟨(R Z2505 u104 104),Z6966,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3320,(R Z7641 u118 118),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3641,(R Z7818 u104 104),(R u1 Z92 1)⟩,⟨(R (R (R u20 Z996 20) u24 24) u52 52),Z5484,(R (R (R u20 Z996 20) u24 24) u52 52),(R (R (R u20 Z996 20) u24 24) u52 52)⟩,⟨Z1941,Z6571,Z1941,Z1941⟩,⟨(R u63 Z2815 63),(R Z7130 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3832,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1308,Z5813,Z1308,Z1308⟩,⟨(R Z2135 u97 97),(R Z6749 u68 68),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u63 Z3025 63),Z7267,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4876 u42 42) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1470,(R Z6015 u68 68),Z1470,Z1470⟩,⟨Z2357,(R Z6851 u68 68),Z2357,Z2357⟩,⟨Z3216,Z7467,Z3216,Z3216⟩⟩,⟨⟨Z721,(R (R Z5325 u22 22) u86 86),Z721,Z721⟩,⟨Z1796,Z6315,Z1796,Z1796⟩,⟨(R u49 Z2546 49),Z6995,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3394,(R Z7665 u118 118),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z3688,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u88 Z1156 88),(R (R Z5568 u42 42) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2001,(R Z6635 u104 104),Z2001,Z2001⟩,⟨Z2862,Z7166,Z2862,Z2862⟩⟩,⟨⟨Z368,Z3875,Z368,Z368⟩,⟨Z1330,(R (R Z5838 u42 42) u106 106),Z1330,Z1330⟩,⟨Z2236,(R Z6769 u68 68),Z2236,Z2236⟩,⟨Z3084,Z7322,Z3084,Z3084⟩⟩,⟨⟨(R u12 Z590 12),Z4900,(R u12 Z590 12),(R u12 Z590 12)⟩,⟨Z1500,Z6084,Z1500,Z1500⟩,⟨Z2388,(R Z6877 u68 68),Z2388,Z2388⟩,⟨(R u63 Z3244 63),Z7580,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R (R Z5345 u22 22) u42 42) u86 86) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1823,Z6432,Z1823,Z1823⟩,⟨(R u49 Z2609 49),(R Z7032 u118 118),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3455,Z7693,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3522,(R Z7741 u104 104),(R u65 Z20 65)⟩,⟨(R u96 (R u79 Z794 79) 96),(R (R (R (R Z5383 u22 22) u42 42) u86 86) u106 106),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1899,(R Z6488 u118 118),Z1899,Z1899⟩,⟨(R u116 (R Z2695 u84 84) 116),Z7081,(R u116 (R Z2695 u84 84) 116),(R u116 (R Z2695 u84 84) 116)⟩⟩,⟨⟨Z262,Z3746,Z262,Z262⟩,⟨Z1267,(R (R Z5768 u42 42) u106 106),Z1267,Z1267⟩,⟨Z2041,(R Z6713 u68 68),Z2041,Z2041⟩,⟨(R u113 Z2955 113),Z7222,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4789 u22 22) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1381,Z5870,Z1381,Z1381⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6818 u68 68),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3124,(R Z7370 u104 104),Z3124,Z3124⟩⟩,⟨⟨Z688,Z5153,Z688,Z688⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6167,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2465,Z6920,Z2465,Z2465⟩,⟨(R u127 Z3291 127),(R Z7617 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3593,(R Z7777 u104 104),(R u1 Z45 1)⟩,⟨Z961,(R (R (R (R Z5402 u22 22) u42 42) u86 86) u106 106),Z961,Z961⟩,⟨Z1929,Z6536,Z1929,Z1929⟩,⟨(R Z2750 u118 118),(R Z7116 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R Z296 u86 86),Z3789,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1296,(R (R Z5796 u42 42) u106 106),Z1296,Z1296⟩,⟨(R (R Z2104 u33 33) u42 42),(R Z6735 u68 68),(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,⟨Z3004,Z7243,Z3004,Z3004⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4831 u42 42) u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u20 (R u12 Z1414 12) 20),(R Z5992 u68 68),(R u20 (R u12 Z1414 12) 20),(R u20 (R u12 Z1414 12) 20)⟩,⟨Z2340,(R Z6835 u68 68),Z2340,Z2340⟩,⟨Z3188,Z7426,Z3188,Z3188⟩⟩,⟨⟨Z709,(R (R Z5177 u42 42) u106 106),Z709,Z709⟩,⟨(R (R Z1760 u97 97) u106 106),Z6231,(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,⟨(R u49 Z2514 49),Z6973,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3324,(R Z7645 u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3647,(R Z7826 u104 104),(R u65 Z126 65)⟩,⟨(R (R Z1046 u17 17) u22 22),Z5543,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z1955,Z6584,Z1955,Z1955⟩,⟨(R u63 Z2826 63),(R Z7138 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3848,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1318,(R (R Z5820 u42 42) u106 106),Z1318,Z1318⟩,⟨Z2212,(R Z6754 u68 68),Z2212,Z2212⟩,⟨(R u127 Z3049 127),(R (R Z7276 u104 104) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4882,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1480,(R Z6025 u68 68),Z1480,Z1480⟩,⟨Z2364,(R Z6858 u68 68),Z2364,Z2364⟩,⟨(R Z3225 u118 118),(R Z7473 u104 104),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5330 u22 22) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1800,Z6404,Z1800,Z1800⟩,⟨(R u49 Z2550 49),Z7000,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3412,(R (R Z7671 u104 104) u118 118),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3692,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1162 88),Z5581,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2019,(R (R Z6647 u104 104) u118 118),Z2019,Z2019⟩,⟨(R (R Z2884 u24 24) u52 52),Z7176,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨(R Z377 u24 24),Z3880,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1334,(R (R Z5842 u42 42) u106 106),Z1334,Z1334⟩,⟨Z2241,(R (R Z6777 u68 68) u118 118),Z2241,Z2241⟩,⟨(R Z3096 u52 52),Z7333,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5078 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1519,Z6099,Z1519,Z1519⟩,⟨(R Z2395 u106 106),Z6884,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u127 Z3249 127),Z7584,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5350 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1831,(R Z6444 u118 118),Z1831,Z1831⟩,⟨(R u116 (R u113 Z2622 113) 116),Z7041,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3462,Z7704,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3542,Z7747,(R u65 Z28 65)⟩,⟨(R (R (R Z911 u81 81) u84 84) u86 86),(R (R Z5388 u22 22) u86 86),(R (R (R Z911 u81 81) u84 84) u86 86),(R (R (R Z911 u81 81) u84 84) u86 86)⟩,⟨Z1911,Z6493,Z1911,Z1911⟩,⟨(R u116 (R Z2699 u84 84) 116),Z7099,(R u116 (R Z2699 u84 84) 116),(R u116 (R Z2699 u84 84) 116)⟩⟩,⟨⟨(R Z271 u22 22),Z3758,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R Z1283 u81 81),(R (R Z5772 u42 42) u106 106),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2045,(R Z6720 u68 68),Z2045,Z2045⟩,⟨Z2965,Z7228,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4795 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1388 u95 95),(R Z5960 u68 68),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z6822 u68 68) u104 104),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u127 Z3152 127),(R (R Z7381 u104 104) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z692,Z5160,Z692,Z692⟩,⟨(R u96 (R u88 Z1647 88) 96),Z6188,(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨Z2478,Z6927,Z2478,Z2478⟩,⟨(R u127 Z3295 127),(R Z7625 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3603,(R Z7796 u118 118),(R u65 Z69 65)⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z5410 u22 22) u86 86),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z1933,Z6547,Z1933,Z1933⟩,⟨(R Z2775 u22 22),Z7120,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z300,Z3816,Z300,Z300⟩,⟨Z1300,(R (R Z5800 u42 42) u106 106),Z1300,Z1300⟩,⟨(R Z2109 u33 33),(R Z6739 u68 68),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨Z3013,Z7249,Z3013,Z3013⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4864,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u96 Z1433 96),(R Z6000 u68 68),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2344,(R Z6840 u68 68),Z2344,Z2344⟩,⟨Z3196,Z7433,Z3196,Z3196⟩⟩,⟨⟨Z713,Z5187,Z713,Z713⟩,⟨Z1765,Z6252,Z1765,Z1765⟩,⟨(R u113 Z2525 113),Z6981,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3345,(R Z7650 u118 118),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3661,Z7833,(R u65 Z130 65)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z5552 u42 42) u106 106),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6603 u104 104),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u127 Z2841 127),Z7151,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3860,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1322,Z5824,Z1322,Z1322⟩,⟨Z2219,(R Z6758 u68 68),Z2219,Z2219⟩,⟨(R u127 Z3057 127),(R Z7285 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4886 u42 42) u106 106),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1490,Z6049,Z1490,Z1490⟩,⟨Z2372,(R (R Z6864 u68 68) u104 104),Z2372,Z2372⟩,⟨(R Z3229 u118 118),Z7568,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5334 u22 22) u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1813 u97 97),Z6411,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u116 (R u113 Z2571 113) 116),Z7015,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3432,Z7681,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3701,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R (R Z5636 u42 42) u106 106),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R Z2028 u104 104),Z6660,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2912,Z7183,Z2912,Z2912⟩⟩,⟨⟨(R u88 Z393 88),Z3884,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1339,(R (R Z5846 u42 42) u106 106),Z1339,Z1339⟩,⟨(R u12 Z2251 12),(R Z6783 u68 68),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u116 Z3105 116),Z7342,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5086 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1526 u22 22) u32 32),Z6125,(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨(R Z2399 u106 106),Z6891,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3254 127),Z7589,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z758,(R (R (R (R Z5356 u22 22) u42 42) u86 86) u106 106),Z758,Z758⟩,⟨(R Z1844 u52 52),Z6456,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u113 Z2633 113),Z7048,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3467,(R Z7714 u104 104),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3496,Z7726,(R u1 Z4 1)⟩,⟨(R u15 (R u12 Z765 12) 15),(R (R (R (R Z5375 u22 22) u42 42) u86 86) u106 106),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z6468 u104 104),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u116 Z2679 116),(R Z7061 u104 104),(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R u65 Z232 65),Z3729,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1241,(R (R Z5754 u42 42) u106 106),Z1241,Z1241⟩,⟨Z2034,Z6687,Z2034,Z2034⟩,⟨(R u49 Z2932 49),Z7194,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4761 u42 42) u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1364,Z5853,Z1364,Z1364⟩,⟨(R u12 Z2262 12),(R Z6806 u68 68),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u116 Z3111 116),(R Z7351 u118 118),(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨(R u79 Z658 79),Z5114,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1536,Z6148,Z1536,Z1536⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6900,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7598 u104 104),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3560,(R Z7753 u104 104),(R u1 Z38 1)⟩,⟨Z917,(R (R Z5395 u22 22) u86 86),Z917,Z917⟩,⟨(R Z1922 u97 97),Z6516,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u49 Z2707 49),Z7107,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z282,Z3763,Z282,Z282⟩,⟨Z1289,Z5779,Z1289,Z1289⟩,⟨Z2050,(R Z6726 u68 68),Z2050,Z2050⟩,⟨(R Z2989 u42 42),Z7233,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z465,Z4816,Z465,Z465⟩,⟨Z1394,(R Z5980 u68 68),Z1394,Z1394⟩,⟨Z2326,(R Z6828 u68 68),Z2326,Z2326⟩,⟨(R u127 Z3164 127),Z7411,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z702,(R (R Z5165 u42 42) u106 106),Z702,Z702⟩,⟨(R (R Z1733 u33 33) u42 42),(R Z6205 u104 104),(R (R Z1733 u33 33) u42 42),(R (R Z1733 u33 33) u42 42)⟩,⟨(R Z2502 u104 104),Z6961,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7636 u104 104),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3635,Z7808,(R u1 Z89 1)⟩,⟨(R u20 Z984 20),(R (R Z5415 u22 22) u86 86),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1938,(R Z6563 u118 118),Z1938,Z1938⟩,⟨(R u63 Z2808 63),(R Z7126 u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z315 15),Z3829,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1305,Z5810,Z1305,Z1305⟩,⟨(R (R Z2131 u97 97) u106 106),(R (R Z6746 u68 68) u118 118),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨Z3018,(R Z7258 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z530 15),Z4872,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1456,(R Z6009 u68 68),Z1456,Z1456⟩,⟨Z2351,(R (R Z6846 u68 68) u118 118),Z2351,Z2351⟩,⟨Z3210,Z7448,Z3210,Z3210⟩⟩,⟨⟨Z718,(R (R Z5319 u22 22) u86 86),Z718,Z718⟩,⟨(R Z1788 u33 33),Z6291,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u113 Z2534 113),Z6991,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3380,Z7659,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z3670,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1129,Z5565,Z1129,Z1129⟩,⟨Z1978,(R Z6624 u118 118),Z1978,Z1978⟩,⟨(R u127 Z2852 127),Z7162,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z357,Z3868,Z357,Z357⟩,⟨Z1327,Z5834,Z1327,Z1327⟩,⟨Z2230,(R Z6766 u68 68),Z2230,Z2230⟩,⟨Z3071,Z7297,Z3071,Z3071⟩⟩,⟨⟨(R u12 Z587 12),Z4894,(R u12 Z587 12),(R u12 Z587 12)⟩,⟨(R Z1495 u95 95),Z6067,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2382,(R (R Z6872 u68 68) u118 118),Z2382,Z2382⟩,⟨(R u63 Z3239 63),Z7577,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5339 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1819,(R Z6424 u104 104),Z1819,Z1819⟩,⟨(R u49 Z2606 49),Z7027,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3451,Z7689,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3515,Z7736,(R u1 Z12 1)⟩,⟨(R u79 Z788 79),(R (R Z5380 u22 22) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1894 u33 33),Z6480,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u116 Z2687 116),Z7070,(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨(R u65 Z239 65),Z3742,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1262,Z5763,Z1262,Z1262⟩,⟨Z2038,Z6699,Z2038,Z2038⟩,⟨(R u113 Z2947 113),Z7216,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4785 u22 22) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1371,Z5864,Z1371,Z1371⟩,⟨Z2276,(R Z6813 u68 68),Z2276,Z2276⟩,⟨(R u116 Z3115 116),(R Z7360 u118 118),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z671,Z5149,Z671,Z671⟩,⟨Z1545,(R Z6161 u118 118),Z1545,Z1545⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6909,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3269 63),(R Z7613 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3578,Z7762,(R u1 Z42 1)⟩,⟨Z936,(R (R (R (R Z5399 u22 22) u42 42) u86 86) u106 106),Z936,Z936⟩,⟨Z1926,(R Z6527 u118 118),Z1926,Z1926⟩,⟨(R u113 Z2743 113),(R Z7111 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z291,Z3771,Z291,Z291⟩,⟨Z1293,Z5792,Z1293,Z1293⟩,⟨Z2054,(R Z6731 u68 68),Z2054,Z2054⟩,⟨Z2995,Z7238,Z2995,Z2995⟩⟩,⟨⟨Z491,Z4823,Z491,Z491⟩,⟨(R u12 Z1404 12),(R Z5987 u68 68),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2331,(R (R Z6832 u68 68) u104 104),Z2331,Z2331⟩,⟨Z3177,Z7418,Z3177,Z3177⟩⟩,⟨⟨Z706,(R (R Z5173 u42 42) u106 106),Z706,Z706⟩,⟨(R (R Z1737 u33 33) u42 42),Z6219,(R (R Z1737 u33 33) u42 42),(R (R Z1737 u33 33) u42 42)⟩,⟨(R u49 Z2509 49),(R Z6969 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3321,Z7642,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3642,(R Z7819 u104 104),(R u1 Z101 1)⟩,⟨Z1023,Z5511,Z1023,Z1023⟩,⟨Z1942,(R Z6575 u104 104),Z1942,Z1942⟩,⟨(R u63 Z2820 63),Z7132,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3842,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1315,(R (R Z5817 u42 42) u106 106),Z1315,Z1315⟩,⟨Z2189,(R Z6751 u68 68),Z2189,Z2189⟩,⟨(R u63 Z3036 63),(R Z7272 u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4879,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1471,(R Z6016 u68 68),Z1471,Z1471⟩,⟨Z2358,(R (R Z6854 u68 68) u118 118),Z2358,Z2358⟩,⟨Z3219,(R Z7469 u104 104),Z3219,Z3219⟩⟩,⟨⟨Z722,(R (R Z5326 u22 22) u86 86),Z722,Z722⟩,⟨Z1797,(R Z6323 u104 104),Z1797,Z1797⟩,⟨(R u49 Z2547 49),Z6996,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3395,(R Z7667 u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z194,Z3689,Z194,Z194⟩,⟨(R u88 Z1158 88),(R (R Z5569 u42 42) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2002,(R Z6636 u104 104),Z2002,Z2002⟩,⟨Z2873,(R Z7168 u118 118),Z2873,Z2873⟩⟩,⟨⟨(R Z374 u24 24),Z3876,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1331,(R (R Z5839 u42 42) u106 106),Z1331,Z1331⟩,⟨Z2237,(R (R Z6772 u68 68) u104 104),Z2237,Z2237⟩,⟨Z3087,(R Z7325 u104 104),Z3087,Z3087⟩⟩,⟨⟨(R u12 Z591 12),Z4901,(R u12 Z591 12),(R u12 Z591 12)⟩,⟨Z1506,Z6088,Z1506,Z1506⟩,⟨Z2389,(R (R Z6879 u68 68) u118 118),Z2389,Z2389⟩,⟨(R u63 Z3245 63),(R Z7581 u104 104),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5346 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1825,Z6436,Z1825,Z1825⟩,⟨(R u49 Z2610 49),(R Z7036 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3456,(R Z7695 u118 118),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3524,Z7743,(R u65 Z21 65)⟩,⟨Z864,(R (R Z5384 u22 22) u86 86),Z864,Z864⟩,⟨Z1900,Z6489,Z1900,Z1900⟩,⟨(R u116 (R Z2696 u84 84) 116),Z7095,(R u116 (R Z2696 u84 84) 116),(R u116 (R Z2696 u84 84) 116)⟩⟩,⟨⟨(R Z268 u22 22),Z3747,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1268,(R (R Z5769 u42 42) u106 106),Z1268,Z1268⟩,⟨Z2042,(R Z6714 u68 68),Z2042,Z2042⟩,⟨(R u113 Z2956 113),Z7223,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4790 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1382,Z5938,Z1382,Z1382⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z6819 u68 68),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u63 Z3127 63),(R Z7375 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z689,Z5155,Z689,Z689⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6168,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2468,Z6922,Z2468,Z2468⟩,⟨(R u127 Z3292 127),(R Z7621 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3595,(R (R Z7780 u104 104) u118 118),(R u65 Z66 65)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z5403 u22 22) u86 86),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1930,Z6539,Z1930,Z1930⟩,⟨Z2756,Z7117,Z2756,Z2756⟩⟩,⟨⟨(R Z297 u86 86),Z3810,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1297,(R (R Z5797 u42 42) u106 106),Z1297,Z1297⟩,⟨(R (R Z2105 u33 33) u42 42),(R Z6736 u68 68),(R (R Z2105 u33 33) u42 42),(R (R Z2105 u33 33) u42 42)⟩,⟨Z3006,Z7244,Z3006,Z3006⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4859,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u96 Z1421 96),(R Z5995 u68 68),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2341,(R (R Z6837 u68 68) u118 118),Z2341,Z2341⟩,⟨Z3190,(R Z7427 u104 104),Z3190,Z3190⟩⟩,⟨⟨Z710,Z5179,Z710,Z710⟩,⟨(R Z1761 u97 97),Z6232,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2515 49),(R Z6975 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3325,Z7646,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3649,(R (R Z7828 u104 104) u118 118),(R u65 Z127 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R Z5544 u42 42) u106 106),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z1957,Z6587,Z1957,Z1957⟩,⟨(R u127 Z2834 127),(R Z7143 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3849,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1319,(R (R Z5821 u42 42) u106 106),Z1319,Z1319⟩,⟨Z2214,(R Z6755 u68 68),Z2214,Z2214⟩,⟨(R u127 Z3050 127),(R Z7277 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4883 u42 42) u106 106),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1481,(R Z6027 u68 68),Z1481,Z1481⟩,⟨Z2368,(R (R Z6861 u68 68) u118 118),Z2368,Z2368⟩,⟨Z3226,Z7479,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5331 u22 22) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1808,Z6405,Z1808,Z1808⟩,⟨(R u49 Z2551 49),(R Z7009 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3417,(R Z7672 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3696,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1171,(R (R Z5625 u42 42) u106 106),Z1171,Z1171⟩,⟨(R Z2024 u104 104),(R (R Z6648 u104 104) u118 118),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2885 u24 24) u52 52),Z7177,(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨(R Z378 u24 24),Z3881,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1336,(R (R Z5843 u42 42) u106 106),Z1336,Z1336⟩,⟨Z2242,(R Z6778 u68 68),Z2242,Z2242⟩,⟨(R Z3097 u52 52),(R Z7336 u104 104),(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R (R Z5081 u22 22) u42 42) u86 86) u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1521 u22 22) u32 32),Z6104,(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨(R Z2396 u106 106),Z6888,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3250 127),(R Z7586 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5351 u22 22) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1833,Z6448,Z1833,Z1833⟩,⟨(R u116 (R u113 Z2623 113) 116),Z7042,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3463,Z7707,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3543,(R Z7748 u104 104),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R (R Z912 u81 81) u84 84) u86 86),(R (R Z5389 u22 22) u86 86),(R (R (R Z912 u81 81) u84 84) u86 86),(R (R (R Z912 u81 81) u84 84) u86 86)⟩,⟨Z1912,Z6495,Z1912,Z1912⟩,⟨Z2700,(R Z7100 u104 104),Z2700,Z2700⟩⟩,⟨⟨(R Z272 u22 22),Z3759,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1285 u81 81),(R (R Z5773 u42 42) u106 106),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2046,(R Z6721 u68 68),Z2046,Z2046⟩,⟨Z2966,Z7229,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4796 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1389 u95 95),(R Z5963 u68 68),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2295,(R Z6823 u68 68),Z2295,Z2295⟩,⟨(R u127 Z3153 127),(R Z7382 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z693,Z5161,Z693,Z693⟩,⟨(R u96 (R u88 Z1649 88) 96),Z6192,(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨Z2479,(R Z6930 u118 118),Z2479,Z2479⟩,⟨(R u127 Z3296 127),Z7626,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,(R Z7798 u104 104),(R u65 Z70 65)⟩,⟨(R Z969 u81 81),(R (R Z5411 u22 22) u86 86),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1934,Z6551,Z1934,Z1934⟩,⟨(R Z2776 u22 22),(R Z7121 u104 104),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u15 Z302 15),Z3817,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1301,(R (R Z5801 u42 42) u106 106),Z1301,Z1301⟩,⟨Z2121,(R Z6740 u68 68),Z2121,Z2121⟩,⟨(R Z3014 u106 106),(R Z7250 u104 104),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z512,Z4865,Z512,Z512⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z6003 u68 68) u104 104),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2345,(R (R Z6841 u68 68) u104 104),Z2345,Z2345⟩,⟨Z3197,Z7434,Z3197,Z3197⟩⟩,⟨⟨Z714,Z5189,Z714,Z714⟩,⟨Z1770,Z6255,Z1770,Z1770⟩,⟨(R u113 Z2526 113),Z6982,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3372,Z7651,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3663,(R Z7844 u118 118),(R Z139 u68 68)⟩,⟨(R (R Z1071 u81 81) u86 86),Z5558,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z6604 u104 104),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u127 Z2846 127),(R Z7153 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3861,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1323,Z5828,Z1323,Z1323⟩,⟨Z2223,(R Z6759 u68 68),Z2223,Z2223⟩,⟨(R u127 Z3061 127),Z7286,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4887 u42 42) u106 106),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1491,Z6052,Z1491,Z1491⟩,⟨(R Z2374 u42 42),(R (R Z6865 u68 68) u104 104),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R u63 Z3233 63),(R Z7571 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5335 u22 22) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1814 u97 97),Z6415,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u113 Z2575 113),(R Z7017 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3433,(R Z7683 u118 118),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3703,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 (R u88 Z1217 88) 96),Z5643,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2029,(R Z6667 u118 118),Z2029,Z2029⟩,⟨(R u49 Z2914 49),Z7184,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3885,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1340,(R (R Z5847 u42 42) u106 106),Z1340,Z1340⟩,⟨(R u12 Z2252 12),(R (R Z6786 u68 68) u104 104),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u116 Z3106 116),Z7343,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5087 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u96 Z1527 96),Z6127,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2400 u106 106),Z6893,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u127 Z3255 127),(R Z7590 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R (R Z5359 u22 22) u86 86),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z1846,Z6460,Z1846,Z1846⟩,⟨(R u113 Z2634 113),(R Z7051 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3488,(R (R Z7716 u104 104) u118 118),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3510,Z7729,(R u1 Z5 1)⟩,⟨(R u15 Z767 15),(R (R Z5377 u22 22) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1871,Z6472,Z1871,Z1871⟩,⟨(R u116 Z2681 116),Z7063,(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨(R u65 Z233 65),Z3735,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1259 u17 17),Z5757,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2035,Z6688,Z2035,Z2035⟩,⟨(R u113 Z2940 113),(R Z7195 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4764,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1366,Z5857,Z1366,Z1366⟩,⟨(R Z2263 u42 42),(R Z6807 u68 68),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u116 Z3112 116),Z7352,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u79 Z659 79),Z5117,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u96 Z1538 96),Z6151,(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6905,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3265 63),(R Z7603 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3561,Z7754,(R u1 Z39 1)⟩,⟨(R u20 Z922 20),(R (R Z5396 u22 22) u86 86),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1923 u97 97),Z6519,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u49 Z2719 49),Z7108,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z284,Z3764,Z284,Z284⟩,⟨Z1290,Z5783,Z1290,Z1290⟩,⟨Z2051,(R Z6727 u68 68),Z2051,Z2051⟩,⟨(R Z2990 u42 42),Z7234,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u12 Z470 12),Z4818,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u12 Z1397 12),(R Z5981 u68 68),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2327,(R Z6829 u68 68),Z2327,Z2327⟩,⟨(R u127 Z3165 127),Z7412,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z703,Z5168,Z703,Z703⟩,⟨(R (R Z1734 u33 33) u42 42),(R Z6207 u104 104),(R (R Z1734 u33 33) u42 42),(R (R Z1734 u33 33) u42 42)⟩,⟨Z2503,Z6962,Z2503,Z2503⟩,⟨Z3317,Z7638,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3637,(R Z7813 u118 118),(R u1 Z90 1)⟩,⟨(R (R (R u20 Z992 20) u24 24) u52 52),(R (R Z5417 u22 22) u86 86),(R (R (R u20 Z992 20) u24 24) u52 52),(R (R (R u20 Z992 20) u24 24) u52 52)⟩,⟨Z1939,(R Z6564 u118 118),Z1939,Z1939⟩,⟨(R u63 Z2811 63),Z7127,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z317 15),Z3830,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1306,Z5811,Z1306,Z1306⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z6747 u68 68),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R u63 Z3023 63),Z7260,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4873,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1464,(R Z6011 u68 68),Z1464,Z1464⟩,⟨Z2352,(R Z6847 u68 68),Z2352,Z2352⟩,⟨Z3213,(R Z7451 u118 118),Z3213,Z3213⟩⟩,⟨⟨Z719,(R (R (R (R Z5320 u22 22) u42 42) u86 86) u106 106),Z719,Z719⟩,⟨(R Z1789 u33 33),Z6292,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z6993,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨Z3392,(R Z7660 u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3680,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R Z1153 u24 24),(R (R Z5566 u42 42) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1983,Z6627,Z1983,Z1983⟩,⟨Z2855,Z7163,Z2855,Z2855⟩⟩,⟨⟨Z364,Z3873,Z364,Z364⟩,⟨Z1328,Z5835,Z1328,Z1328⟩,⟨Z2231,(R Z6767 u68 68),Z2231,Z2231⟩,⟨Z3074,(R Z7300 u104 104),Z3074,Z3074⟩⟩,⟨⟨(R u12 Z588 12),Z4898,(R u12 Z588 12),(R u12 Z588 12)⟩,⟨(R Z1496 u95 95),(R Z6075 u104 104),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2383,(R Z6874 u68 68),Z2383,Z2383⟩,⟨(R u63 Z3241 63),Z7578,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5342 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1820,Z6428,Z1820,Z1820⟩,⟨(R u49 Z2607 49),(R Z7029 u118 118),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3452,(R Z7690 u104 104),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3517,(R Z7739 u118 118),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u96 (R u79 Z792 79) 96),(R (R Z5381 u22 22) u86 86),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R Z1896 u33 33),(R Z6485 u118 118),(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R u116 Z2690 116),Z7071,(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨Z247,Z3743,Z247,Z247⟩,⟨Z1264,Z5764,Z1264,Z1264⟩,⟨Z2039,Z6700,Z2039,Z2039⟩,⟨(R u113 Z2952 113),Z7217,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4786 u22 22) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1375,Z5865,Z1375,Z1375⟩,⟨Z2285,(R (R Z6816 u68 68) u118 118),Z2285,Z2285⟩,⟨(R u116 Z3117 116),Z7361,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z676,(R (R Z5150 u42 42) u106 106),Z676,Z676⟩,⟨(R Z1551 u86 86),(R Z6163 u118 118),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6910 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3270 63),(R Z7614 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3589,(R Z7764 u118 118),(R u1 Z43 1)⟩,⟨Z937,(R (R (R (R Z5400 u22 22) u42 42) u86 86) u106 106),Z937,Z937⟩,⟨Z1927,Z6532,Z1927,Z1927⟩,⟨(R u113 Z2744 113),Z7113,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3773,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1294,Z5793,Z1294,Z1294⟩,⟨Z2056,(R Z6732 u68 68),Z2056,Z2056⟩,⟨Z2998,Z7240,Z2998,Z2998⟩⟩,⟨⟨Z502,Z4825,Z502,Z502⟩,⟨(R u20 (R u12 Z1408 12) 20),(R Z5988 u68 68),(R u20 (R u12 Z1408 12) 20),(R u20 (R u12 Z1408 12) 20)⟩,⟨Z2338,(R Z6833 u68 68),Z2338,Z2338⟩,⟨Z3182,Z7422,Z3182,Z3182⟩⟩,⟨⟨Z707,(R (R Z5174 u42 42) u106 106),Z707,Z707⟩,⟨Z1751,Z6220,Z1751,Z1751⟩,⟨(R u49 Z2510 49),Z6970,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3322,Z7643,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3644,(R Z7823 u104 104),(R u1 Z104 1)⟩,⟨Z1038,(R (R Z5514 u42 42) u106 106),Z1038,Z1038⟩,⟨Z1943,Z6579,Z1943,Z1943⟩,⟨(R u63 Z2823 63),(R Z7135 u118 118),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3845,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1316,(R (R Z5818 u42 42) u106 106),Z1316,Z1316⟩,⟨Z2191,(R Z6752 u68 68),Z2191,Z2191⟩,⟨(R u63 Z3037 63),(R Z7273 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4880,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1478,(R (R Z6023 u68 68) u118 118),Z1478,Z1478⟩,⟨Z2362,(R Z6855 u68 68),Z2362,Z2362⟩,⟨Z3222,(R Z7470 u104 104),Z3222,Z3222⟩⟩,⟨⟨Z723,(R (R Z5327 u22 22) u86 86),Z723,Z723⟩,⟨Z1798,Z6336,Z1798,Z1798⟩,⟨(R u49 Z2548 49),Z6997,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3397,(R Z7668 u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3690,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1159 88),(R (R Z5571 u42 42) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2015,(R Z6639 u104 104),Z2015,Z2015⟩,⟨(R (R Z2881 u24 24) u52 52),Z7169,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨Z375,Z3878,Z375,Z375⟩,⟨Z1332,(R (R Z5840 u42 42) u106 106),Z1332,Z1332⟩,⟨Z2238,(R Z6774 u68 68),Z2238,Z2238⟩,⟨Z3094,Z7331,Z3094,Z3094⟩⟩,⟨⟨Z618,Z4902,Z618,Z618⟩,⟨Z1507,(R Z6095 u118 118),Z1507,Z1507⟩,⟨Z2390,(R Z6880 u68 68),Z2390,Z2390⟩,⟨(R u63 Z3247 63),Z7582,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5347 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1827,(R Z6441 u118 118),Z1827,Z1827⟩,⟨(R Z2619 u52 52),Z7037,(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3458,Z7696,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3525,Z7744,(R u65 Z24 65)⟩,⟨(R u20 Z879 20),(R (R Z5386 u22 22) u86 86),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1901,Z6491,Z1901,Z1901⟩,⟨(R u116 (R Z2697 u84 84) 116),Z7096,(R u116 (R Z2697 u84 84) 116),(R u116 (R Z2697 u84 84) 116)⟩⟩,⟨⟨Z269,Z3749,Z269,Z269⟩,⟨Z1273,(R (R Z5770 u42 42) u106 106),Z1273,Z1273⟩,⟨Z2043,(R Z6718 u68 68),Z2043,Z2043⟩,⟨(R u113 Z2958 113),Z7226,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4791 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1383,(R Z5956 u68 68),Z1383,Z1383⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6820 u68 68),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u63 Z3128 63),(R Z7377 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z690,Z5156,Z690,Z690⟩,⟨(R u96 (R u88 Z1643 88) 96),Z6172,(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨Z2476,Z6924,Z2476,Z2476⟩,⟨(R u127 Z3293 127),Z7622,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3598,(R Z7781 u104 104),(R u65 Z67 65)⟩,⟨(R (R Z965 u81 81) u84 84),(R (R Z5404 u22 22) u86 86),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z1931,(R Z6541 u104 104),Z1931,Z1931⟩,⟨Z2767,Z7118,Z2767,Z2767⟩⟩,⟨⟨(R Z298 u86 86),Z3813,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1298,(R (R Z5798 u42 42) u106 106),Z1298,Z1298⟩,⟨(R (R Z2107 u33 33) u42 42),(R Z6737 u68 68),(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,⟨Z3009,Z7247,Z3009,Z3009⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4860,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1424,(R Z5996 u68 68),Z1424,Z1424⟩,⟨Z2342,(R Z6838 u68 68),Z2342,Z2342⟩,⟨Z3194,Z7428,Z3194,Z3194⟩⟩,⟨⟨Z711,Z5183,Z711,Z711⟩,⟨(R (R Z1762 u97 97) u106 106),Z6244,(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨(R u49 Z2518 49),Z6977,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3326,Z7647,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3651,(R Z7829 u104 104),(R u65 Z128 65)⟩,⟨Z1063,Z5547,Z1063,Z1063⟩,⟨Z1959,Z6588,Z1959,Z1959⟩,⟨(R u127 Z2837 127),Z7144,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3854,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1320,(R (R Z5822 u42 42) u106 106),Z1320,Z1320⟩,⟨Z2217,(R Z6756 u68 68),Z2217,Z2217⟩,⟨(R u127 Z3051 127),Z7278,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4884 u42 42) u106 106),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1482,(R Z6028 u68 68),Z1482,Z1482⟩,⟨(R Z2369 u42 42),(R Z6862 u68 68),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R Z3227 u118 118),(R Z7488 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5332 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1809,Z6407,Z1809,Z1809⟩,⟨(R u116 (R u113 Z2569 113) 116),Z7012,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3418,Z7673,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3697,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1174,(R (R Z5633 u42 42) u106 106),Z1174,Z1174⟩,⟨(R Z2025 u104 104),(R Z6651 u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u116 (R u88 Z2892 88) 116),Z7178,(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨(R Z379 u24 24),Z3882,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1337,(R (R Z5844 u42 42) u106 106),Z1337,Z1337⟩,⟨Z2248,(R Z6781 u68 68),Z2248,Z2248⟩,⟨(R u116 Z3099 116),Z7338,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5083 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1522 u22 22) u32 32),Z6120,(R (R Z1522 u22 22) u32 32),(R (R Z1522 u22 22) u32 32)⟩,⟨(R Z2397 u106 106),Z6889,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3251 127),Z7587,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5353 u22 22) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1836,Z6452,Z1836,Z1836⟩,⟨(R u116 (R u113 Z2624 113) 116),Z7043,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3464,Z7711,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3553,(R Z7749 u104 104),Z35⟩,⟨(R (R (R Z913 u81 81) u84 84) u86 86),(R (R (R (R Z5390 u22 22) u42 42) u86 86) u106 106),(R (R (R Z913 u81 81) u84 84) u86 86),(R (R (R Z913 u81 81) u84 84) u86 86)⟩,⟨(R Z1918 u97 97),Z6499,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u49 Z2701 49),Z7103,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R Z273 u22 22),Z3760,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R Z1286 u81 81),Z5774,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2047,(R Z6723 u68 68),Z2047,Z2047⟩,⟨Z2978,Z7230,Z2978,Z2978⟩⟩,⟨⟨Z455,(R (R Z4797 u22 22) u86 86),Z455,Z455⟩,⟨(R Z1390 u95 95),(R Z5964 u68 68),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2300,(R Z6824 u68 68),Z2300,Z2300⟩,⟨(R u127 Z3154 127),Z7388,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z694,Z5162,Z694,Z694⟩,⟨(R u96 (R u88 Z1650 88) 96),Z6195,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨Z2492,Z6936,Z2492,Z2492⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7628 u118 118),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,(R Z7799 u104 104),(R u65 Z71 65)⟩,⟨(R u20 Z972 20),(R (R Z5412 u22 22) u86 86),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1935,Z6552,Z1935,Z1935⟩,⟨(R Z2777 u22 22),Z7122,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u15 Z305 15),Z3823,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1302,Z5802,Z1302,Z1302⟩,⟨Z2122,(R (R Z6741 u68 68) u104 104),Z2122,Z2122⟩,⟨(R Z3015 u106 106),Z7252,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4866,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨Z1447,(R (R Z6004 u68 68) u104 104),Z1447,Z1447⟩,⟨Z2347,(R Z6842 u68 68),Z2347,Z2347⟩,⟨Z3198,Z7439,Z3198,Z3198⟩⟩,⟨⟨Z715,(R (R Z5313 u22 22) u86 86),Z715,Z715⟩,⟨Z1785,Z6276,Z1785,Z1785⟩,⟨(R u113 Z2527 113),(R Z6985 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3375,(R Z7653 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3665,Z7845,(R u12 Z146 12)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z5559 u42 42) u106 106),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6612,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u127 Z2847 127),(R Z7154 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z349,Z3863,Z349,Z349⟩,⟨Z1324,Z5830,Z1324,Z1324⟩,⟨Z2224,(R Z6760 u68 68),Z2224,Z2224⟩,⟨(R u127 Z3062 127),Z7289,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z4888 u42 42) u106 106),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1492,Z6056,Z1492,Z1492⟩,⟨Z2376,(R (R (R Z6867 u68 68) u104 104) u118 118),Z2376,Z2376⟩,⟨(R u63 Z3234 63),Z7573,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5336 u22 22) u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1815 u97 97),Z6416,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2576 113),(R Z7018 u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3434,Z7684,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3704,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 (R u88 Z1228 88) 96),Z5679,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2031,Z6671,Z2031,Z2031⟩,⟨(R u49 Z2917 49),(R Z7186 u118 118),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z406,Z3886,Z406,Z406⟩,⟨Z1341,(R (R Z5848 u42 42) u106 106),Z1341,Z1341⟩,⟨Z2259,(R Z6788 u68 68),Z2259,Z2259⟩,⟨(R u116 Z3108 116),(R Z7346 u104 104),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u79 Z648 79),Z5093,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u96 Z1529 96),Z6128,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨Z2401,(R Z6894 u104 104),Z2401,Z2401⟩,⟨(R u127 Z3257 127),Z7592,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5361 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u116 Z1847 116),Z6464,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u113 Z2635 113),Z7052,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3491,(R Z7717 u104 104),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3512,(R Z7732 u118 118),(R u1 Z8 1)⟩,⟨(R u79 Z786 79),(R (R Z5378 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1892 u33 33),Z6476,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u116 Z2684 116),(R Z7066 u118 118),(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R u65 Z237 65),Z3737,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1260 u17 17),Z5758,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2036,(R Z6695 u118 118),Z2036,Z2036⟩,⟨(R u113 Z2943 113),Z7197,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z423 1),Z4765,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1369,Z5858,Z1369,Z1369⟩,⟨Z2273,(R Z6808 u68 68),Z2273,Z2273⟩,⟨Z3113,Z7354,Z3113,Z3113⟩⟩,⟨⟨(R u79 Z660 79),Z5118,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u96 Z1539 96),Z6152,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6906,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3266 63),Z7604,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3572,Z7759,(R u1 Z40 1)⟩,⟨(R u20 Z924 20),(R (R (R (R Z5397 u22 22) u42 42) u86 86) u106 106),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1924,Z6520,Z1924,Z1924⟩,⟨(R u113 Z2738 113),Z7109,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z286,Z3765,Z286,Z286⟩,⟨Z1291,Z5784,Z1291,Z1291⟩,⟨Z2052,(R (R Z6729 u68 68) u118 118),Z2052,Z2052⟩,⟨(R Z2991 u42 42),(R Z7236 u118 118),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4819 u42 42) u106 106),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u20 (R u12 Z1402 12) 20),(R Z5984 u68 68),(R u20 (R u12 Z1402 12) 20),(R u20 (R u12 Z1402 12) 20)⟩,⟨Z2329,(R Z6830 u68 68),Z2329,Z2329⟩,⟨(R u127 Z3166 127),Z7413,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z704,Z5169,Z704,Z704⟩,⟨(R Z1735 u33 33),Z6212,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R Z2504 u104 104),(R Z6964 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3318,Z7639,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3639,(R Z7817 u118 118),(R u1 Z91 1)⟩,⟨(R (R (R u20 Z995 20) u24 24) u52 52),Z5479,(R (R (R u20 Z995 20) u24 24) u52 52),(R (R (R u20 Z995 20) u24 24) u52 52)⟩,⟨Z1940,Z6567,Z1940,Z1940⟩,⟨(R u63 Z2814 63),Z7129,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3831,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1307,Z5812,Z1307,Z1307⟩,⟨(R (R Z2134 u97 97) u106 106),(R Z6748 u68 68),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨(R u63 Z3024 63),(R Z7265 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4874,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1465,(R Z6012 u68 68),Z1465,Z1465⟩,⟨Z2356,(R (R Z6849 u68 68) u104 104),Z2356,Z2356⟩,⟨Z3215,(R Z7454 u104 104),Z3215,Z3215⟩⟩,⟨⟨Z720,(R (R Z5323 u22 22) u86 86),Z720,Z720⟩,⟨(R Z1791 u33 33),Z6311,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2541,(R Z6994 u104 104),Z2541,Z2541⟩,⟨Z3393,Z7662,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3686,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R Z1154 u24 24),(R (R Z5567 u42 42) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1984,(R Z6631 u104 104),Z1984,Z1984⟩,⟨Z2859,(R Z7165 u118 118),Z2859,Z2859⟩⟩,⟨⟨Z366,Z3874,Z366,Z366⟩,⟨Z1329,Z5836,Z1329,Z1329⟩,⟨Z2235,(R Z6768 u68 68),Z2235,Z2235⟩,⟨Z3075,Z7321,Z3075,Z3075⟩⟩,⟨⟨(R u12 Z589 12),Z4899,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R Z1497 u95 95),Z6079,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2384,(R (R Z6876 u68 68) u118 118),Z2384,Z2384⟩,⟨(R u63 Z3242 63),Z7579,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5343 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1822,Z6431,Z1822,Z1822⟩,⟨(R u49 Z2608 49),Z7030,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3454,Z7692,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3521,Z7740,(R u65 Z19 65)⟩,⟨(R u79 Z793 79),(R (R Z5382 u22 22) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1897 u33 33),(R Z6487 u118 118),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u116 Z2694 116),Z7072,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z258,Z3745,Z258,Z258⟩,⟨Z1265,Z5765,Z1265,Z1265⟩,⟨Z2040,(R Z6711 u118 118),Z2040,Z2040⟩,⟨(R u113 Z2953 113),(R Z7220 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4787 u22 22) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1376,Z5869,Z1376,Z1376⟩,⟨(R Z2289 u106 106),(R Z6817 u68 68),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3120,(R Z7363 u104 104),Z3120,Z3120⟩⟩,⟨⟨Z682,Z5152,Z682,Z682⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6165,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2454,(R Z6915 u118 118),Z2454,Z2454⟩,⟨(R u63 Z3272 63),(R (R Z7616 u104 104) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3591,(R Z7768 u118 118),(R u1 Z44 1)⟩,⟨Z960,(R (R (R (R Z5401 u22 22) u42 42) u86 86) u106 106),Z960,Z960⟩,⟨Z1928,Z6535,Z1928,Z1928⟩,⟨(R u113 Z2745 113),Z7114,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z295,Z3774,Z295,Z295⟩,⟨Z1295,Z5794,Z1295,Z1295⟩,⟨Z2083,(R Z6733 u68 68),Z2083,Z2083⟩,⟨Z3002,(R Z7241 u104 104),Z3002,Z3002⟩⟩,⟨⟨(R Z506 u76 76),Z4828,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u12 Z1410 12),(R Z5991 u68 68),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2339,(R Z6834 u68 68),Z2339,Z2339⟩,⟨Z3184,Z7424,Z3184,Z3184⟩⟩,⟨⟨Z708,(R (R Z5175 u42 42) u106 106),Z708,Z708⟩,⟨(R (R Z1759 u97 97) u106 106),(R Z6227 u118 118),(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,⟨(R u49 Z2511 49),Z6972,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3323,Z7644,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z113,Z3645,(R (R Z7825 u104 104) u118 118),Z113⟩,⟨(R (R Z1045 u17 17) u22 22),Z5523,(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z1944,Z6583,Z1944,Z1944⟩,⟨(R u63 Z2824 63),Z7136,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3847,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1317,(R (R Z5819 u42 42) u106 106),Z1317,Z1317⟩,⟨Z2203,(R Z6753 u68 68),Z2203,Z2203⟩,⟨(R u127 Z3045 127),(R Z7274 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4881,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1479,(R (R Z6024 u68 68) u118 118),Z1479,Z1479⟩,⟨Z2363,(R (R Z6856 u68 68) u104 104),Z2363,Z2363⟩,⟨(R Z3224 u118 118),(R (R Z7472 u104 104) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5328 u22 22) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1799,(R Z6343 u118 118),Z1799,Z1799⟩,⟨(R u49 Z2549 49),(R Z6999 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3399,(R Z7669 u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3691,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 Z1161 88),Z5573,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2016,(R Z6640 u104 104),Z2016,Z2016⟩,⟨(R (R Z2882 u24 24) u52 52),(R Z7172 u118 118),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨(R Z376 u24 24),Z3879,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1333,(R (R Z5841 u42 42) u106 106),Z1333,Z1333⟩,⟨Z2240,(R Z6775 u68 68),Z2240,Z2240⟩,⟨(R Z3095 u52 52),Z7332,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5074 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1510,(R Z6096 u118 118),Z1510,Z1510⟩,⟨Z2394,(R (R Z6883 u68 68) u118 118),Z2394,Z2394⟩,⟨(R u127 Z3248 127),Z7583,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5348 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1829,(R Z6443 u118 118),Z1829,Z1829⟩,⟨(R u116 (R u113 Z2621 113) 116),Z7040,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3460,(R Z7698 u104 104),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3536,(R Z7746 u118 118),(R u65 Z25 65)⟩,⟨(R (R Z889 u17 17) u22 22),(R (R Z5387 u22 22) u86 86),(R (R Z889 u17 17) u22 22),(R (R Z889 u17 17) u22 22)⟩,⟨Z1905,Z6492,Z1905,Z1905⟩,⟨(R u116 (R Z2698 u84 84) 116),Z7097,(R u116 (R Z2698 u84 84) 116),(R u116 (R Z2698 u84 84) 116)⟩⟩,⟨⟨(R Z270 u22 22),Z3756,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1282 u81 81),(R (R Z5771 u42 42) u106 106),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2044,(R Z6719 u68 68),Z2044,Z2044⟩,⟨Z2961,Z7227,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R (R Z4792 u22 22) u42 42) u86 86) u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1387,(R Z5959 u68 68),Z1387,Z1387⟩,⟨(R Z2293 u76 76),(R Z6821 u68 68),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u127 Z3151 127),(R Z7378 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z691,(R (R Z5158 u42 42) u106 106),Z691,Z691⟩,⟨(R u96 (R u88 Z1646 88) 96),Z6184,(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨Z2477,(R Z6925 u104 104),Z2477,Z2477⟩,⟨(R u127 (R u96 Z3294 96) 127),Z7623,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3602,Z7787,(R u65 Z68 65)⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z5408 u22 22) u86 86),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1932,(R Z6543 u104 104),Z1932,Z1932⟩,⟨Z2774,Z7119,Z2774,Z2774⟩⟩,⟨⟨(R Z299 u86 86),Z3814,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1299,(R (R Z5799 u42 42) u106 106),Z1299,Z1299⟩,⟨(R (R Z2108 u33 33) u42 42),(R Z6738 u68 68),(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,⟨(R Z3012 u106 106),Z7248,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4861 u42 42) u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u96 Z1427 96),(R Z5999 u68 68),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2343,(R Z6839 u68 68),Z2343,Z2343⟩,⟨Z3195,Z7429,Z3195,Z3195⟩⟩,⟨⟨Z712,Z5186,Z712,Z712⟩,⟨(R (R Z1763 u97 97) u106 106),Z6248,(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z6980 u118 118),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨Z3327,Z7648,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3654,(R (R Z7832 u104 104) u118 118),(R u65 Z129 65)⟩,⟨Z1064,Z5548,Z1064,Z1064⟩,⟨Z1968,Z6599,Z1968,Z1968⟩,⟨(R u127 Z2840 127),(R Z7150 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3858,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1321,Z5823,Z1321,Z1321⟩,⟨Z2218,(R (R Z6757 u68 68) u104 104),Z2218,Z2218⟩,⟨(R u127 Z3056 127),Z7283,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u12 Z576 12),(R (R Z4885 u42 42) u106 106),(R u12 Z576 12),(R u12 Z576 12)⟩,⟨Z1483,Z6031,Z1483,Z1483⟩,⟨(R Z2370 u42 42),(R (R Z6863 u68 68) u104 104),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R Z3228 u118 118),Z7567,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R (R Z5333 u22 22) u42 42) u86 86) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1812 u97 97),Z6408,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z7014 u118 118),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3420,(R Z7680 u118 118),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3699,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1181 u95 95),(R (R Z5634 u42 42) u106 106),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2027 u104 104),Z6655,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u116 (R u88 Z2903 88) 116),(R Z7181 u104 104),(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨(R u88 Z382 88),Z3883,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1338,(R (R Z5845 u42 42) u106 106),Z1338,Z1338⟩,⟨(R u12 Z2249 12),(R Z6782 u68 68),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3101,(R Z7341 u118 118),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5084 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1525 u22 22),Z6124,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2398,Z6890,Z2398,Z2398⟩,⟨(R u127 Z3253 127),Z7588,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z5354 u22 22) u86 86),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z1843 u52 52),Z6455,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u113 Z2632 113),(R Z7046 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3465,(R Z7713 u104 104),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3557,(R Z7750 u104 104),(R u1 Z36 1)⟩,⟨(R (R Z914 u81 81) u84 84),(R (R Z5393 u22 22) u86 86),(R (R Z914 u81 81) u84 84),(R (R Z914 u81 81) u84 84)⟩,⟨(R Z1919 u97 97),(R Z6507 u104 104),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u49 Z2705 49),(R Z7105 u118 118),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z275,Z3761,Z275,Z275⟩,⟨(R Z1287 u81 81),Z5775,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2048,(R (R Z6724 u68 68) u104 104),Z2048,Z2048⟩,⟨(R Z2986 u42 42),(R Z7231 u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z459,(R (R Z4798 u22 22) u86 86),Z459,Z459⟩,⟨(R Z1392 u95 95),(R Z5968 u68 68),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2313,(R Z6825 u68 68),Z2313,Z2313⟩,⟨(R u127 Z3162 127),(R Z7390 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z695,Z5163,Z695,Z695⟩,⟨(R u96 (R Z1655 u95 95) 96),Z6196,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨Z2493,Z6945,Z2493,Z2493⟩,⟨(R u127 Z3298 127),Z7629,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3632,(R (R Z7801 u104 104) u118 118),(R Z87 u68 68)⟩,⟨(R u20 Z973 20),(R (R Z5413 u22 22) u86 86),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1936,Z6555,Z1936,Z1936⟩,⟨(R Z2778 u22 22),Z7123,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u15 Z308 15),Z3826,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1303,Z5803,Z1303,Z1303⟩,⟨Z2125,(R Z6743 u68 68),Z2125,Z2125⟩,⟨(R Z3016 u106 106),(R Z7255 u118 118),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4868,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1452,(R Z6007 u68 68),Z1452,Z1452⟩,⟨Z2348,(R Z6843 u68 68),Z2348,Z2348⟩,⟨Z3201,Z7443,Z3201,Z3201⟩⟩,⟨⟨Z716,(R (R Z5317 u22 22) u86 86),Z716,Z716⟩,⟨(R Z1786 u33 33),Z6280,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u113 Z2530 113),Z6987,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3376,Z7655,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3666,(R Z7848 u118 118),(R u20 Z147 20)⟩,⟨(R (R Z1074 u81 81) u86 86),Z5562,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R (R Z1976 u104 104) u118 118),Z6616,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u127 Z2849 127),(R (R Z7156 u104 104) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z353,Z3864,Z353,Z353⟩,⟨Z1325,Z5832,Z1325,Z1325⟩,⟨Z2225,(R (R Z6762 u68 68) u118 118),Z2225,Z2225⟩,⟨(R u127 Z3063 127),(R Z7292 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u12 Z585 12),Z4889,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1493,Z6063,Z1493,Z1493⟩,⟨Z2377,(R (R Z6868 u68 68) u104 104),Z2377,Z2377⟩,⟨(R u63 Z3235 63),Z7574,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z5337 u22 22) u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1817 u97 97),Z6420,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2577 113),(R (R Z7020 u104 104) u118 118),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3436,(R Z7687 u118 118),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3706,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5688 u42 42) u106 106),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2032,Z6672,Z2032,Z2032⟩,⟨(R u49 Z2920 49),Z7187,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4758,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1343,(R (R Z5849 u42 42) u106 106),Z1343,Z1343⟩,⟨(R u12 Z2260 12),(R (R Z6791 u68 68) u118 118),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3109,Z7348,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z656 79),Z5106,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u96 Z1530 96),Z6131,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6896,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3258 127),(R Z7595 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5373 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u116 Z1852 116),(R Z6465 u104 104),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2636 113),Z7056,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3493,Z7723,Z3493,Z3493⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36022 ok36022)
