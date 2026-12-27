import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s23582 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277149) (lf 57349) (lf 57349)) (node (lf 1843361) (lf 12482838586) (lf 1843361) (lf 1843361)) (node (lf 47834460741651) (lf 103363488743436) (lf 47834460741651) (lf 47834460741651)) (lf 16175177961)) (node (node (lf 92368171745412) (lf 11274838056) (lf 92368171745412) (lf 92368171745412)) (node (lf 15906349197) (lf 981902372551442504) (lf 15906349197) (lf 15906349197)) (node (lf 120410684874907) (lf 101166210285606) (lf 120410684874907) (lf 120410684874907)) (lf 141303956283625)) (node (node (lf 5570207763) (lf 10469212184) (lf 5570207763) (lf 5570207763)) (node (lf 94905178124557991190806554) (lf 120952655151152) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 942147) (lf 7748515314347014651954) (lf 942147) (lf 942147)) (lf 2105473)) (node (node (lf 12550627467) (lf 8265069172313467502620) (lf 12550627467) (lf 12550627467)) (node (lf 963883583311200390) (lf 8560054936911655288840) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1080992019110461608) (lf 127558113624156) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3424553))) (node (node (node (lf 1597587) (lf 3309929) (lf 1597587) (lf 1597587)) (node (lf 100617059360903) (lf 16643981384) (lf 100617059360903) (lf 100617059360903)) (node (lf 8929206032956583854226) (lf 8707908114877520871436) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 16309182643)) (node (node (lf 7453250302387237781643) (lf 13825064995) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695688745) (lf 1008926169741606988) (lf 62125695688745) (lf 62125695688745)) (node (lf 68725718605853) (lf 828755793683021866) (lf 68725718605853) (lf 68725718605853)) (lf 16980599027)) (node (node (lf 15944596496389) (lf 14362001432) (lf 15944596496389) (lf 15944596496389)) (node (lf 16980091067) (lf 14966931530) (lf 16980091067) (lf 16980091067)) (node (lf 7047258181) (lf 127555697705016) (lf 7047258181) (lf 7047258181)) (lf 2105569)) (node (node (lf 85837127663780156267462668) (lf 113260972589096) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 99740291179273090748661770) (lf 8560117987306438590472) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16846250155) (lf 3408183))) (node (node (node (lf 1220741) (lf 3309941) (lf 1220741) (lf 1220741)) (node (lf 57727649128457) (lf 123159530176596) (lf 57727649128457) (lf 57727649128457)) (node (lf 134704470319253) (lf 7305793440084505690132) (lf 134704470319253) (lf 134704470319253)) (lf 1135043461982863588)) (node (node (lf 1140973575) (lf 702640711539064848) (lf 1140973575) (lf 1140973575)) (node (lf 1499191) (lf 8265123247394833252438) (lf 1499191) (lf 1499191)) (node (lf 121510733455517) (lf 1044932977064558640) (lf 121510733455517) (lf 121510733455517)) (lf 114852675792889672121417788)) (node (node (lf 1677910023) (lf 1008926169741606936) (lf 1677910023) (lf 1677910023)) (node (lf 565315) (lf 6124949611188743929864) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 8117477227315245695044) (lf 7047274535) (lf 7047274535)) (lf 3244301)) (node (node (lf 8117414157133615890572) (lf 1116985074618302504) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 51132458688525) (lf 115457848393736) (lf 51132458688525) (lf 51132458688525)) (lf 16980517101) (lf 3260741))) (node (node (node (lf 13356032135) (lf 3539325) (lf 13356032135) (lf 13356032135)) (node (lf 10994736881380117200906) (lf 1116992771199664182) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1108007568553951430) (lf 127553281785876) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16712130743)) (node (node (lf 26939175854089) (lf 123154966773776) (lf 26939175854089) (lf 26939175854089)) (node (lf 31339772715033) (lf 990868890211549196) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827031) (lf 1098986069003108400) (lf 1827031) (lf 1827031)) (lf 1056863)) (node (node (lf 10330428900450345598996) (lf 131951865233436) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 125358554259650) (lf 8117233999950018412552) (lf 125358554259650) (lf 125358554259650)) (node (lf 57731139051561) (lf 127556637229126) (lf 57731139051561) (lf 57731139051561)) (lf 3375389)) (node (node (lf 1269903) (lf 927837185985019950) (lf 1269903) (lf 1269903)) (node (lf 16040714439) (lf 91268860657676) (lf 16040714439) (lf 16040714439)) (lf 16040714415) (lf 3359055)))) (node (node (node (node (lf 90119) (lf 3440993) (lf 90119) (lf 90119)) (node (lf 1384581) (lf 117660227125306) (lf 1384581) (lf 1384581)) (node (lf 102158438020456222141603906) (lf 8707745985290935238668) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 1990771)) (node (node (lf 2885787659) (lf 963877533915988008) (lf 2885787659) (lf 2885787659)) (node (lf 26941189349391) (lf 1135030259721961544) (lf 26941189349391) (lf 26941189349391)) (node (lf 9224371956933029609626) (lf 8117414160427787976742) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1153058410315284712)) (node (node (lf 10134659219) (lf 11274616856) (lf 10134659219) (lf 10134659219)) (node (lf 138001260109995) (lf 12348809272) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925349) (lf 129754318340146) (lf 1925349) (lf 1925349)) (lf 8658034801)) (node (node (lf 1286173) (lf 8265105201110486532124) (lf 1286173) (lf 1286173)) (node (lf 57729259987013) (lf 846751500763267080) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925227) (lf 134155988795496) (lf 1925227) (lf 1925227)) (lf 3326251))) (node (node (node (lf 1409359877) (lf 3260781) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981531660455) (lf 14362001484) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 64327672045651) (lf 8560036929110215540756) (lf 64327672045651) (lf 64327672045651)) (lf 68727597867109)) (node (node (lf 9887797105876965343236) (lf 16107044899) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1369155862660497448) (lf 1117024657037197388) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 68725987057741) (lf 101166478721066) (lf 68725987057741) (lf 68725987057741)) (lf 16846315739)) (node (node (lf 10182981046450943836164) (lf 16912449560) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16980091037) (lf 14093639762) (lf 16980091037) (lf 16980091037)) (node (lf 15906709733) (lf 8117450201319434911804) (lf 15906709733) (lf 15906709733)) (lf 3219847)) (node (node (lf 121506572230805) (lf 131952670539816) (lf 121506572230805) (lf 121506572230805)) (node (lf 120410416439435) (lf 8707709954294892953608) (lf 120410416439435) (lf 120410416439435)) (lf 62129722662989) (lf 3277113))) (node (node (node (lf 1006706695) (lf 3424633) (lf 1006706695) (lf 1006706695)) (node (lf 15637749927) (lf 123159664394326) (lf 15637749927) (lf 15637749927)) (node (lf 990909030104334484) (lf 8117450179329202356244) (lf 990909030104334484) (lf 990909030104334484)) (lf 1135043461982748884)) (node (node (lf 9731956875) (lf 756683907336044560) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407757334) (lf 74773166424072) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1135030266232520916) (lf 1044936275599491120) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 139105067180253)) (node (node (lf 5838659603) (lf 9297915703657241051164) (lf 5838659603) (lf 5838659603)) (node (lf 1614019) (lf 7453115184498247565320) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 9002956971651933814852) (lf 15638257863) (lf 15638257863)) (lf 3440913)) (node (node (lf 221207) (lf 100067235512366) (lf 221207) (lf 221207)) (node (lf 59928551661581) (lf 129751499767816) (lf 59928551661581) (lf 59928551661581)) (lf 7584211023) (lf 3211591))) (node (node (node (lf 13745036271621) (lf 3506559) (lf 13745036271621) (lf 13745036271621)) (node (lf 12550758539) (lf 981886979388571706) (lf 12550758539) (lf 12550758539)) (node (lf 9076798001593970114710) (lf 8707854076080038838292) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16577781943)) (node (node (lf 10035244966473436872716) (lf 79169938063376) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 1405189058262908968) (lf 882786897200971796) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1585320401457348640) (lf 14093533232) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 974959)) (node (node (lf 1946378259) (lf 927827290380369948) (lf 1946378259) (lf 1946378259)) (node (lf 1630279) (lf 6936723444023752441864) (lf 1630279) (lf 1630279)) (node (lf 66527500509225) (lf 115462277578826) (lf 66527500509225) (lf 66527500509225)) (lf 3490077)) (node (node (lf 1318945) (lf 8265069182209072152622) (lf 1318945) (lf 1318945)) (node (lf 8781650092016033906830) (lf 846753699786522636) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 62129856946225) (lf 3539279)))) (node (node (node (node (lf 1138821) (lf 3539297) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 136351925076026) (lf 1368103) (lf 1368103)) (node (lf 120410953392339) (lf 8707773006888699510796) (lf 120410953392339) (lf 120410953392339)) (lf 16577896691)) (node (node (lf 9597722763) (lf 107214061240366) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122137102) (lf 1008919572671742028) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53332555817037) (lf 108862791794726) (lf 53332555817037) (lf 53332555817037)) (lf 1153058410315186360)) (node (node (lf 12013723795) (lf 11677319192) (lf 12013723795) (lf 12013723795)) (node (lf 1126003273486385306) (lf 909834883244310596) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1990887) (lf 107764488110136) (lf 1990887) (lf 1990887)) (lf 17249050865)) (node (node (lf 33537050976269) (lf 9150593952646429409308) (lf 33537050976269) (lf 33537050976269)) (node (lf 1477220814650114056) (lf 990866690986606600) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7181262891) (lf 9003074085033454960744) (lf 7181262891) (lf 7181262891)) (lf 3244337))) (node (node (node (lf 4630683653) (lf 3408241) (lf 4630683653) (lf 4630683653)) (node (lf 1384489) (lf 16643981388) (lf 1384489) (lf 1384489)) (node (lf 64327135158293) (lf 882786895388868628) (lf 64327135158293) (lf 64327135158293)) (lf 13724936101522781798484)) (node (node (lf 9731940491) (lf 16644595832) (lf 9731940491) (lf 9731940491)) (node (lf 32439284424723) (lf 8265105228598277226574) (lf 32439284424723) (lf 32439284424723)) (node (lf 51132995575837) (lf 108863060230186) (lf 51132995575837) (lf 51132995575837)) (lf 16846119099)) (node (node (lf 85771907383428) (lf 113254932742168) (lf 85771907383428) (lf 85771907383428)) (node (lf 12685090977) (lf 14967079004) (lf 12685090977) (lf 12685090977)) (node (lf 16443613413) (lf 120958896275516) (lf 16443613413) (lf 16443613413)) (lf 3293443)) (node (node (lf 121506840682637) (lf 837761894768394280) (lf 121506840682637) (lf 121506840682637)) (node (lf 981897982089117834) (lf 8560172030501967134728) (lf 981897982089117834) (lf 981897982089117834)) (lf 13429788193594314408012) (lf 3506491))) (node (node (node (lf 9597689991) (lf 3187075) (lf 9597689991) (lf 9597689991)) (node (lf 12416524425) (lf 136354072559706) (lf 12416524425) (lf 12416524425)) (node (lf 1098999269653250196) (lf 108861583835156) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 8121147479)) (node (node (lf 11745222795) (lf 95667175669776) (lf 11745222795) (lf 11745222795)) (node (lf 101717107859607) (lf 990866691188293640) (lf 101717107859607) (lf 101717107859607)) (node (lf 1135028616763703452) (lf 12616958000) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 139104664527069)) (node (node (lf 12282159239) (lf 102265050841116) (lf 12282159239) (lf 12282159239)) (node (lf 1613893) (lf 8707493781512778776584) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 134153572876356) (lf 16577781959) (lf 16577781959)) (lf 3227925)) (node (node (lf 778263) (lf 113261375242286) (lf 778263) (lf 778263)) (node (lf 1695823) (lf 8707908112678497615880) (lf 1695823) (lf 1695823)) (lf 16175194347) (lf 3424585))) (node (node (node (lf 40134926082057) (lf 13087408144) (lf 40134926082057) (lf 40134926082057)) (node (lf 1400973) (lf 117653516157000) (lf 1400973) (lf 1400973)) (node (lf 104576584825608357357961242) (lf 8560054953404329705510) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 66528306077753)) (node (node (lf 9731956873) (lf 981863889644388368) (lf 9731956873) (lf 9731956873)) (node (lf 16711622825) (lf 882796792805621798) (lf 16711622825) (lf 16711622825)) (node (lf 17248821469) (lf 15838576688) (lf 17248821469) (lf 17248821469)) (lf 2105591)) (node (node (lf 6107389979) (lf 1134992876326420508) (lf 6107389979) (lf 6107389979)) (node (lf 98531217821735768226848834) (lf 91268592222216) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 132506789404841) (lf 134153975529546) (lf 132506789404841) (lf 132506789404841)) (lf 3490079)) (node (node (lf 2214797329) (lf 113261912113206) (lf 2214797329) (lf 2214797329)) (node (lf 16175079569) (lf 990868890009862156) (lf 16175079569) (lf 16175079569)) (lf 13577380161132323242088) (lf 3359063)))) (node (node (node (node (lf 1204359) (lf 3309923) (lf 1204359) (lf 1204359)) (node (lf 100617059377319) (lf 14227767368) (lf 100617059377319) (lf 100617059377319)) (node (lf 120410953375891) (lf 129751768203276) (lf 120410953375891) (lf 120410953375891)) (lf 16577880275)) (node (node (lf 13624270987) (lf 13087752250) (lf 13624270987) (lf 13624270987)) (node (lf 130853629149350) (lf 1080980466318344268) (lf 130853629149350) (lf 130853629149350)) (node (lf 68725718605909) (lf 134151559610406) (lf 68725718605909) (lf 68725718605909)) (lf 8389615723)) (node (node (lf 14161436819) (lf 589848) (lf 14161436819) (lf 14161436819)) (node (lf 1548475) (lf 1044942872669577284) (lf 1548475) (lf 1548475)) (node (lf 1089999768121016514) (lf 111063023042616) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 17249018081)) (node (node (lf 85835946946058649289785356) (lf 100066832859176) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 43435877294091) (lf 97865662087176) (lf 43435877294091) (lf 43435877294091)) (lf 15906726059) (lf 3277107))) (node (node (node (lf 13221568645) (lf 3506545) (lf 13221568645) (lf 13221568645)) (node (lf 31338833174537) (lf 123159127523406) (lf 31338833174537) (lf 31338833174537)) (node (lf 64327135043605) (lf 1062930883168043028) (lf 64327135043605) (lf 64327135043605)) (lf 139104933028069)) (node (node (lf 10537246853) (lf 79169937670160) (lf 10537246853) (lf 10537246853)) (node (lf 102266796662930) (lf 8265105231896812109908) (lf 102266796662930) (lf 102266796662930)) (node (lf 123709890978005) (lf 134151828045866) (lf 123709890978005) (lf 123709890978005)) (lf 68727329366077)) (node (node (lf 954848892909928580) (lf 119852807847960) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 140750106329248) (lf 15839518828) (lf 140750106329248) (lf 140750106329248)) (node (lf 2007269) (lf 8560280145480326545468) (lf 2007269) (lf 2007269)) (lf 3211529)) (node (node (lf 6936696433977169445004) (lf 1116985074618269736) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 51132458688581) (lf 108860778528776) (lf 51132458688581) (lf 51132458688581)) (lf 16175177963) (lf 3547567))) (node (node (node (lf 11208351879) (lf 3416479) (lf 11208351879) (lf 11208351879)) (node (lf 1044936279962468488) (lf 138553498501216) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12618104422856248672278) (lf 115458653700116) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 7986667575)) (node (node (lf 13892968591) (lf 9664299024) (lf 13892968591) (lf 13892968591)) (node (lf 1107986675685277846) (lf 1004410478438940684) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 778327) (lf 13153894448) (lf 778327) (lf 778327)) (lf 9445872513899808129212)) (node (node (lf 13745439023113) (lf 116558702215196) (lf 13745439023113) (lf 13745439023113)) (node (lf 97926681115943860034904130) (lf 6936642379230459625480) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1908841) (lf 8707908145663846449220) (lf 1908841) (lf 1908841)) (lf 3424537)) (node (node (lf 1319063) (lf 131953073193006) (lf 1319063) (lf 1319063)) (node (lf 12322920488879339913230) (lf 7231790286609372577804) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 16040943823) (lf 3244363))) (node (node (node (lf 92918464454789) (lf 10469269532) (lf 92918464454789) (lf 92918464454789)) (node (lf 15906201741) (lf 136347495530568) (lf 15906201741) (lf 15906201741)) (node (lf 121510733439131) (lf 990883183661023270) (lf 121510733439131) (lf 121510733439131)) (lf 13872528070710125199416)) (node (node (lf 720655664502898824) (lf 8265069165716397735952) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 33539064487963) (lf 111057050353712) (lf 33539064487963) (lf 33539064487963)) (node (lf 942181) (lf 1098999263142838320) (lf 942181) (lf 942181)) (lf 2056431)) (node (node (lf 12550643867) (lf 1080949679992700956) (lf 12550643867) (lf 12550643867)) (node (lf 98531217821735768159698950) (lf 9002758780282980319240) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835899561) (lf 127557442535506) (lf 136904835899561) (lf 136904835899561)) (lf 3227943)) (node (node (lf 1319069) (lf 123157516910646) (lf 1319069) (lf 1319069)) (node (lf 131956429406352) (lf 7453313345080875483148) (lf 131956429406352) (lf 131956429406352)) (lf 13577380161132188991536) (lf 3539287))))) (node (node (node (node (node (lf 90117) (lf 3318163) (lf 90117) (lf 90117)) (node (lf 319523) (lf 12482871354) (lf 319523) (lf 319523)) (node (lf 63228026200147) (lf 7453367388276404027404) (lf 63228026200147) (lf 63228026200147)) (lf 17248952557)) (node (node (lf 92368641532038) (lf 92363808899107) (lf 92368641532038) (lf 92368641532038)) (node (lf 129754989936780) (lf 1008923970718318664) (lf 129754989936780) (lf 129754989936780)) (node (lf 9224371956933029675210) (lf 8560118003799113007142) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 141303956283577)) (node (node (lf 3422773267) (lf 85766739034136) (lf 3422773267) (lf 3422773267)) (node (lf 103916399648939) (lf 11946156082) (lf 103916399648939) (lf 103916399648939)) (node (lf 942115) (lf 107764085456946) (lf 942115) (lf 942115)) (lf 8658067577)) (node (node (lf 14698111115) (lf 8043735265026314502172) (lf 14698111115) (lf 14698111115)) (node (lf 1035941177349128326) (lf 8707628889501600137224) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1117020816129425576) (lf 129757136912476) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3162411))) (node (node (node (lf 873778601320824964) (lf 3342697) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 127005875364007) (lf 16912449608) (lf 127005875364007) (lf 127005875364007)) (node (lf 8929206034056095482002) (lf 9003056020057410568204) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 9224480056519836713138)) (node (node (lf 1155085) (lf 13825065027) (lf 1155085) (lf 1155085)) (node (lf 62125695688721) (lf 1135026961187029068) (lf 62125695688721) (lf 62125695688721)) (node (lf 53332555767885) (lf 882798990016774186) (lf 53332555767885) (lf 53332555767885)) (lf 16980599019)) (node (node (lf 46731190542357) (lf 15033171992) (lf 46731190542357) (lf 46731190542357)) (node (lf 1548445) (lf 990902975072010314) (lf 1548445) (lf 1548445)) (node (lf 7852630117) (lf 129754720993336) (lf 7852630117) (lf 7852630117)) (lf 3162371)) (node (node (lf 85837127663781805736230924) (lf 116559507521576) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 99740291233316286277107722) (lf 103363220307976) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 15772246187) (lf 3424567))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (node (lf 10920724719606218145800) (lf 131955623329876) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 134705007206597) (lf 7453367392674450538516) (lf 134705007206597) (lf 134705007206597)) (lf 1135043461982863572)) (node (node (lf 3154255887) (lf 8264843985735028801552) (lf 3154255887) (lf 3154255887)) (node (lf 31339772796967) (lf 8855446081551400173658) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103053766813) (lf 882806686598234160) (lf 139103053766813) (lf 139103053766813)) (lf 114852675792886373586534460)) (node (node (lf 3691192343) (lf 92369446043676) (lf 3691192343) (lf 3691192343)) (node (lf 581699) (lf 630578717843881992) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 8707773037675025088580) (lf 6912794663) (lf 6912794663)) (lf 3293453)) (node (node (lf 270363) (lf 1134999473396219944) (lf 270363) (lf 270363)) (node (lf 59928551710733) (lf 8707809033486695284744) (lf 59928551710733) (lf 59928551710733)) (lf 16980484325) (lf 3293509))) (node (node (node (lf 7305658333200028598407) (lf 3359103) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12550791339) (lf 954863182198439990) (lf 12550791339) (lf 12550791339)) (node (lf 999917328870719638) (lf 129752305074196) (lf 999917328870719638) (lf 999917328870719638)) (lf 16577880279)) (node (node (lf 26939175837705) (lf 131951059927056) (lf 26939175837705) (lf 26939175837705)) (node (lf 66524279136297) (lf 1062926485121916940) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827023) (lf 13288128560) (lf 1827023) (lf 1827023)) (lf 1007735)) (node (node (lf 10330428900450345598984) (lf 136349911810076) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 116561454579844) (lf 8559955857719852957704) (lf 116561454579844) (lf 116561454579844)) (node (lf 66528037642313) (lf 129755660517446) (lf 66528037642313) (lf 66528037642313)) (lf 3391773)) (node (node (lf 1237135) (lf 963865983540854830) (lf 1237135) (lf 1237135)) (node (lf 13893165199) (lf 8560036924712169029644) (lf 13893165199) (lf 13893165199)) (lf 8855513644349823500462) (lf 3440975)))) (node (node (node (node (lf 155659) (lf 3473761) (lf 155659) (lf 155659)) (node (lf 1876137) (lf 119859250413626) (lf 1876137) (lf 1876137)) (node (lf 102157552558725185994768402) (lf 108861046964236) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 7852679251)) (node (node (lf 5033271307) (lf 11677319203) (lf 5033271307) (lf 5033271307)) (node (lf 61026184060971) (lf 954876376337989708) (lf 61026184060971) (lf 61026184060971)) (node (lf 9224371956382669815962) (lf 8560136018197622521894) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 9445854497302812360888)) (node (node (lf 10403094675) (lf 92363808899096) (lf 10403094675) (lf 10403094675)) (node (lf 846779546229620890) (lf 14966784056) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1990885) (lf 134152364916786) (lf 1990885) (lf 1990885)) (lf 8658034785)) (node (node (lf 33537051025429) (lf 8265123215508996046876) (lf 33537051025429) (lf 33537051025429)) (node (lf 40136939708425) (lf 882780298319101960) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742795) (lf 134156257230956) (lf 7315742795) (lf 7315742795)) (lf 3359023))) (node (node (node (lf 4630585349) (lf 3309933) (lf 4630585349) (lf 4630585349)) (node (lf 1035923583082487942) (lf 14630469708) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 51132995624981) (lf 7231889370199221420052) (lf 51132995624981) (lf 51132995624981)) (lf 68727597867093)) (node (node (lf 9887797112474236461066) (lf 16107044931) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 11216124826914795094032) (lf 7896161339924160348238) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 53332555702301) (lf 103365502009386) (lf 53332555702301) (lf 53332555702301)) (lf 16846315707)) (node (node (lf 10182981046451145187332) (lf 100060390408216) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 516155) (lf 990907373118521426) (lf 516155) (lf 516155)) (node (lf 16443580645) (lf 108864268189756) (lf 16443580645) (lf 16443580645)) (lf 3252619)) (node (node (lf 121506572230797) (lf 136350717116456) (lf 121506572230797) (lf 121506572230797)) (node (lf 129206509461643) (lf 7305793433487435923464) (lf 129206509461643) (lf 129206509461643)) (lf 68727060930637) (lf 3359035))) (node (node (node (lf 2617319431) (lf 3449251) (lf 2617319431) (lf 2617319431)) (node (lf 101716168335497) (lf 136353804124246) (lf 101716168335497) (lf 101716168335497)) (node (lf 1098999269653364884) (lf 8560172037099036901396) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2023543)) (node (node (lf 9731956871) (lf 7822176171160722800656) (lf 9731956871) (lf 9731956871)) (node (lf 101717107957927) (lf 882780300131205128) (lf 101717107957927) (lf 101717107957927)) (node (lf 1008927827197329564) (lf 1098979471933243440) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 141304224719085)) (node (node (lf 5838921751) (lf 95667980976156) (lf 5838921751) (lf 5838921751)) (node (lf 1630403) (lf 76974940848136) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 120959433146436) (lf 15638257831) (lf 15638257831)) (lf 3457297)) (node (node (lf 221199) (lf 102266258800686) (lf 221199) (lf 221199)) (node (lf 59929625468941) (lf 134149546344456) (lf 59929625468941) (lf 59929625468941)) (lf 7584210991) (lf 3227975))) (node (node (node (lf 22541666230281) (lf 3539327) (lf 22541666230281) (lf 22541666230281)) (node (lf 15772115115) (lf 1008908577555447866) (lf 15772115115) (lf 15772115115)) (node (lf 1794139) (lf 9003001981259928535060) (lf 1794139) (lf 1794139)) (lf 16577650871)) (node (node (lf 10035244966473436872712) (lf 954842291477479440) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 12416639145) (lf 9932890132) (lf 12416639145) (lf 12416639145)) (node (lf 12987084341976450695200) (lf 990907372917112880) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 909407)) (node (node (lf 1946378251) (lf 954848888547246108) (lf 1946378251) (lf 1946378251)) (node (lf 47834058006599) (lf 7231871349203642138632) (lf 47834058006599) (lf 47834058006599)) (node (lf 108807456308923179341512744) (lf 120959835799626) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3522845)) (node (node (lf 2214830105) (lf 102266795671606) (lf 2214830105) (lf 2214830105)) (node (lf 16175079631) (lf 882782497342357516) (lf 16175079631) (lf 16175079631)) (lf 70926084186217) (lf 3162451)))) (node (node (node (node (lf 1204357) (lf 3162467) (lf 1204357) (lf 1204357)) (node (lf 30239724216359) (lf 138550948364346) (lf 30239724216359) (lf 30239724216359)) (node (lf 133605092925651) (lf 115458116829196) (lf 133605092925651) (lf 133605092925651)) (lf 16846332147)) (node (node (lf 10403029131) (lf 1080971124630487086) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943849737030778894) (lf 963886874261880908) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 68725987057755) (lf 120957419880486) (lf 68725987057755) (lf 68725987057755)) (lf 1153058410180968632)) (node (node (lf 14161207443) (lf 927837185984806936) (lf 14161207443) (lf 14161207443)) (node (lf 1548349) (lf 1004413780731969604) (lf 1548349) (lf 1548349)) (node (lf 1892547) (lf 8707746009480191049784) (lf 1892547) (lf 1892547)) (lf 17249050849)) (node (node (lf 51129237020685) (lf 9298167905236374257692) (lf 51129237020685) (lf 51129237020685)) (node (lf 1477237857281687560) (lf 1044909887320358920) (lf 1477237857281687560) (lf 1477237857281687560)) (lf 16040960235) (lf 3309873))) (node (node (node (lf 9463472261) (lf 3441009) (lf 9463472261) (lf 9463472261)) (node (lf 31339370061863) (lf 16912449612) (lf 31339370061863) (lf 31339370061863)) (node (lf 64327672045637) (lf 9932505108) (lf 64327672045637) (lf 64327672045637)) (lf 139104933028083)) (node (node (lf 10537246859) (lf 16913031292) (lf 10537246859) (lf 10537246859)) (node (lf 11289920813158002606098) (lf 8265123242996786741326) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 68725718556701) (lf 111062083518506) (lf 68725718556701) (lf 68725718556701)) (lf 9298289549712696230074)) (node (node (lf 954848892909928580) (lf 116553870278680) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 17248526521) (lf 15570108511) (lf 17248526521) (lf 17248526521)) (node (lf 15906676933) (lf 127555966140476) (lf 15906676933) (lf 15906676933)) (lf 3318163)) (node (node (lf 121506572181645) (lf 92364077596712) (lf 121506572181645) (lf 121506572181645)) (node (lf 1053955576127045770) (lf 8707745983091911983112) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 13429788191944845590604) (lf 3522875))) (node (node (node (lf 10134560903) (lf 3219847) (lf 10134560903) (lf 10134560903)) (node (lf 15637881001) (lf 138553095848026) (lf 15637881001) (lf 15637881001)) (node (lf 1761367) (lf 8560181044298291658772) (lf 1761367) (lf 1761367)) (lf 8121147447)) (node (node (lf 13892706443) (lf 100065222246416) (lf 13892706443) (lf 13892706443)) (node (lf 135802102669479) (lf 1044909887320743944) (lf 135802102669479) (lf 135802102669479)) (node (lf 1135030266232471708) (lf 990895278289027120) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 139104664527037)) (node (node (lf 14429642887) (lf 10469572636) (lf 14429642887) (lf 14429642887)) (node (lf 46734412161093) (lf 6124985639985762959368) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781927) (lf 8560280149878373056580) (lf 16577781927) (lf 16577781927)) (lf 3326229)) (node (node (lf 778255) (lf 116559910174766) (lf 778255) (lf 778255)) (node (lf 61028197556295) (lf 9003056017858387312648) (lf 61028197556295) (lf 61028197556295)) (lf 16175194343) (lf 3457353))) (node (node (node (lf 79791760605864921497911300) (lf 286744) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1941675) (lf 119852807848008) (lf 1941675) (lf 1941675)) (node (lf 104576584825608357357895706) (lf 801731996492890150) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 113643749955258445950943288)) (node (node (lf 9731940489) (lf 1008885487811264528) (lf 9731940489) (lf 9731940489)) (node (lf 136351858475176) (lf 11140849702) (lf 136351858475176) (lf 136351858475176)) (node (lf 15101304993) (lf 16375513136) (lf 15101304993) (lf 15101304993)) (lf 2105583)) (node (node (lf 85232590957988797898440714) (lf 954848888547278876) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 98530627489893313900199942) (lf 8117315064743311228936) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835915945) (lf 8707854105766852788298) (lf 136904835915945) (lf 136904835915945)) (lf 3522847)) (node (node (lf 6509830169) (lf 116560447045686) (lf 6509830169) (lf 6509830169)) (node (lf 16107962574) (lf 1062926485121531916) (lf 16107962574) (lf 16107962574)) (lf 13577312605488510992432) (lf 3408215)))) (node (node (node (node (lf 1597575) (lf 3342691) (lf 1597575) (lf 1597575)) (node (lf 96218610196615) (lf 14630469704) (lf 96218610196615) (lf 96218610196615)) (node (lf 8929206034056162730178) (lf 134149814779916) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 16577880243)) (node (node (lf 11476885643) (lf 1597512) (lf 11476885643) (lf 11476885643)) (node (lf 130853629149326) (lf 1135023662652096588) (lf 130853629149326) (lf 130853629149326)) (node (lf 51133398294557) (lf 8560280133385698639910) (lf 51133398294557) (lf 51133398294557)) (lf 8389615707)) (node (node (lf 7748434236364146507923) (lf 622616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685107357) (lf 1062972120760156228) (lf 12685107357) (lf 12685107357)) (node (lf 1876069) (lf 8707773031077955321912) (lf 1876069) (lf 1876069)) (lf 2105593)) (node (node (lf 85837127537679366701088780) (lf 102265856147496) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 50032947060747) (lf 8560090965708674318344) (lf 50032947060747) (lf 50032947060747)) (lf 16040943819) (lf 3309875))) (node (node (node (lf 10000375941) (lf 3539313) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241161) (lf 136353267253326) (lf 57727112241161) (lf 57727112241161)) (node (lf 134705007206611) (lf 1098959680723877908) (lf 134705007206611) (lf 134705007206611)) (lf 136905641205973)) (node (node (lf 702640716170477700) (lf 954842291477086224) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 133053390700723) (lf 8265123246295321624660) (lf 133053390700723) (lf 133053390700723)) (node (lf 139103322218715) (lf 9003056036550084984874) (lf 139103322218715) (lf 139103322218715)) (lf 114852675792889672658419804)) (node (node (lf 116558702747780) (lf 123151745384472) (lf 116558702747780) (lf 116558702747780)) (node (lf 17181409440) (lf 16375513183) (lf 17181409440) (lf 17181409440)) (node (lf 1876165) (lf 7453376426261984362564) (lf 1876165) (lf 1876165)) (lf 3293449)) (node (node (lf 8117288054694580748428) (lf 954855485617045544) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 59928551710789) (lf 111059801817096) (lf 59928551710789) (lf 59928551710789)) (lf 16980484331) (lf 3178821))) (node (node (node (lf 13355835527) (lf 3441021) (lf 13355835527) (lf 13355835527)) (node (lf 1400875) (lf 136355548954736) (lf 1400875) (lf 1400875)) (node (lf 12618104422856248573974) (lf 8117513229723985657876) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16712130803)) (node (node (lf 7600842263877932630150) (lf 113259361976336) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1107986675685179542) (lf 1004413776973873164) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 778319) (lf 990899676335603760) (lf 778319) (lf 778319)) (lf 9335178535360133824700)) (node (node (lf 31337759285257) (lf 117658213859356) (lf 31337759285257) (lf 31337759285257)) (node (lf 97926681079912863791333380) (lf 7231790284410349322248) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500754985) (lf 9003056050843736145988) (lf 66527500754985) (lf 66527500754985)) (lf 3490073)) (node (node (lf 1319055) (lf 136351119769646) (lf 1319055) (lf 1319055)) (node (lf 13893198023) (lf 7453151215494289850380) (lf 13893198023) (lf 13893198023)) (lf 16040943791) (lf 3293515))) (node (node (node (lf 756683911430455428) (lf 10469531676) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1548429) (lf 963883575726948424) (lf 1548429) (lf 1548429)) (node (lf 138003542139083) (lf 1062940778772693030) (lf 138003542139083) (lf 138003542139083)) (lf 136905775554793)) (node (node (lf 1204243) (lf 9298113855443775946768) (lf 1204243) (lf 1204243)) (node (lf 67623924949019) (lf 115455096930352) (lf 67623924949019) (lf 67623924949019)) (node (lf 876647) (lf 1062977062656868400) (lf 876647) (lf 876647)) (lf 2023663)) (node (node (lf 14698127515) (lf 1116978477548535836) (lf 14698127515) (lf 14698127515)) (node (lf 127008023109831) (lf 765686706665242632) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803241) (lf 129756465823826) (lf 136905372803241) (lf 136905372803241)) (lf 3260711)) (node (node (lf 15100813469) (lf 131953610063926) (lf 15100813469) (lf 15100813469)) (node (lf 131956429406352) (lf 101164465455116) (lf 131956429406352) (lf 131956429406352)) (lf 132507192107241) (lf 3359067))))) (node (node (node (node (node (lf 155653) (lf 3375457) (lf 155653) (lf 155653)) (node (lf 352291) (lf 113262180548666) (lf 352291) (lf 352291)) (node (lf 50033483997203) (lf 107761535320076) (lf 50033483997203) (lf 50033483997203)) (lf 17248952553)) (node (node (lf 92368641532036) (lf 92363809120296) (lf 92368641532036) (lf 92368641532036)) (node (lf 1433647) (lf 1008926169741606984) (lf 1433647) (lf 1433647)) (node (lf 8191345281055680184474) (lf 9002839861568947552294) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 136905641238713)) (node (node (lf 5570256915) (lf 85767007469592) (lf 5570256915) (lf 5570256915)) (node (lf 103916399648923) (lf 882806688410271800) (lf 103916399648923) (lf 103916399648923)) (node (lf 106994141370981130044981282) (lf 108863597101106) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 8658067569)) (node (node (lf 14698373275) (lf 8265096193911231774748) (lf 14698373275) (lf 14698373275)) (node (lf 1035945575395639430) (lf 801715503818473480) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1117024664621465768) (lf 134155183489116) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3195179))) (node (node (node (lf 1089541) (lf 3178861) (lf 1089541) (lf 1089541)) (node (lf 127005875298439) (lf 13825065036) (lf 127005875298439) (lf 127005875298439)) (node (lf 1744981) (lf 7231871355800711905300) (lf 1744981) (lf 1744981)) (lf 2007157)) (node (node (lf 42333143932939) (lf 14228676692) (lf 42333143932939) (lf 42333143932939)) (node (lf 62125695639569) (lf 1117015860944044108) (lf 62125695639569) (lf 62125695639569)) (node (lf 68725987057749) (lf 11408900138) (lf 68725987057749) (lf 68725987057749)) (lf 16980599003)) (node (node (lf 10182981046451145187346) (lf 16107044888) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 2072765) (lf 1062960569982378058) (lf 2072765) (lf 2072765)) (node (lf 7315693637) (lf 134152767569976) (lf 7315693637) (lf 7315693637)) (lf 3187075)) (node (node (lf 86322065875085) (lf 117659019165736) (lf 86322065875085) (lf 86322065875085)) (node (lf 99740291233317385788735498) (lf 8117414143935113560072) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 9224444023324234301610) (lf 3506487))) (node (node (node (lf 1613957) (lf 3375481) (lf 1613957) (lf 1613957)) (node (lf 12416524455) (lf 136353669906516) (lf 12416524455) (lf 12416524455)) (node (lf 134705007206549) (lf 7748515297854340235284) (lf 134705007206549) (lf 134705007206549)) (lf 1117027414004498644)) (node (node (lf 5301739535) (lf 92368640737296) (lf 5301739535) (lf 5301739535)) (node (lf 93694038668630720082395158) (lf 9150593986731289870426) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 139103322218709) (lf 909828284765110320) (lf 139103322218709) (lf 139103322218709)) (lf 139105067245805)) (node (node (lf 5838675991) (lf 756690504137375772) (lf 5838675991) (lf 5838675991)) (node (lf 614467) (lf 6936606350433440595976) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 115461874925636) (lf 16040927463) (lf 16040927463)) (lf 3326221)) (node (node (lf 270351) (lf 8855392010868080934952) (lf 270351) (lf 270351)) (node (lf 59929625468997) (lf 120955406614536) (lf 59929625468997) (lf 59929625468997)) (lf 1135039063399416036) (lf 3342661))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 11745452171) (lf 1008906378532192310) (lf 11745452171) (lf 11745452171)) (node (lf 1108007568553951382) (lf 134150351650836) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16577880247)) (node (node (lf 10035172900632860393480) (lf 136349106503696) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 66524279136281) (lf 1062972117002059788) (lf 66524279136281) (lf 66524279136281)) (node (lf 1843297) (lf 13556596784) (lf 1843297) (lf 1843297)) (lf 1007727)) (node (node (lf 10330428900450345582600) (lf 138548935098396) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 125357547602052) (lf 6272640657369000624136) (lf 125357547602052) (lf 125357547602052)) (node (lf 66528037642281) (lf 134153707094086) (lf 66528037642281) (lf 66528037642281)) (lf 3440925)) (node (node (lf 1826959) (lf 1008901980485648430) (lf 1826959) (lf 1826959)) (node (lf 16040714383) (lf 93467883945996) (lf 16040714383) (lf 16040714383)) (lf 1974385) (lf 3457359)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1876101) (lf 123157785346106) (lf 1876101) (lf 1876101)) (node (lf 102158438020455122562727954) (lf 111060070252556) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 7852679219)) (node (node (lf 5033385995) (lf 11677491246) (lf 5033385995) (lf 5033385995)) (node (lf 26941189316623) (lf 963883575726948428) (lf 26941189316623) (lf 26941189316623)) (node (lf 1810525) (lf 107763280150566) (lf 1810525) (lf 1810525)) (lf 1153058410315284664)) (node (node (lf 12013707411) (lf 92364077334552) (lf 12013707411) (lf 12013707411)) (node (lf 1126003273486450858) (lf 12617244732) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1876163) (lf 103366441533496) (lf 1876163) (lf 1876163)) (lf 8657969249)) (node (node (lf 33537051025421) (lf 9298140883638609985564) (lf 33537051025421) (lf 33537051025421)) (node (lf 57729259986953) (lf 909801896485978120) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742763) (lf 9003056064037875679324) (lf 7315742763) (lf 7315742763)) (lf 3178801))) (node (node (node (lf 1409392645) (lf 3342701) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981128999046) (lf 15033172044) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 64327135158341) (lf 93468420816916) (lf 64327135158341) (lf 64327135158341)) (lf 112434676557187077582389332)) (node (node (lf 9887797112474035109892) (lf 16643981347) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1369155862660448272) (lf 8265096221399022469198) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 68725987057693) (lf 8117414162626811232298) (lf 68725987057693) (lf 68725987057693)) (lf 16846250203)) (node (node (lf 117108525670547) (lf 102259682131992) (lf 117108525670547) (lf 117108525670547)) (node (lf 516151) (lf 1062964968028889170) (lf 516151) (lf 516151)) (node (lf 15638241477) (lf 111063291478076) (lf 15638241477) (lf 15638241477)) (lf 3260675)) (node (node (lf 88521223348365) (lf 138549740404776) (lf 88521223348365) (lf 88521223348365)) (node (lf 129207314768011) (lf 7453367386077380771848) (lf 129207314768011) (lf 129207314768011)) (lf 13429788193594314408036) (lf 3391803))) (node (node (node (lf 4764803079) (lf 3506553) (lf 4764803079) (lf 4764803079)) (node (lf 128105521160359) (lf 138552827412566) (lf 128105521160359) (lf 128105521160359)) (node (lf 1098995421161226388) (lf 8707745989688981749780) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 8121147507)) (node (node (lf 11745239183) (lf 8264898028930557345808) (lf 11745239183) (lf 11745239183)) (node (lf 101717107957911) (lf 945830694914506760) (lf 101717107957911) (lf 101717107957911)) (node (lf 9298167940976811344028) (lf 882808885621522480) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 141304224719069)) (node (node (lf 12282159251) (lf 783712102170083356) (lf 12282159251) (lf 12282159251)) (node (lf 1663171) (lf 8117197971152999383048) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 127556503011396) (lf 16040911047) (lf 16040911047)) (lf 3522833)) (node (node (lf 778267) (lf 11677532206) (lf 778267) (lf 778267)) (node (lf 12249124504285601153036) (lf 8560280116893024223240) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 7449927727) (lf 3293511))) (node (node (node (lf 40133852274697) (lf 9663963152) (lf 40133852274697) (lf 40133852274697)) (node (lf 1053944579064422538) (lf 113254932774984) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 67626206978123) (lf 9003056024455457079316) (lf 67626206978123) (lf 67626206978123)) (lf 9150697582724241866934)) (node (node (lf 10035244966473436856328) (lf 1008885487811231760) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 16711622839) (lf 990873288258060308) (lf 16711622839) (lf 16711622839)) (node (lf 12987084341976450695200) (lf 1098993765584617520) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 115457138689183988937637950)) (node (node (lf 3959660571) (lf 1008892084880998428) (lf 3959660571) (lf 3959660571)) (node (lf 56630151028807) (lf 7453232278088559411208) (lf 56630151028807) (lf 56630151028807)) (node (lf 108807751456828358694338600) (lf 127556905664586) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3359007)) (node (node (lf 2214830097) (lf 12214403126) (lf 2214830097) (lf 2214830097)) (node (lf 15101190289) (lf 909804095509233676) (lf 15101190289) (lf 15101190289)) (lf 62129722695729) (lf 3195219)))) (node (node (node (node (lf 1597573) (lf 3195235) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 622664) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 133605361361107) (lf 120955675049996) (lf 133605361361107) (lf 133605361361107)) (lf 16443662547)) (node (node (lf 11476770955) (lf 12214255651) (lf 11476770955) (lf 11476770955)) (node (lf 131403384971431) (lf 981901273039798348) (lf 131403384971431) (lf 131403384971431)) (node (lf 53332555816989) (lf 127554489745446) (lf 53332555816989) (lf 53332555816989)) (lf 2056315)) (node (node (lf 12013756563) (lf 12214255640) (lf 12013756563) (lf 12013756563)) (node (lf 68723570860061) (lf 13154115652) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990891) (lf 108863999754296) (lf 1990891) (lf 1990891)) (lf 2105597)) (node (node (lf 51131384569877) (lf 95668786282536) (lf 51131384569877) (lf 51131384569877)) (node (lf 1663051) (lf 1062924286098276360) (lf 1663051) (lf 1663051)) (lf 16846266603) (lf 3326257))) (node (node (node (lf 10000343173) (lf 3457393) (lf 10000343173) (lf 10000343173)) (node (lf 26940786663433) (lf 116562057658446) (lf 26940786663433) (lf 26940786663433)) (node (lf 51132995510293) (lf 990873288056373268) (lf 51132995510293) (lf 51132995510293)) (lf 136905641320661)) (node (node (lf 9731940485) (lf 13086851144) (lf 9731940485) (lf 9731940485)) (node (lf 11289920815357025861650) (lf 9150593980134220103758) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 68725718491165) (lf 127554758180906) (lf 68725718491165) (lf 68725718491165)) (lf 2072701)) (node (node (lf 116558702747794) (lf 136347495497752) (lf 116558702747794) (lf 116558702747794)) (node (lf 12617973920) (lf 15838576703) (lf 12617973920) (lf 12617973920)) (node (lf 1941733) (lf 129754989428796) (lf 1941733) (lf 1941733)) (lf 3350935)) (node (node (lf 121508719730837) (lf 927833887450136616) (lf 121508719730837) (lf 121508719730837)) (node (lf 1053962173196812426) (lf 9002893888271801679880) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 13429788193594314358860) (lf 3244349))) (node (node (node (lf 11208302727) (lf 3375485) (lf 11208302727) (lf 11208302727)) (node (lf 15637749897) (lf 131956428636256) (lf 15637749897) (lf 15637749897)) (node (lf 65426781003847) (lf 111060607123476) (lf 65426781003847) (lf 65426781003847)) (lf 7986896983)) (node (node (lf 11745222791) (lf 102264245534736) (lf 11745222791) (lf 11745222791)) (node (lf 828762948696850582) (lf 1062924286098661384) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 794719) (lf 909834881834975280) (lf 794719) (lf 794719)) (lf 139104664395965)) (node (node (lf 14429905047) (lf 10469605404) (lf 14429905047) (lf 14429905047)) (node (lf 42336097181701) (lf 6272559592575707807752) (lf 42336097181701) (lf 42336097181701)) (node (lf 15503777959) (lf 8707854102468317904964) (lf 15503777959) (lf 15503777959)) (lf 3375385)) (node (node (lf 86441664369572614215221262) (lf 117659421818926) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 43435743043599) (lf 9003074032256896827400) (lf 43435743043599) (lf 43435743043599)) (lf 16175194319) (lf 3162443))) (node (node (node (lf 79791760605869319544422404) (lf 548888) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12684976269) (lf 123151745384520) (lf 12684976269) (lf 12684976269)) (node (lf 121510733439179) (lf 828753594659766310) (lf 121510733439179) (lf 121510733439179)) (lf 13872528070710259515448)) (node (node (lf 10805715085) (lf 1116971880478769168) (lf 10805715085) (lf 10805715085)) (node (lf 1531963) (lf 882798991828877354) (lf 1531963) (lf 1531963)) (node (lf 1153045214564941984) (lf 1044956066809086000) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 2105567)) (node (node (lf 10537361555) (lf 981870486714155036) (lf 10537361555) (lf 10537361555)) (node (lf 98531217785703672605851654) (lf 8560036922513145774088) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803301) (lf 8707908148962381332554) (lf 136905372803301) (lf 136905372803301)) (lf 3162407)) (node (node (lf 6509830161) (lf 117659958689846) (lf 6509830161) (lf 6509830161)) (node (lf 15034073232) (lf 7748434228663000907788) (lf 15034073232) (lf 15034073232)) (lf 13577380161132323242032) (lf 3424599)))) (node (node (node (node (lf 1204363) (lf 3178857) (lf 1204363) (lf 1204363)) (node (lf 127005338443943) (lf 15033172040) (lf 127005338443943) (lf 127005338443943)) (node (lf 8043744303020015894674) (lf 8560280119092047478796) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16846315731)) (node (node (lf 13624369291) (lf 622627) (lf 13624369291) (lf 13624369291)) (node (lf 130853629116558) (lf 981902372551442508) (lf 130853629116558) (lf 130853629116558)) (node (lf 68725718605901) (lf 8707908129171172032550) (lf 68725718605901) (lf 68725718605901)) (lf 8389615675)) (node (node (lf 1220629) (lf 13825064984) (lf 1220629) (lf 1220629)) (node (lf 16980091067) (lf 13288333382) (lf 16980091067) (lf 16980091067)) (node (lf 7315726437) (lf 115461069619256) (lf 7315726437) (lf 7315726437)) (lf 17248952545)) (node (node (lf 85837127663781805736280084) (lf 11274879016) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 99740291233317385855918146) (lf 8707664918298619166728) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 16040943787) (lf 3326259))) (node (node (node (lf 1155205) (lf 3178869) (lf 1155205) (lf 1155205)) (node (lf 31339370061833) (lf 138552290541646) (lf 31339370061833) (lf 31339370061833)) (node (lf 121510330785941) (lf 101165002326036) (lf 121510330785941) (lf 121510330785941)) (lf 139104664461525)) (node (node (lf 1171471) (lf 6198808649475800924176) (lf 1171471) (lf 1171471)) (node (lf 133053122240658) (lf 9298167936022699835476) (lf 133053122240658) (lf 133053122240658)) (node (lf 123709890977949) (lf 882803388063301680) (lf 123709890977949) (lf 123709890977949)) (lf 114852675792889672658419772)) (node (node (lf 1237015) (lf 138546787221528) (lf 1237015) (lf 1237015)) (node (lf 17181376672) (lf 1062970465587028060) (lf 17181376672) (lf 17181376672)) (node (lf 1892455) (lf 108864805060676) (lf 1892455) (lf 1892455)) (lf 3326217)) (node (node (lf 8117414157133615939724) (lf 1008898681950797864) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 42336231399437) (lf 8560199052099731406856) (lf 42336231399437) (lf 42336231399437)) (lf 139104396091621) (lf 3195205))) (node (node (node (lf 11208417415) (lf 3473789) (lf 11208417415) (lf 11208417415)) (node (lf 58827831894059) (lf 138554572243056) (lf 58827831894059) (lf 58827831894059)) (node (lf 135804116164807) (lf 9002956945263654748180) (lf 135804116164807) (lf 135804116164807)) (lf 16712130791)) (node (node (lf 1187857) (lf 116557896908816) (lf 1187857) (lf 1187857)) (node (lf 1107986125593821334) (lf 9396019212) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1843423) (lf 1044942872669356080) (lf 1843423) (lf 1843423)) (lf 9445872510601273245884)) (node (node (lf 84626873552489231146975240) (lf 119857237147676) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 97926681115941660810297348) (lf 7305577260705321746440) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642341) (lf 111063962566726) (lf 66528037642341) (lf 66528037642341)) (lf 3522841)) (node (node (lf 1826977) (lf 138550143057966) (lf 1826977) (lf 1826977)) (node (lf 16040714443) (lf 81373255860236) (lf 16040714443) (lf 16040714443)) (lf 16040911055) (lf 3342667))) (node (node (node (lf 79174032212100) (lf 13087506460) (lf 79174032212100) (lf 79174032212100)) (node (lf 1941693) (lf 1080980466318344264) (lf 1941693) (lf 1941693)) (node (lf 121510733373595) (lf 1098969576328527910) (lf 121510733373595) (lf 121510733373595)) (lf 136905775554745)) (node (node (lf 1543675923) (lf 8265105194513416765456) (lf 1543675923) (lf 1543675923)) (node (lf 94905178124558541550665754) (lf 516144) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942183) (lf 1099005860212703280) (lf 942183) (lf 942183)) (lf 1958111)) (node (node (lf 12550627475) (lf 1134992876326453276) (lf 12550627475) (lf 12550627475)) (node (lf 118211393151111) (lf 7231889363602151653384) (lf 118211393151111) (lf 118211393151111)) (node (lf 1117024664621465828) (lf 134154512400466) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3309863)) (node (node (lf 1319057) (lf 136351656640566) (lf 1319057) (lf 1319057)) (node (lf 16107962512) (lf 8707691942095406694412) (lf 16107962512) (lf 16107962512)) (lf 16175194349) (lf 3391835))))) (node (node (node (node (node (lf 286725) (lf 3408225) (lf 286725) (lf 286725)) (node (lf 417827) (lf 116560715481146) (lf 417827) (lf 417827)) (node (lf 63227757748243) (lf 8117450174931155845132) (lf 63227757748243) (lf 63227757748243)) (lf 1153054011731837160)) (node (node (lf 1138699) (lf 927848736896958504) (lf 1138699) (lf 1138699)) (node (lf 26941189349415) (lf 1080987063388209224) (lf 26941189349415) (lf 26941189349415)) (node (lf 9224371956933029675162) (lf 103365233573926) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141303956185273)) (node (node (lf 5570453523) (lf 1008892084880637976) (lf 5570453523) (lf 5570453523)) (node (lf 138001394393267) (lf 12348547128) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892581) (lf 7748542335944778924082) (lf 1892581) (lf 1892581)) (lf 8658067553)) (node (node (lf 8043618171440365453450) (lf 9298113862040845713436) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8486466157489704943750) (lf 828737101985349640) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117024664621449384) (lf 129757942218856) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3309867))) (node (node (node (lf 872488965) (lf 3244397) (lf 872488965) (lf 872488965)) (node (lf 819750800968704134) (lf 14227767372) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 51132995625029) (lf 91269397528596) (lf 51132995625029) (lf 51132995625029)) (lf 68727597867123)) (node (node (lf 42333143965709) (lf 15033983072) (lf 42333143965709) (lf 42333143965709)) (node (lf 1369121227842846736) (lf 1135030259721961548) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 53332555767837) (lf 1044928579018031146) (lf 53332555767837) (lf 53332555767837)) (lf 16980598971)) (node (node (lf 10182981044251920580612) (lf 16643981336) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16980091037) (lf 1062972121162809418) (lf 16980091037) (lf 16980091037)) (node (lf 7852564549) (lf 107764756545596) (lf 7852564549) (lf 7852564549)) (lf 3195139)) (node (node (lf 103914386186389) (lf 123156577386536) (lf 103914386186389) (lf 103914386186389)) (node (lf 129207314800843) (lf 8560136001704948105224) (lf 129207314800843) (lf 129207314800843)) (lf 1941613) (lf 3522871))) (node (node (node (lf 1105927) (lf 3408249) (lf 1105927) (lf 1105927)) (node (lf 11342766217) (lf 138552693194836) (lf 11342766217) (lf 11342766217)) (node (lf 1098999269653364932) (lf 107762072190996) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1135041812513980628)) (node (node (lf 5301985295) (lf 6862945479326081286160) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407855638) (lf 666607518017028104) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709890928797) (lf 12348489776) (lf 123709890928797) (lf 123709890928797)) (lf 139105067245789)) (node (node (lf 3691175955) (lf 756690504405811228) (lf 3691175955) (lf 3691175955)) (node (lf 680003) (lf 7231754255613330292744) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 8117513256112264724548) (lf 16577798375) (lf 16577798375)) (lf 3375377)) (node (node (lf 778273) (lf 9150539916047970631720) (lf 778273) (lf 778273)) (node (lf 51132458639373) (lf 127552476479496) (lf 51132458639373) (lf 51132458639373)) (lf 1957999) (lf 3162439))) (node (node (node (lf 13745036271623) (lf 3441023) (lf 13745036271623) (lf 13745036271623)) (node (lf 15772016811) (lf 7896161326730020814902) (lf 15772016811) (lf 15772016811)) (node (lf 1108007568553853078) (lf 8560280123490093989908) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16577781975)) (node (node (lf 10035244958226898321416) (lf 138548129792016) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 66524279021593) (lf 81370236190740) (lf 66524279021593) (lf 66524279021593)) (node (lf 1585337444088922204) (lf 1062960569982206000) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 1007711)) (node (node (lf 1269787) (lf 8264961085922410414108) (lf 1269787) (lf 1269787)) (node (lf 1026937276495052932) (lf 6789149491433807593480) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129453998121) (lf 9003056051943247773766) (lf 62129453998121) (lf 62129453998121)) (lf 3473693)) (node (node (lf 999887088542466190) (lf 954858784151928878) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 131405532717255) (lf 828739301008605196) (lf 131405532717255) (lf 131405532717255)) (lf 62129856946281) (lf 3490127)))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 1106053) (lf 1106053)) (node (lf 15302197380) (lf 131953878499386) (lf 15302197380) (lf 15302197380)) (node (lf 102158438020456222074355730) (lf 8117477196528920117260) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 7718199347)) (node (node (lf 5033517067) (lf 13087653934) (lf 5033517067) (lf 5033517067)) (node (lf 91277957943850287122169870) (lf 981897974504865868) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53332555817045) (lf 8560172046994641551398) (lf 53332555817045) (lf 53332555817045)) (lf 1121531563521933496)) (node (node (lf 14161191059) (lf 954855485616750616) (lf 14161191059) (lf 14161191059)) (node (lf 1126003273486450842) (lf 990895278490615868) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1925351) (lf 7453367412465659838520) (lf 1925351) (lf 1925351)) (lf 17249050873)) (node (node (lf 18143888187405) (lf 8855446047466539712540) (lf 18143888187405) (lf 18143888187405)) (node (lf 57729259970569) (lf 9127198728) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960491) (lf 9003074078436385194076) (lf 7449960491) (lf 7449960491)) (lf 3211569))) (node (node (node (lf 4630618117) (lf 3285391) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981531652230) (lf 16107044940) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 46734814781461) (lf 846758097833033748) (lf 46734814781461) (lf 46734814781461)) (lf 13724918087124272316500)) (node (node (lf 9887797112474236461060) (lf 16643981379) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1466419) (lf 9150539936938691559502) (lf 1466419) (lf 1466419)) (node (lf 68725718556749) (lf 107763548586026) (lf 68725718556749) (lf 68725718556749)) (lf 16846250171)) (node (node (lf 117108525670533) (lf 5100863512) (lf 117108525670533) (lf 117108525670533)) (node (lf 516143) (lf 14764728412) (lf 516143) (lf 516143)) (node (lf 1908965) (lf 115461338054716) (lf 1908965) (lf 1908965)) (lf 3285391)) (node (node (lf 121506840682645) (lf 819747495990444072) (lf 121506840682645) (lf 121506840682645)) (node (lf 1053962173398212802) (lf 107761266884616) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 13429734148749317144652) (lf 3440955))) (node (node (node (lf 4765048839) (lf 3539321) (lf 4765048839) (lf 4765048839)) (node (lf 128104447402121) (lf 123159932829786) (lf 128104447402121) (lf 128104447402121)) (node (lf 9003002017000365523092) (lf 9002893894868871446548) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8121147495)) (node (node (lf 13892722831) (lf 9297915697060171284496) (lf 13892722831) (lf 13892722831)) (node (lf 135802102669491) (lf 9127583752) (lf 135802102669491) (lf 135802102669491)) (node (lf 1135030266232520860) (lf 909830483788398640) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 141304224653533)) (node (node (lf 14429642899) (lf 100066027552796) (lf 14429642899) (lf 14429642899)) (node (lf 1728707) (lf 8559919828922833928200) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 129755526299716) (lf 16040911015) (lf 16040911015)) (lf 3178773)) (node (node (lf 188431) (lf 11677564974) (lf 188431) (lf 188431)) (node (lf 12249124504285601103884) (lf 8707854069482969071624) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 7449731119) (lf 3342663))) (node (node (node (lf 40134926016521) (lf 9664225296) (lf 40134926016521) (lf 40134926016521)) (node (lf 1548459) (lf 116553870311496) (lf 1548459) (lf 1548459)) (node (lf 51133398212635) (lf 765703199339659302) (lf 51133398212635) (lf 51133398212635)) (lf 2039929)) (node (node (lf 9731956877) (lf 963849490866470928) (lf 9731956877) (lf 9731956877)) (node (lf 136901614297257) (lf 1062930883168428052) (lf 136901614297257) (lf 136901614297257)) (node (lf 1585337444088922144) (lf 15570108464) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 2105595)) (node (node (lf 6107144219) (lf 1116978477548503068) (lf 6107144219) (lf 6107144219)) (node (lf 47834057990151) (lf 7748380183268449107976) (lf 47834057990151) (lf 47834057990151)) (node (lf 136905372803303) (lf 129755928952906) (lf 136905372803303) (lf 136905372803303)) (lf 3440927)) (node (node (lf 6509830173) (lf 12214435894) (lf 6509830173) (lf 6509830173)) (node (lf 16174932113) (lf 9395634188) (lf 16174932113) (lf 16174932113)) (lf 70926084186161) (lf 3277139)))) (node (node (node (node (lf 1138823) (lf 3228003) (lf 1138823) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 13825065032) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120410819158163) (lf 127552744914956) (lf 120410819158163) (lf 120410819158163)) (lf 16443662515)) (node (node (lf 13624254603) (lf 13087719478) (lf 13624254603) (lf 13624254603)) (node (lf 96218677297294) (lf 1008922871206674508) (lf 96218677297294) (lf 96218677297294)) (node (lf 51133398294605) (lf 129753513033766) (lf 51133398294605) (lf 51133398294605)) (lf 8389615731)) (node (node (lf 14161240211) (lf 12482723864) (lf 14161240211) (lf 14161240211)) (node (lf 173731159187484) (lf 990899676537126980) (lf 173731159187484) (lf 173731159187484)) (node (lf 1990851) (lf 9002902921859335503928) (lf 1990851) (lf 1990851)) (lf 17249018097)) (node (node (lf 51131384569869) (lf 783718698971414568) (lf 51131384569869) (lf 51131384569869)) (node (lf 50033081294923) (lf 1098953083654111240) (lf 50033081294923) (lf 50033081294923)) (lf 15906726091) (lf 3162419))) (node (node (node (lf 1122437) (lf 3482023) (lf 1122437) (lf 1122437)) (node (lf 57727649128487) (lf 117661569302606) (lf 57727649128487) (lf 57727649128487)) (node (lf 64327672045589) (lf 1044916484390125588) (lf 64327672045589) (lf 64327672045589)) (lf 139104664576213)) (node (node (lf 10537279629) (lf 9663873040) (lf 10537279629) (lf 10537279629)) (node (lf 133602945163411) (lf 8043744303011894837332) (lf 133602945163411) (lf 133602945163411)) (node (lf 105181121531399715726983244) (lf 129753781469226) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 68727329366109)) (node (node (lf 116558232961156) (lf 117653516156952) (lf 116558232961156) (lf 116558232961156)) (node (lf 17181409464) (lf 15838576735) (lf 17181409464) (lf 17181409464)) (node (lf 16443547845) (lf 134153036005436) (lf 16443547845) (lf 16443547845)) (lf 3178761)) (node (node (lf 121508719730829) (lf 954855485617012776) (lf 121508719730829) (lf 121508719730829)) (node (lf 8634058124478159274122) (lf 7453376393276635529224) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 139104396091627) (lf 3350935))) (node (node (node (lf 13355786375) (lf 3391869) (lf 13355786375) (lf 13355786375)) (node (lf 128105521160329) (lf 136354475212896) (lf 128105521160329) (lf 128105521160329)) (node (lf 47834326425623) (lf 8707773011286746021908) (lf 47834326425623) (lf 47834326425623)) (lf 7986798647)) (node (node (lf 13892706439) (lf 9664266256) (lf 13892706439) (lf 13892706439)) (node (lf 1107986675685277862) (lf 882782499154460684) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 778331) (lf 945863679390810160) (lf 778331) (lf 778331)) (lf 9445872513900345131196)) (node (node (lf 963870385950048390) (lf 113260167282716) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 55530236715013) (lf 666607514862911496) (lf 55530236715013) (lf 55530236715013)) (node (lf 9076870068535266164902) (lf 9003002007648207601732) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408153)) (node (node (lf 1319067) (lf 123156980039726) (lf 1319067) (lf 1319067)) (node (lf 12322920488879339945998) (lf 666609713886167052) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 16175194287) (lf 3195211))) (node (node (node (lf 92918464454791) (lf 1597464) (lf 92918464454791) (lf 92918464454791)) (node (lf 15906349227) (lf 131948912148552) (lf 15906349227) (lf 15906349227)) (node (lf 138003542139091) (lf 11140464678) (lf 138003542139091) (lf 138003542139091)) (lf 13872528070710259417144)) (node (node (lf 10805715081) (lf 7896134284241535614992) (lf 10805715081) (lf 10805715081)) (node (lf 33539064487979) (lf 11409285162) (lf 33539064487979) (lf 33539064487979)) (node (lf 876645) (lf 1062970465587003440) (lf 876645) (lf 876645)) (lf 2056439)) (node (node (lf 10537361547) (lf 1008892084881031196) (lf 10537361547) (lf 10537361547)) (node (lf 98531217821732469624815622) (lf 8707610875103090622472) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789388457) (lf 120960372670546) (lf 132506789388457) (lf 132506789388457)) (lf 3211559)) (node (node (lf 10805813393) (lf 119858981978166) (lf 10805813393) (lf 10805813393)) (node (lf 16107815056) (lf 7231952416195958210572) (lf 16107815056) (lf 16107815056)) (lf 13577380161132323209264) (lf 3473751)))) (node (node (node (node (lf 1597579) (lf 3211625) (lf 1597579) (lf 1597579)) (node (lf 100616656707719) (lf 16107044936) (lf 100616656707719) (lf 100616656707719)) (node (lf 8929188018558074372242) (lf 8707854071681992327180) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16846315699)) (node (node (lf 13624500363) (lf 622659) (lf 13624500363) (lf 13624500363)) (node (lf 26941189333009) (lf 1008923970718318668) (lf 26941189333009) (lf 26941189333009)) (node (lf 51133398229021) (lf 9003056034351061729318) (lf 51133398229021) (lf 51133398229021)) (lf 8255135803)) (node (node (lf 15944596496403) (lf 14227767320) (lf 15944596496403) (lf 15944596496403)) (node (lf 12685107357) (lf 13556768842) (lf 12685107357) (lf 12685107357)) (node (lf 7852597349) (lf 120958627840056) (lf 7852597349) (lf 7852597349)) (lf 2105585)) (node (node (lf 85837127663781805736280076) (lf 11274911784) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 99739700883462732043010058) (lf 101164197019656) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16846250187) (lf 3359031))) (node (node (node (lf 13221601413) (lf 3277173) (lf 13221601413) (lf 13221601413)) (node (lf 57728186064937) (lf 117661971955796) (lf 57728186064937) (lf 57728186064937)) (node (lf 134704470319301) (lf 103364025614356) (lf 134704470319301) (lf 134704470319301)) (lf 9298276040563618513108)) (node (node (lf 1140973579) (lf 85771570872336) (lf 1140973579) (lf 1140973579)) (node (lf 133053390676114) (lf 9150666041026793046100) (lf 133053390676114) (lf 133053390676114)) (node (lf 139103053766869) (lf 11945787440) (lf 139103053766869) (lf 139103053766869)) (lf 114852675792889672658288700)) (node (node (lf 1677910035) (lf 1008919572671741976) (lf 1677910035) (lf 1677910035)) (node (lf 1597507) (lf 5460866824533992112136) (lf 1597507) (lf 1597507)) (node (lf 7047274567) (lf 111063828348996) (lf 7047274567) (lf 7047274567)) (lf 3178765)) (node (node (lf 8117414155484147122316) (lf 1080956277062467624) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 59929625469003) (lf 8707773004689676255240) (lf 59929625469003) (lf 59929625469003)) (lf 16175177957) (lf 3227973))) (node (node (node (lf 13355901063) (lf 3506557) (lf 13355901063) (lf 13355901063)) (node (lf 10994736874783047434250) (lf 138555109113976) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 118211661586583) (lf 120956211920916) (lf 118211661586583) (lf 118211661586583)) (lf 16712130775)) (node (node (lf 26939175854093) (lf 117657408552976) (lf 26939175854093) (lf 26939175854093)) (node (lf 1515577) (lf 14966423564) (lf 1515577) (lf 1515577)) (node (lf 1827035) (lf 1062957271447273520) (lf 1827035) (lf 1827035)) (lf 1056879)) (node (node (lf 10330320810210796666888) (lf 123155772080156) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 97926681115943859833552900) (lf 81372987424776) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 66527500738601) (lf 115462009143366) (lf 66527500738601) (lf 66527500738601)) (lf 3326235)) (node (node (lf 1269911) (lf 95662612480046) (lf 1269911) (lf 1269911)) (node (lf 13893197967) (lf 8707529812508821061644) (lf 13893197967) (lf 13893197967)) (lf 16040911023) (lf 3391821))) (node (node (node (lf 756683911430455428) (lf 11274616867) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1941645) (lf 1117009263874179144) (lf 1941645) (lf 1941645)) (node (lf 138003407855819) (lf 8560090982201348735014) (lf 138003407855819) (lf 138003407855819)) (lf 136905775456441)) (node (node (lf 3422724115) (lf 8265123208911926280208) (lf 3422724115) (lf 3422724115)) (node (lf 94905178124558541550600218) (lf 778288) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942187) (lf 101167015591986) (lf 942187) (lf 942187)) (lf 1153058960071049438)) (node (node (lf 14698111123) (lf 7896134290838605381660) (lf 14698111123) (lf 14698111123)) (node (lf 1035945575865442498) (lf 93467615510536) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9150666052579048063144) (lf 9003002015344788996178) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3326247)) (node (node (lf 15100813457) (lf 138550679928886) (lf 15100813457) (lf 15100813457)) (node (lf 1728595) (lf 9002839847275296391180) (lf 1728595) (lf 1728595)) (lf 16175194345) (lf 3244381))))))
set_option maxRecDepth 524288 in
private def p23582 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x379c68c8df7013e32a227ec5391a4a0c0c3058d1d000e0074286850b1bf6346404b8dd308ea2fec211802f08a614e4692860b1a3a11d428084fd0a36143428483af07a20f6c68a838906ba0dc4703cdb90f7537ee6fd83bb104d37ee0038de717f6025465485391a4a146c0d787d50f761c943c18df78a723494181860d19fe140c27f8007010e00746f4c50b1bd1379e29c8d250606183467f85030a0213fc27e8007010e007428d850b077a06bc3ea87bb0e4a1e0c6f38ca91bd3098417a82be9bcf00bc7034ddf878e0ee46fb4dd38a1a142c212842d1bcd0c0e18188278a6a348a181c007010e14e4692851b0a7634446fc81af0faa1eec3df87250e560c0c3a08d19013e025c6548bfb005e02a406e8dd28fab0d041ac84251bbd0c0e2c580070a7634446fc8341010e007400b85391a4a146c3ea881307420f446f48d150a7e0e2428288270606343435c85b29bd314342838382860708141038ca9060633fa413c341010e007428d850d0a16209441387250e561f543df83a306b211ac212842d1bd137962d78505187b209442888128fd7037403e440d8b1616ba003cdfb0a7234942868535006e348c0118de501f614ec68883410a6a348c28d850d0a12382c5fd827b04e2343465486b90b1a16b441288270e4a1cac3cb87eb0f7e001c1dd83c51a32347c1da846b08ea3474216860b0819001e1a08ddd1c1230f4003810d19fd382e1e4802f1c121efc39588270b6216bc35c858d1a1a09bc6544e09868237741af8c3d085a043c68e4e058b1a16ba6fdc5351a46146c29c8d25008e015464080571a2a14fc6fd8e09195214ec688802f1c0a2fea704cdfb0a7634440178e0a9bf737ec6548e091c1709c45fd4e099bf632a402a8c810a76344429a8d2300ae34541c4853f0686011c00c851b07920d6c3dd87250f8e0dd41e885351a460f2410185391a4a14342848e070b160ecc68c4e078a360d6c3dd8725102614d469185051c06183435c8cff060634326fdc055190214ec68885351a46015c68a8389040614fc1a180470a72349428d858d1bf638162c6820304f6343466386b90bda08dc14385ad042a36a44124e0386b616cc700c7bf1bff210c4134dfb97f60f24044835b0f761c943c18dfb04bd37f629d8d109bf70a1c6634ded9bda1e0a6fcc3bb079237de68c809717f537d61d98df187a20f6c68a853f009a0dd2585cd1f08ea34721c3c2af040e146c28685070c1a141429f85411a2a32040308387161608b46f5c66b02aa0b62585c247173e331c07180a88607142c18182be835f06bc6f58d18835f06bc22fc52f1a4106be22f81af0f761c943ea83410a0e021c00f8017071234541c183d107421644654809517f61efc39587410682146c0438df10151117e017802b08bd06be0d785391a4906be1a0851b06be1094285801f003a3774219842d187a347c68e8421035e34541c58df508bf2e7c6f08bfa835f007c285801d0842060c20f8507002e0044585838308be034c0f381af027137d62358341010e0e241c58d21173e378c29480dd1a46162c0548dd10745379e68e84750841374e043853b0a5e14d46888d211a460d042c68de717f6025c68c8df506b61eec39287d51ba537d61c78de1173d37ce3ea8ded90a21eea6f3c52f1a4214ec6888507003e005c6f383891a2a0e0c1ed8017002214bc690853b1a22379c283801f071234541c183e301460d0429c8d2504b6007468c8ded06be37740508425187a05dc09c4de78a6a348c2c6853b1a220d042978d2106b61efc39588271bcd37c63dd87250faa037404385351a46162c6e94def973e038c6634ded8f761c943ea80870b22374e1d083d10f7e1cac41385351a46374c2d74deb8a0e007c00b852f1a420e2468a83db070537a62108d1c9bcf16bc6f2c5ed198d378e00b801100f9378600b801101e601f26efc3411bba30f400e801106b20d6c219802f1a3e2fec0d981329bbb149c018843906bd376e30f86b1057d376621881010251375e335815508c937560f781d509d61db443288049ba717941fb4dd18faa214439f4dcf8cf61a0437f4dcd807e0d926e5c1450ca2058c426c6770eb71d6c407884c9b93076c0ec829d0df60b6a09dc5d7053904d63528486810b04ec00981348107021400780829b870d346e14dc78a96093416885b580ba08b22d8c5b509ee16c26e2c81f0261370e2d1809f07653706357830c903f042c08481e68eeb207c3ba46dd89c617841f446db8db61bbc36e477f80be008a39ac7350efd36fe3be87cd90061f326dec8510fa936e639287c6800f001c0028db89b771f1c40fc85110391fbe42887828faf1f243eb472f8e5e1fba394c729103d36e617b860d056936de30085808f331cbc3cc47c98e521f226dac3490a760d923c3c7330f0d36ce2d98db18faa2144412477790a61dda6d7c52d0fb70d241b247338e661f6a6d6c77710a61e126d5c7090ce936a642887749b4f07cc26a806b09da3696076880b0e9720dc3a54da3829e054c0114da182a205340114d9f80c208b26cec1f90675346e3d5886510a9344e03b80790045192637982650535190e324850b0c85343e6898d1b0792343a689c3c3077a344a6cdc389071e2ee26ccc6ef02f20c3a6cbc05900ba079a1b3c03f06cd365601d81389b27364c60c83c71b05364e1e483c51829) (q (ReplayFast.packedGroup 6 0x1e563db87948e8b1edc3a2473d8f6e1cf23cec7b70f390036401800c8e87200c3a14835906e20d23f2c8370fc91f4e41b87d28feb212c3fa47d190961f42417c85910ad1ff642c87fc8fbf21643ef47ad90b21eb240ac86510291cc643287308ff721943fd47f190ca1fc23f0c8650fc11eae43287aa8f3f21943cf481b905e20fa400c82f10011ea641787a88fff210c3ff47d990861f623dac8430f691e4642187908e83210c3a0478f90a61e3a3b9c8510ee51c8e42887228ddb21ac376481990d21bb240bc8670dd9205643186ec8a0b205c2824813902a14123b9c8130a091dc640d85048edf206428241d58ee207523b6c77303a91d7e3b781d48e631db40ea41738ebe05ca006c73100191cb6396800c8e4f1c9c00647238e460032180c32b06010bf619582fc85ff0cac17f447189ae11c222cc4d908b1116e26c845a87b3136c1ec439f868a0e7a1d1c34507450e761a2839c9d0f135427544e789aa139a274c4d509d1397e26f8e5e826b137c09a4e85840230221b3c34906cd391e1a78e4689db07d42764e1d8b2238726f3c34d1bcd20361a6880c9bbb0d046ee4cff869a33fa27ec34309f90d961a483649b9b0d246e643e989c60fa2241c4df09050d8e1a4836286c30d241b043b7869a0eda1d8c34d07610ebe1a683ae88370d3c20d4423869e108a20ec34f08390e161a5838488d31384234446789c2119a232c4e108c91926068864887070d2c1c1437f86960dfa1c0c34b07010ece1a683b2876b0d341da4421869e1082230c4e108c1118e270846289eb137427a448b89be122a243c4df090d121626f84848913137c2444e838a7237d2193c1f9064d375e2708dd69b5f00fc6d74e818632284273fc52b0c811d3e07f82b30e9e04a23b1c4d509d6201c42c8763065605b46ea819f017a028c07c4e7d83fa0cf273dc1611cf320243acc84b0eb139de113822d0a9e0a6a73ac4b5146139ce08781389ce30a7c15289db14b639be2eb829a9cdb00c41ae4e6b9c260d72734c52b0afe399e28886408f03212c3c047a390961e8a732c5d70c0d398e1138229001e3986283820e90831f0c4204e5f830604d272ec0d501a2008a1aec34106b9396e289801b0455131626284f49cb330d4669819117e1395e72b8431085a311a72bcc590872351220fc34f083d3956066813a9ca705b40ce4d478862351a3b5c7b90ed513be26a84ee9ca3152c2c14c27984e321c0c88be09c9f174c2e885189aff2024424c84b10912d3626a81ef094e13aa5a2c0b7037d2cfe5a28b4d032a065c59f4b4d96c206445a64b598a9615fa5a2cb59168a064c5d24d5798d6355c2178d7e883f188420f4e4d869e0d242264e4b8e22170436b441f8232107a724c58d0112141412f881b0f131edc3c44e47821e1082722c0550459154e2a9854f0dfd0ace10382b29c8710bc5d74e41869e043c20f4e3f8d4e0c3a71ec34f083d38ee410873b90061cea71cc54b045138de06182909c6b1a9c1884e3383f20cd2718c5210ad938be14c8e2d8bbe176c28c4c1f983e35341c68d3c983f0e3c1c58d60981f2fec0ad8bdc98131c8419e4c039806302460383bb183d30266018c0f07723022715c38f0a420d72608c24505b208ba607c3bf1807304460783c5180538a63f7873e9c4f01040984be3848208d45f14e2596ee2e5411b8bd09c470f041de8d549c4300bc70c4e1f8c26185c1864e1d840a023c1304e1b8c8618542244e198a4a0d7a6f6c3c90a4a16341a08205011200bc1308ded06bd1f0e40187c29c2f14ec022820e9c2b14e43204e138f8a1d4e3db87529c23143c28886b29b3f15546cf43398e42080419c4e0f8e2a1b62706c72104020cea147c5cb065e0a8c061828e9c17215c42c8830864f0c9c704c715067513b626a870d09d937f60fe833a8e9f1e5c3a74dfb8d421c3c37f46878cfe1a1c37f4df9811e097a6fbc26504ce0ed23cbc8510f2d37d6020820e858f0cb41634df188be1ef26f4c02b06b50ade0118da1056e0b626f3c0970761377e2708da3004605d40f3478b90ca1e2a6e9c8071a4b21643b146a18d461a8428c4cff812e0eca61ec71b05da0cf2585c59f075e1aa428c48278a561a142bf480d812e0ed23eac80f10191f1e19286d68f07137c35886fe86cb010c1b24739841e011402084508e57080419e47258c42046415e4693819a1a3e0fe80f88383184428c865d0c8906fe0df81d70381146e2828c3d0b65140621c80ff025113f62a1804f06ed117e429873880ff03cc03f4007800e117a1c3c03b026106be2c58d18810f1a4c378868e800f14d46918007173e14ec688838f035e021c68c83bb142906be0158dfc810f021c2868509035e0d0c68a83db076506be0d78dfc86071fc44328754835f14e46928087000e2e7c1c781af0f761c943e3850d0a1237d20d7c51b0a1a14241ae8433085a2c2c1da4087800e2e7c29c8d250a36007404b8bfb004e14ec6888341071e021c3ea835d1bbe374c68f4087904e1efc39587410f761c9440987c70f06001c5cf853b1a220e3c1a0809717f6009c04f8ca9040a021c00e85391a4a37e42c68de919fe37c41c340079bfa14e469283030a02001c28d84fd1a3e10cc6ef81af06b21eec39287831bce2fec04a8df71951379e18185010a72349427e8d1f0866146c0038ddf035e0d643dd87250f06) (ReplayFast.packedGroup 6 0x20243e883929da307b46fb85cd862a1732767c06b053e03b43a5880b09d1369e32589ab1462258c52b84ab11ca029c52d82a50e1a369c493464b94ae192c1fe4e359d562842325ca3112c612ac47281ed014a22c438f833b066e249c0ed81dd05be0bac4fe81431c6a276c2eb813b042208741268e651d9e297c2de86a10dfe192c16487a50faa13a271ac71f124e029419b82eb13fa050c19682df0676075c51884ab01863b4452f85c11da605bc0b68a5114221a9471f8e351c96383c3928617097e122c3228dc307ba15dc3034ed389aa07b4398880509d13b464fe8ecf82861c1c7618a209d9b098c37786f3062207847554ecb9d561be41884ec98d3a0bfa763c48b0e4a0c3a3e9c7d310153b163fa845a90d3019443445f980da03aa0e5c0bd039617e2052c32301493b0e0fa806d1d8313bc73c81629d7f1c3474884ec9d7b00fc1b14ebb8eb21d2275cc16d033e349440384e89d6f1e2c3a34eb5897613d234fc69f072e11ca746cda105b5380e06383d8814b0c9405248679c0603a23b4c6b1091502964b18a5f0ed2295c7468a5b014a219a759c5bf0a313abe05a80b100451d8e24584890822134a052c0a50e3e07f419e892705d627f40a18319142212b4383831304a21d8a433ce8d12c6297c3b48a5711ca12b438381ef062622bc456831914223a1c2e6c69d02da0cac256870703de135440288070f56349441782ff05fa06740cf86c10d7e219c044858d0c1a03fc05385af104a1fbc3cb877304be0acc32b85cd10293a364b18a5f0ed2295c51884ad0e0e07bc18985ab1d1a3a1a3b4c76912c6297c51884b51d5d3ac601d80ba9d5f0c4c18c8a11124e05b40f583f111ca029c0cf87670e960fac5108a3b00da031407247698e421da2756c0cd1d57098c14d476994b628c452f89630b561c1425a80a50626080419e831905d6284449389fd065605b434e81eb02861b0442f88550ed21eac0cf82ff0146029c12d88e507da28ec26d81d5017a031c07c89db04960a5a754c6c110c31dac43041fb833e3a7407440a583f61c7c0524ea78a9608aa751c53306c13a6e0a28162906305ec24447018aaa0e120fdc1fb146220c438a8a5b14ae1c0452f85ab09523a6c74381ef0646258a74dc3131d1b201c4178e9a90631c840fd46df824606720fdc32503f517e617f825b053517ce2fc86df0be507ee4d58a5b1442159c518831314be1c142d58ea30bf220c44178ea712c607ec52b84a90d821a7418d8a1083f728c451089ab14b6159c52f8ea30b561c142fc8831105e3a9c4b181fb0e0a0c4c18f8a110d3a3a343604ea794b6297c2d58705062612d474dce9b0d813a8e2d5870506260a9415088e513b60334191831912c6284425a816d0d3a1b0442a885d0f5620d417f8ea30be13a960f989269d47096c2e3829a9d43033414d4e9f806e083a74cc0cd1cdd3a5e0cf8e819ba63a1a73ac5c906d60f62705c04f0e461eea6eac1ff09e92c2e01b8e708eaf34943ab40a5864a0292522c1fb09e9029619180a490731f5441c41659c0603aa052c96314be39d451089ab124e01c44b181eb014a297c585816514ae1c1c743880b0e960cf40ed81fd11ca03ac06280c304de28ec4ed82918bc20a6a0b2c0a51d0904862e7829081fb14b41b040a586620b7c4b18a5f05e639d451089ab124e01c44b181eb14be0c4c6ea8a570e0e3a1c4048805100e1d643e887ab0ff63494417816302ca04f40e4814501fa05040908123033e292c522866b1d2e11a41b480a506261a5c35f860d05fa3a026eaca211356297c1898e99124e258c27a8e0b010a3752705c07103d612e45288a3102de1a6c70588e5014e067c0768e9d8e961d9a74cc9ab1d3223941898a311c163a6e34e8e809d3326ac14f82a513b6296c2eb827d04de181c14c85618a5e39421c8c72f0f81029645788ad146212b438380a507260e443918561079220f431786c29d2f0ffc2088a510d3611c274ac0c50e61382e1f883ed14b628ec38285670b5617242f88e0b0d813a4e7438e918d823a3e41788069d1b123427a4e8b8f121dc2744c0411ce314bc1074e4982f6294271bc731100938ae028805303cd388e006876e9b4b36942764e2183aa206270cc0e90bea380e3a6883a80f7005c03d4b0b86260cf474281e903b607f452b88e50e0e12b4738825b063228440b6869d161537e606280ea9bef1c1c6f4c4ad1d0d37565228123186530462eb829896173a1c17f87b38f662042435c1190c420afa434c75902c5219e35f85230d811d8e0f7876290cb08147244863982208aa42cc4d51ba9215e1a08e0289d71c2c27544c589ba1312429c3c31c4521461e48e20909700ac7154843865e38da41fc3411c3120de1a08de8901f16446fc4803869a37da3f3c71d0e551ee61a68b0a8a0300c4280407f806601fa130c20504c1097e102825e874b0d141d2437186860dc21bbc34306ed0b2619682c8842f080c10b421584060852148c32f05210e861a283a0858b0cb41624293865e0a4a15ac20705690d6e1a0835a86b30d041ac435f86820d7a1b9c34306e50dd61a1837486f30d0c1bc4409868e1022207c347081d102e1a3840a88e7135c23943d789b60f5a3b6c7b90ed91ece3dc87b28f4f1ee43d3475d8f721d723a6c7b90e99075640781d48ed3203c3b447b7901e1f9a0b9c7b702e5))) (q (ReplayFast.packedGroup 6 0x136c06381d49e4301f478fc01701750dc629f83709e3b11d44064f1b80ae0e1278cc08f0b220e8a78bc08b01593c562cb85c49e271474788c5ed0b5d3c3e04480ac9e1b007409b4f0b8a561912784c1b31b293c1e30a86d10c8d0dde1c6853f009a0dda782c3890a7e38c2781c441021e04da01cc0390fb53c06306862e9c8f18547234eff806e3bf629c820e9df701541134ef986561a7440a4ef792a6288c18a8a008c3f1c5c2bd86068c37187c30d46c18d3a1b0277ac0a703da067a779c5371b99087614d829d04ce087428c4ed3818e3b4a778c6f10df6181a777c651028a116a525c1f5018a292c277477f83ce044c3bf4eed82c21d6440484ee94431c1c5104eeb8192032c01144c7898e1c645224ee982da1a7417e4ee78cd20b72772c32306750b2632c814b05913b8e0fe8ecd85e23b32770c4ad033d3b7e0a2865108b13b762b48dca9db707ac76cc4b50e593b3638d833c8e5b0c543964a57862a295a765c4ef1d821e9e3d388109d93368c2334ec58942126c55e4ec383de05bc24a8e969a830b946a04ec185ca050c32982c89d7f06540cb8bdc9d5b0cac34e85c910293aa60aa84689ae7194433a4d4182863a3a08bcc0310a635041e48d728227045c08981e69d4b105c2674e959ade30641de8d4e931b12a4255849113193a4e20884609b27364c6a54987895212ac25189869d1f1c2c71bc1f31d8138d617587e69c1305e418842c580da0b12493c14b124d161e30b86448b0b161428385868ebf1044232419989aa051471b84ee81bf05b419581ed1c12066406f80e30ebe1d640ae4e098eca1d843ac873101c205726fbc5310c81276e2f089da9bbf01b40b14da78e4213d252fc1ef1bed296e34d86c094af16ac3964a51806a01f20a6c14d05a9292e1eb8a3b8fca202a518c15508cd28867438e8f0d7d28463d386ec93fb1c1c749421b853a086c11082f28397171c0e549db81b20a724d5c1431d29258e0e780ea924f196416348e5803204c2458c14300da058c0b686e4915f1d5c0cc47e39d8a1f8a456c76d0fd11f460bf81e68c930bac19e86f10de619223ccc861033d1cb60b6869d1d52067a372c7590ebd1b8e02585411c451aee43086be8caf0cac3d5873105fa04f415782d88c971ca4409464984320a740f182da8beb10446eb40bf863202fa131c2630523036414845f3815213b63a287c488e71ca43de439b80ca08442ac8258860300d4715802285f300e41b142d1830a0c3a074c0c501d102fe76682630676075c0ed8eca817b1fc440284ee814b02fc05e80a502ed090e297858282ef1c7c6fe417582ea05dc68940bd8fa2295c7528a5b14ae1c3451880a5017e090c1588a5f09523a1c403882f100a1fec3d588090eb216ac0fe833b0dea1bcc19a82df116222bc45680bd12c602dc17c89db019a3ab414d829d0d26284412d826500ca092c02a869d0d76249c17982c105a2079c0b3817b02ea0c0452880230c1a11cc012839b02c6050409f82b3079b1e6439642f98e1a02941588a5f09523a1c404875903fa0cd416f82a113560bac49389fd02860f3407c81e1037204740b040bd8e1a029405f82b114be12a474388050f5607f419d86f3017a276c0668ead0536284412d818d82da0be205ec70d014a02fc1588a5f09523a1c4058835100e1f7c4048759100a16ac0fe833b0dde0cd416f84d5065e0a842e589ab0be20bac49389fd0286063439880bd079a03e451080a3079e0e3c0b143cd80ca058a0c6c9fd100e20bc3ef88090f4602940b3816f02da2944508830f055e1c94163848b0dc60e54360818d0799090e52b8ea514b6295c51880bf09da258c0fe870d014a38cc193833b14be1bcc25485ab1d0e202440587a3106a17d42f986e90b92172c51d89db019e0a741218a2089db1c342558e87100e202c417883503fa0294158833b14be1bcc2d585f50dca17242e586c11476276c18a80cf1c690be618a8ec8858b050c0b142b183fa38220dec745105902fe0528e0d0c9602947248a5709aa06f44728da70c96029445888af115a296c38682a5054626ac4ed81f91c660c9c19d82df05d6297c3798ecd0c9227f44938a11065a050c34e8ec314620fe425485ab01b213b475f829d10122014403880b0422086c3d1882f106a0b2416286bb0dd2196432b82f9056217c452587310a3e15b46ef80c1017e20740128722837b1f4432580a51c9206f276bc3bd19bd3b5633186fe9da7173c1eb4ecf8d560c3c30dc61b0dfd39260fc87818e3e0cea121c5671c9226aa0dec8e51b4e06f452d8a570c9628c41fc8243064e297a121c0d90bc20a74108870d014a12a42d584ed1012202c3c087a3106a17d471986e905be39244d5892700d6090a724c2df042208644fe892702860b2270cc6f30539369e05281f51c1a295a0dec9db014a38340de48038b4209b2147c6af062106f652d88e50c96295c386832714be06f405188030b5628c20dec32714be07e438680a5037a0a3c27641bd814a12342498e4903790a3e2e5880510161e2c41a828f0bea096c2d382829007030c2e58e188c97192c3e8c0a51c19192e6d385e50c9626ac518896314ae12ac47280a703da029445788ad0e3e0cec19b81db03ba249c179806b1d9e276c2eb813b05360b4c37f8eab14223b4452f86a50b82200c732855914420fd41f484e906d2) (q (ReplayFast.packedGroup 6 0x158c7f750458f9a3562164c32d0cb22844164503b8e96039273ac1d7090d1f8e3f183d88ff3051481d83038606058a3fbc14f08411f960a1836b0cb2116c3fb87f90fca1d7473a81c502c5410e6238c5107123182820c369146140ee0a2903a8e4f050c163445f80e6117c393503f855e0b1a81ec70b206d40ee1b5865108b540e64178846a06f07cc7654d9b8e1a13ba457c1eb115e0582419c7091065307e60f8d9aa06b207c0ab50338ca60b9433b4d0f822a079a3adc75b02c52ff60a18bf98e1a38da5fbcd0f17fa2fdc1dd8bf8a0631bcc73e502fa05e2efc1de8b50a05f0eec5dd43798a860de2816c3bb107d40ae0c2817d084140a640e8da91ab13de60aa82da9aeb006403e4d598a863de2610cd7518420ef46ac5027822a0c1252dcd87182e0f246a64799822610820e1c16f0f32296a0d1cbc91a9e0e2c6b141a18342070c0d15025891a369a811c1c9033940860b5800ca03f12b452f8dd3034540761c180d5052d406e80880610bc23f32000c00106b540660be8d129907029445b82e511a52e8605289fb05ca24925b3cc83174208dc5b34c83848208d46415017983e2dfa80ac4b91b4d404e43582dca0230184115484d8ca6213416247758a823e8c3ba856a9b372f1c6cd8bae860b0c1415f4c6d98963f24636500f8de61bec348500d8022005c0404e218ca6050c710500b80aa014c16e50098e16401e0f984ee9b5b36b410a47cd8efa1f3427e5005850e2192801ce291e591f4e3e984eea00306d40424ff383de3fca7ffc3ff01793fc67f88ffd83c603e27fdc6711b153fe60258f409fef044c2114ff58de61bec3444e25848238927f9cf9309dd3fc628485071fd603e47e180cd0bc502be3298676815702bc00180aa9be300ac0398df1106d2f4e64f823517a53fbe3848fee902f194c40b86769fdf194c419c5f10cee21244194fed819a0a5a7f5c1d703c203e27f4c02b071e012c7d18f2700e53f9e0fb81b89fcb0f7467f4fe389f63c4a7f0c05707053f7e30680ff05693dee7bd835a9f9f07dc07c4f4b908a19d239ec04b0f761f143de8da90e7a1ca47a5421d9c5a08720ccc1f30331086e06a821a856f145c15b48578a4a215a317c51f0c5d3ece0188fb29eff0eec7bf4f298a3a3ca2770c1ef1dc10b160f882c49f7715147e74f8f805e3e3a762c5211f7537660168dd88d3f1254762417182e21a7a275c4d509d53c1e21d8f069fbb1c7c19e421f82a2087a774c3151dd1131638984c490a30d04428484b8682212a407c205101d391e2208e469f4b14847d24fdb8112163412f4fd988ea0ed2099c041026504e640f8138946319ac5184fd78a8a151c37f4ee583f23b92163c653058d0256297825881230254048829a9fab3a1c51d83d89fa7007400980f5036202ea7e8c5130a1a15f27e7c5930a5214627e6c54d07053f2e02d81e6843f087c16d4fc9886610e46334fc78a820852585c25516153f1630d82be9f87138c06781e69f830c9415845d98bb214626d3c2011b4d3efe04e847d07691f4626f87d09f7b07bc0ce40bd8e1607cc05e8ede9f770e247364fb98c2e19027dbc539048a083a761c70b1d853ed612880809f6710bc7c74fb1848e3bfa722c24b1c893c9e6d487369c630814143880e8f9f1cf43e74da583ea36923b5c2050a3a3c9a0eec6f503ba0cea376c76b0dd911ce2398e3085570a1c1554faf803a04e27d6c01d02613c462c68f109f5704340984fa98a760d827d3c4dd09c60fca276c35f09da02b27d2c38f106d3e8e2a0804b04760852456c75502c511be45683d688db11bc2368e209f4301540404f9f8c2e3e7608682be9f37094474f48179092205a7ccc6d1099d3e5e027854306e93e560f9870b1d0e3e4e6bf86769b970b9c6e54f91945a255424a8a2a9f1f0ef41af4f8d8a2a108a093c1270f893e2e04f85a3076d115e30b82be88ab115c22a83d507a638826dac0451b6907960f281dd0a6600e46e680f8907320e42fb4f89850e08527c3c10d1c4d3e1629a8e9e9e9715ac7a580729f07165c1d74f818d6206141884f7f8b163d162928f448e0301843804f7d8e2e1a427bdc4730ad53ca61208f289ef3013c10a4f778b02160c2ea86869eeb152c7ae4f738c02171428785950b261a1c79f4f718a920e0a6ecc1911bb13dbe35284829edb165c1d94f6b8a1e08aa7b4c5a307693d9e04583c301513d96264817b09a53d8e26484d31ec305ec2454f598116162c7ac4f5f8a7e0e3402683749ebb0b2c116456d8a7e0e342b64f5b8eee1c9a7acc3c307413d5e16582bc824f1d4c0934f5587920d6a754c66b1d513d4e284850707b60e0c7a8c017076536ce045858b078636cc1d0479184d2060418542ab842a0aac3c887789e473c8c40c4f4f8da23d3629886468017002c15a4f4b85460852783c5311e0d3d2615a879d8f3a1dc239ac7350f893c860198f209e8f004c00e80ba9e8b0d7c70085ae9e7f14a479f42a9850e0aa2317c6710c5d01d61c680749c7701cc71d856a9e8714fc2b547d78fae0e827a0c02b06ba37c40394f3f8c0215f279ec7cd0edd3cee28785c4826706d40994f398eb6058279bc59719fd3cd629886d10c7d3cce0c484d280eb013403a4f318ce20292797c5150c813cb604480a89e57168c04f826c9e5317b42b5464b8c9615b2793c58d0ee53c9628783b29e47) (ReplayFast.packedGroup 6 0x20243d1880509aa16a44ec89fb12c20cbc06181430e4e1cc413d8271055e05b41868a0e8b5307d482a880910921e8c402870b09aa0a8c446888b1296272419681431a8240dc39380af1dda038403380691f4603fc39890210ef90f3e15b80a5116e0bac16f86f31dca028c11885c7079d116e16386250f8e239a1e7c1f320aa201c3ef880910921c2c45f88d311c623643298143206e350405785a90956116c02585630bda3d041e744e98b861462049c5d11fca170437c86f304f608241058e4b0db202ec72780931046185424584ca833707cc274819b209d07263858eb914ba283c0e489609d730a8c4a589cb1d722772856c70b117e23540e488e6a1573d1c1c3411982321082854c4b51de93ae62568eb886f3013c1bc50a7806601f2852c7071fa9428e1928e0ea143007c05d509f91a622fc46e906d11cd1f1e37c86f30f8d427649282a31221295e4a589cf1396295c4ee50998e1207ac47388d914ae2352849ccb9050e3262846c5fb211942464eb82a314a93e4e38581f31f252f965f080e316fe0a1c5b84be197c20a1c5f2507198160e3460b5067867a076416d4f1f801e3c7a7dec9cd11ae0a8c50f4f438df21bec7de4d0f87123d0a182c6fd0df60b740f38d0f060941967e085c4a03314c42e24d0f8dfa044468742b7856e1bcc1288e7c8fa7257c4eb8a59147227e43e98a0c8303060480c409b8136426a3e9c1eb065e05b434e865309b63c8a1c9c7d307250ade15b86f304fa37f281cc3bd18993fc637c86f30dae4244322417194a628f45198a13093e05c220bc4170915122626c9038882f122420b84d2839305b40e4495d9a4617b46904795809a012c64842b7856e1e541058dcc8f2b0adc3ca909903fe3fc410487da8d3f325c1438cb6856f1e5415b820b20cd11be237895d12be124c4b2446f8d3e28ac2558a4e856f1bcc15b8ec91fd611bc0fe8fc288df1bcc2378dd521251f8e6998d27071e2e8a237c46f0de60ada237cfc10f2a1bcc2e386fb1d9242640ff83ed01f23fc42f180cb0c823f342338ee51cfa419416f8c1f0fc611bc25c80a5144641c450c905d142911be23787e2a137167413650999d923fac3ca81fd212f3f0c1f9509582de05b450550938f2a0fca83dc1f7016e03e27fec54d06fd3b260ec8ffc80c7032c0a8806288df27342378a1490471be437986370dad1e563798795056f09ec6fe421f843e0ada324c6491d911e562e985d50bca037411886f30bfe07f407c80cb019241f48419065055a41ec3ca88230412082c3ed8c1f142a296c74a851d0ad63d0c2a08c90817b1c2c05e50918df21bcc25f86d8a11f0a0c187826ca03f07bc80f508d8a52419a845c4b509422a82844c65113e9421e2928df0a10b27747018a3ca0f71be437e86f320f5420e2cd83b2a103185c70a507f801e004406d507d80b60e0a0a5c70b03de052a83dc553045d1f8e3f18910a0f30e3c5a54deb8df21bcc18e86d70f02185c0eb8e3e9a37346c36049d19bd621ac23446bf91ae175446d85d30b8e1bec3fa86bf11bd223e2e985d50df623444ee888f139227444a58e4f20da274c3fa89cd0eae275283bc4a9092628aa770c49502de216274bc2e513913a062558e96839312b47408ee08337201c0e48d25033541d60298156a0e701c43fc507193f6258452e8a4320db1c0c836506f82462552836c1eb024618ac79c506b8246268a81fd0250d810ffe0a1903e817b07cc82a880910921be437d80bd07fe35ca834c2e507353e4e82a86511f25418e369864694770dac51d84ee90c3129c09181f100da13a483188070392218251dca3b1c05178e28885150bc53ce60a186531e710a361468e8782da1cc25a6c2d905ae0544115439b83e641546bf839a87ff0ffc5a6439b8e160e6a3cdc1d706750676259819c858f07cc26a865302860cb438484ad1d0e202440287590f46212477c881502c20b1c76086770d2e047c01482b50096158c039873b0f35408e0f58e871012201c3ac8d2520460582833c5450af941961758e7c8bb317742ec414b89de052c404475783e21d5a831c4a7024613a4830ce7902bd417e6238c5107162d7a73dcc630bda31826e4c2011d9920ce6918d1107922fea0a5c849029618946b945a98aba16a44194b4d8c4a188a3fac4130cb311942308153070519261a7834b08c111661758649043237221cdd0371a820e6c057414b8cb2052c37c86fb0fea1e8c22c445b83e6048c73d8b4c86df07cc82a88090fea1d64328814508b63a3c0b0836f005201ca22cc459124e0ffc1578622a0bb18ac2d58d8aa0b71c1c25484e69fe71c2c7f95059879630123fbc4670fee11827dec48b03be11a2430cd251f791f8e48c891d12422454361c0c70d7f052c3f1419d8d7e21840ce46798e061b0c33c4a1b8c56268a237c32f142e27b450d895309b6031c0a1846e8fc70dac32c87e288df0e5c0b781eb08dd38de0a187071c6d40e634e82c88987130c418475780da1fe2361d0390d8505763ab815c9e733ce433a465782da1a7432b505783e6415440488490e160b7c17588d31a820e340574e9d8ca63be20d0c0e51d3a068282ac70b09dd414e3aa82c4a0a30b7c19b504f9cf613a2826c15505b9412e4b08123148541260a187591092058c12080ae8d170bb43455047929e048c4f947cf809a0ddc3e780729fdf)))) (q (q (ReplayFast.packedGroup 6 0x136c45840bd856e062c2ea808d1c6a02943f382df0416236c2e985d111a62344438909f018e1afc28c408d811a248c046895f0316023408185d5017a296405281f10de6171c37d814b05be0b9419b833d1472275c4fc83130632076426d832f02d5052e0c5808d020629642ea80bd014a07c451c84db0e061bcc2e386fb13ae0cbc0a582eb066e0cf4189831903b205ae50682d902da1a74157886b05fa1ec43db81d507b205141b48ea91491052e4eb832f09b61be437985c713f2050c3e983190676075c18782af0e4a1c9c3d287b703aa0f5c0b783950916293a081c08d056e2382046c18b011a02bc49485d50bca240452f88090f4612b438381f50de61be42e386fb123a21cc43a85cd018a3f5448b836906320cdc19d82df05d6075c0ec8915061e0abc392892708d22482057c2b7116d023614980a50336062c2ea814b03e6415440287e10e1613542e3894b12ae0cbc0618a4b07b20da4057894f05ca0232057c6f30b8e1bec1758337067a0c640ec895105b23be443586511d52256a046c87b10f207cc82a880910921e8c402870b09aa253c74e8653028640dc39380af05ea205433a87310a821834081869b0d3218a404681730ee1052e0f99055100a1f843d5870b0de6062c2ea85e50df2171c37d816b05be0b9419b833d0632075c0ec888d065e030c0a58a4b07b20e541a28369056a066416c42b5912a17344f5416b83e6415440287e10f561c2c379818b0bca1be42e386fb0736031452583d9072a0d141b4816b056a0bac19b833d0632075c0ec888d05b20cbc0ccc2af10d63ba4754848b141242540cc42b58b8e1c2c5258345072a179437c889513de17341cb89eb13ee0c640c28ec682d707cc82a880910921e8c402870b09aa0cb432981431a8240dc3938ef90cea1cc403380690406183408182b502d60f321cdc8090f461bcc2ea85e50df2228445185cd140a0c6419b833b05d6075c4f883ff061d066e4b280a50526062c0f99055100a1f8438586f30baa171c37d9085147a27741b480c5065e066c16f82e5066e0cf44ff831903b2284c16c816d10d606647548a4c8337171c38585d5147a292c1ca80c503e6415440284d50df228cc05384ab072e170c0cd8a5302b21cc40b3876309163ffc526436f83ae0cf2149c2b7014a239c45f818b0bca08c415687930e761e346dc87ef03e6135437985d5056e1bec0e4880505260b7c641833711a2236c1898319018e195c46a42938baa234446d80c703e61c2c0e488050fc21e2c25684d50462171c37d90a507ae0e6c1b784fd1d960a4c4698e1d05d60c5432b439b86d21c2c0f986f30b8e1bec82b8a3b066e0cf41cd88df063207644e888d28eb7013c10b418b8de63b940c546df828a1d6c6b9418b856e1bcc37d818b05d60cdc19e8e8506320c940f481d905b20abc3b086df12960a8c4b046df814a1b7c52e8a55141e22a445585cd03911b7e15189dd21221b7c4e54761917e029446a88e711c21b7e77487b303910b1e25986de83931c0c6f4418b856e08c40c5831306320c9416380a5213a07244fd82a3139107260e4896113b2283c52e816d08b61d848548a2e83930a8c4a582e505461c240f881c92122369c24689cf014e295a163c8b711a6238c2e382c68b5316ac36042c7814a320c16388e1117e1c2447388d111aa116c4228855015e17b481f42c79a8222fc16388e688b71e7c3d58ec1050e06321e7cd1b0319062e706818a851b076427a418b8de641441469091051a427414680a50de60cec0eb86f9031609cc18881c983ea415440284d50b5227ec4b089d9141e0cb40a180c31d0d062e0fa9055101221243d188050de60cec0eb870b09aa1be42d489fb12c2276419686530286350439380c30cea3bb407182af0e621894187818b0f8e0722146c2b711c20adc64180a5046222dc379833b03ae07a437c88d111c60f3c139831120aa2014197870b09aa234c45f88d502860a3476543cf8de60cec0f490551012212438585c711a622fc3298d4108b619d2070c4bd1061024e3798ee5012502f606280c313d1024e2778093017a248a049c4ef014a0adc1e780930baa02f437980e10de6296438186f90b8e27e40a187d304f609c43cd831081c30bac07043cf8de63b9405e82b7079e0c947069091064a383447043cf817a0f3c84884ef84f638321e7c2b7017a02944708e0d0632028c6d3848d116e238c84c88be82e3164c2e240bd8de602f4070c27b066d02f613886f904f61bcc19d81d706220adc27283cf1dca024c2e88fe50416082417582df122607d42ea85d30bca029438580a309de202c3a587df01c202f20a5c8a31142173450240bd81463d1c05d82b9003e14640fa870b09de202c3a587df100a1fec26a85c7029622341978e9d017a21cc43a85cd122d02f638584ef100a1be405e81709d3b253c74e895082e3139426a84ad03360564398909502da1d8c504414b89ca1be44b289ff02e2052c3b18a4c92271bcc77283cf014a139415b86f904f609c419d809303d2075c18880a30de63b9445f88d511ce0c54856488d929622344458ed113951f7e0fa80e50b8603140618912812708248508092879f029405182b70de63b941e78337067a0c4c18c832503d2072485645c38e1613bc747880b039e40ea1e7c3cf05be0bac84e86f31dca029437c81f520aa) (q (ReplayFast.packedGroup 6 0x3dde29085271b1115fe28785090afd3ce679c8d3c9ee728c43f387f49eb7393c30342159eb608527b4c02d032202b26bdc03704aa02025ebcc631a9e10bc6bd46c38b9e1b0a3ffc7ff17ae06545f44a9b92e62a6c2568a969e9308140448722887b080c21e483181c620c22f9c5f3106d3ce66b2842d1abd3cd61fa89e907ed36b66d6825e9deb1c7c3034eed8fce03646044a21895a07bc5104ecb83b20cf23fec65f08c11fce3fe87f29d8f18ec31a85189d73177c37f41838a920dfa0bfc18302fd3ace19187809d3b14543234e8b82f607e40dd4e879e6a2cda702c1fd06691ac62b18b32861f076c7ee4185830a1ac418746bb904a3812163c4b30d760b1a1d2c34d0a620e92261c4c3010905fe0bf80229d0316445974e5f962a10b42198b2908ea2cba725c0111f592136172884c9c77078c2344769830a1da2711c6a90d5a14621c8c527072138760088fae8cc7151c33185189c0700f4107400389b6135c0014591886e2baa1d2c5970a31023e26d84d7011e16441d24deb806e3ed21cfc7171239000e3e58db90fb21eec1cf800306b537a626d84d71bd120fe2198b2e896f135c26a84b6872310b41ae839109ae136430584088d6f135c26c842d0c1637ac41f44b78d6e12da6f5c39108110e7626d84d70b160e721b8c4db09b20dc26f4c08b073d377e1c88dd189ae1364080840a9b9701341b94d978e2a0cda1d1c58b074501ce01380728b5b1ae429185ac8d7f081435f4d738cc21bfa6a1c5b91d65346e0f8806b1b95027e04f8f68981301846044c758aea15bc28c4c5b9b2e08ba072c1cf01c930ee13e8e0c986b30146058389182d27a638f8e0d13d209f47324c31918a01b44844c2f923201ac46b4c098aaa0e0a601c07100de22da55fcc1f13392a56333846694af143c284858293d3175c74289e91c19294e30d82ba9497288c4fd8a18947725140358902941322cc4fd88a4940b31a462683b918ad27ee31580a481a3370c06883b293ef187430c86fe8a6714cc3ed40d181a20a6a4f4c26f0a5e27a24fac54b045927c60f581ed117127a614c829b00b209342a589c905da08b24ebc8e9136601ac49749d18c26184437f49c9849a39424e3c5390c8d04860638120938b1ba433b495b8a5215f22ddc65d0cb61462274c5bb09d1255e1898e0c924f19ac0aa492183fe302248ec65f0d11244e7b38dd11eb1236e38d8e7c916307c46ef48ab80e22fe21d4c3a907d122a632f846691472e3c677838f19b1215642a89b691430dfc7fe88978aa21bfa44acfd70af9223e3908ee4911b1c0414e85e11ff921ee38c84f490f3158c4d441a18e12068243ac5110af90ffe1ff8cd890e7144483e47718ee2336c67c8439186921c666d838f172121564e3856313890d8e1918dfc8087010c1b148538b3e0eba2bbc6f90dde181a149c709052505560aa8a311bae1f9c80945718aea15bc350412b8ae215dc35041258256001409248398a52143c2ca86870afd20c602685ed0a3a090429f838d1c75208e7b28fe709a51ffe0c98197185d0f5e0d983d68e4f0b9439347fb8b9e380a261c6a509851fd63358f788fcf1554808446d89ae11b222ac4db08a91dfe1a5877e840f081c7a447df8a523dca3e9c4e31eed153e2a7901a8f6f0f847e647b3846608fc64a47b183e641823d2c013003202023cfc479030d1e660ef84868f271ffc3df449f893e12ac55d47718ee230ec2198c308ee310dc21a8ce08ec7033407c47619a4208dc64047578a9e08a2376ccc71a4209045cf46bf8b223a2c40746759fd63b2484b4657970e332411d8c748c43151429785808b8715a42b38abe88b7397c7b6443d809e388a20bc287082b08ec7f443ff99e610e461943d7807610f473943cd885a3dfa1cdcce319b20e2c5c7439799c62e3c1c68cee872b2e3c677823b18ed0c86294858085fb15a42b38aa88233188408c42d199c633641c48cee856f125454a42b585ca3ce2149cd9b0ac620e20d0c5630bed066e37d854d0cb23ff20ccc6fd0f31062e62d842d189105ce6638cef0ce233ca0b5ca5f0f6606320a5c17f082d045e26784508207105426940bd87163012057c59b07ba0eba04dc1f5017902363798ee50119024e601811710a60f2c1e38d42811b062c04680930b820c94141820b1c1a1be485185d50ba617446e180af2136026c00f84cb10461462057c6f3064a0cec0eb833705d638342e08deb015e38fc01082bc817b029c74040af8b82174c2e886f90642082c72580af0a31026e04985c10df2082c72582831fe2026c30a848a815f1bcc37c86d91046185c16884ca811b02bc0c5808d017a38d470683130632244448085d5065e24a405285c70e06247448d8915122e136c25a86530d3a05b43768ef4815f02bc05ec08d031638d470687e706320b7c05e8103014a052c2ea85c70e06255c4a9894f09b60b1474e875482972594081c2b70316175404680bd014a040c3f38e0d06320c4c71a81f105be17542e985d10df6082c447832f0186052c0b9816b13da01b44f780a7096a06820b5c4db028641b406f816a82e7136c38181f10baa174c2e885c70df6048c0b5816d0d3a38844f68897208e1d5c28c87f513e905ae44c8a01140e14643ab87f51411052e50289f1142e116c82941038fce0b7c70683191c6a07c44ee8a3d1446284c4ff832f0186) (ReplayFast.packedGroup 6 0xb1a504c2e904aa006c00a807d05d20d241a580f3186922d613a8e0491370d241a5834f1e720e246bc842d1b1115ae21285170a1a0d3c323856a881f136426b840e91130d5c69347a98e3637f22d8ce950b6234fc1e18c048ef71c1c77045b187761dea1e6c2df20350ba63d488b506920d341748d3f079a0d2c60f85131e7e353c2c5850d0afa179445987a9069e351469e833f0492323410185430b62354430585231bc916c617483490696307c45987a904620f342898f3f1a9e14342be85e5049232344448d3d0a2e008444d86b50b6220946d4875b05820b0c15e8d0291370f3428b850d0c8122460ad8c46911322cc1a482e91a22094c1a487a9069622221e6c7a906920d2c1e68889983e22d21e6c8b306920ba45d7834d1a7e28241298249191a0d5c693827b04fa09bc6028d4f195e009c07183cd1ecd1ea61748349069a34fc1a5889b183e1ea430081a30786301400f8015111205dc72480ba91130ba41a4834d1a7e0d2c44d8c1f0f5218040d183c304f630123d4c34b0692226c60f850d0a2616047e887a9110f37241fe47a98a1a144c1a583491136307c2c08ee31fa10b1e163889085d30ba444d477b87923032174c5170a1a0d241a5834d069e307c174838b005635746af877b0bca18040d18f7f084a3ce42178c511d0615ec322477b85d20e2c1a58a090692307c7e8850d0a26160412983571a560924648827d03460d2c1a68d5d005609ec1378c0b1962038c1de9002879b38a47ed435786260d5638d833685d339141a58349183e0d345dc8bbb079a0d5c1aa88b30462094c1248b9f16e21d6c3bd87790f5237fc44382e91fa1221e1a58349183e1794300840d03450f361a68bbb069e2f041a58349183e14342898887046216042f2860103460f347bf8e831c862d7a443c34b17720d2460f834f21a2092471f8e5b1d52430c444836b110d43461a68bbb06962ee47228349183e2dc43ad87791bfe43442f286010346395e2928e56a1a30d2c5dc8b710eb61dec3d48349183e143428985811fa2094c1748b9e879b0d341a78bc117760f345e54e578b160eec2d742e98cde0ba2722c5170582008415e834b0692307c2868015041e38fc129834b1c8a0e2c6828d1505863242722cb99173e0b0c5b84e3f8036144c6ccc249045928261a4834b0736226a459c50d002a083a453c349069a0d3c69f842d1ad122667fd80ba91270b1c449487d8dee1bbc346475b8a861d6a39ac7351ab121de1a4834f06c7395c6a88c65085e35f2163ce3f06c636640fe80bf058e383419d86f31d42096c43b887c858f00540fe801b0a260b1c7668c3d045a3fb413a80810d2521de459889902d6229a163c0a50626145c2868641002a008409880bf10fa22cc44c88770d3a1c0c0b68e4d03d622cc50482c7114936667e08e3e86c738fc286801506c6116410743638a2603341b1907b1ff61bcc722829c86370c6c6cc50cf9ff64336772871b05e5432e0fc8ecca1930c9470650c78dde0cea4fec69d13f938fe8618f348f371c5418e879b1c7d4316053819ea18717841a5834d01b20fa236ec0d90db936666cc8d9ca1830bb419b50bf85da198416c81d9187942f628385110ade3d6a20dc61d08351e9e0f981c90f4e1c9a85dc4b312ed3f364ed8fcd05391b2636786c90dfd42e62988e2c879f0c541e750b783fa30f27b6c3db1ed9260e4fb8420872715a41c94491892212ac2518982a16b015c01b808093fb12b40f789fc9e37154432f8f1aa16711fc22750b18b26165437f509fa13e0cea79dc5071e7542be52189a3054a2372716ce2d0a32166414d504ba0962492856c9db210642b2797c5091e5d42b66e182988c7318cc31c85189ff70c8c7194fe59ff6361a3dec71b1fc91ca663184391b1515ae609842d18350986017835b0f7a1ca42b5854104c2325a854c5ed04c13f1e143858d1f8e002412f50a584a23bfa801d0031fb5428626984cf08ea1132752cea509a5427e0ed829ca13b033c06483b2a13732041438ca8a13300bc29085411ef53f8e30a83a485ef175c04642618f7a1efc3948dff1fc615aa005c2f700160982777c6d120310c0e0a283031ddd413601b807c9cd7197c23241259cd60492335c66b209911ce1c784731f49425e02683471b721c8c20383769fdf10ec7f742a9846e17b47ed87850f1e0aa27b5c3b520da3daa418c027106142562cf847b076942461ed8c08a10b15d42dd506d813e0a441d8506181320f7c1d85057897a021282ac47b10a5414e1168e3900b20a6a7a9cf5307b61f6c00780111e4a0e0a828c3db07053fbe30a8475084112861728fee833f05b418a819e838712840e14e9d8a123a7270dce1b0c813f6e1438fdaa09f14a430085c4a07f11d4723503b8a22142c2c14ed5864a0cea270c4e11da940de19287809d67142c2e241c583f23aca076c4511fb21132073c0e7038a03b281ac32d02861db2810c3191c19406e38f8336a0271a9c7075011864a365a2d4c7050b513ffe38f8e7c9ffb012c7f8c521071e3d0275bc0cd1fda0a6c0f385df0b69210e28385110c8d084e15282130186172c4218eb701d53fa637c86fd0de63f5c4134fe585da19843484b4d8a1e145415f8b4c9437286c4d64fd5944e27ec5194fb58b2e0ed27d7c5730af214627d6d03503cd3de637b84689b23149429085271b21))) (q (q (ReplayFast.packedGroup 6 0x25d2247c495095a2a8a0f2c1e509ba137c24e8a328783079426e84df1f210ade1e084a7056d0f064ba848f12e507967d381e509c6137c50883af1641079627184df14220ebc1df83b903ca180456d8daf163507961dc83c10dfa1bd430381e504fe2b620f2c4dd09c607941fa4adf99c62962508ca110a1e14544594a118dea2b7c56d8a1115ca2c9c1dc8b1a95cb0f141df8b129423142428a8daf14212b6e56d8ae507822c9a56dc3cb077e2b6a56fc4df09c6379c59c83cb15bd187e32e865b0df622cc30f4c3588f642ca03dc01100f520f62978c348017183429186b90b1a18c441e87ef0f2e002a672c52b0d0a3ee224ed077145a12745274ce3a116257a66ac3cb19bd32c60f684b5218932460a181450f9931d6298906298ab14ac323405f80be3f2a628c3010375035e06b8022817302e4059884c986b094c6fa43759e7a0dd2616c4b3154d309e25c84f503b21d7a0b2c1f100da05940d047cd8f9a1d6a609c54b0a561a046e789d1181b168428c48978c2e14e422b82bb00260864107454d8a9a225a385cdbf1ab10e4e38581f300e20e4a00ac0151c592fb600a90b88c73005431c44e9802a13a25f0c01521792f7600a9084978300547d74bb9802a3b1a57ec0151c45198e00a8662942300547ad417f802a05fa095c015025515c600a85708b7700542dd4a09802a3a32489c01518e922ce00a8d42830300540c04175802a05d22ecc0150bb1229e00a8fba914b0054775421d802a0872180c0150601226e00a8eae912700547274889802a38ba43bc0151bf5070600a81c08d4300543504857802a3682426c0151b4520b600a8d12804700540114519802a146225ec4bd1b4d1ffe30e847708451fae00a8dcf0b423b1a103c0ff0c1a081a3e7c71b21811d4e00a8e5c8e6b0cb4710471585c2412210fc665043d0b2626c82c88dcb0e343e7449f8962127a0e4c1eb03911aee5088ec08d5f076416e462f85e20d522b5c6ef1489145e16b82d50de23b2a0aec1eb02ba0402289c30b03ae431c186450d85e2020a27ec1b3012e3ac2275c5fd0c062742273c65d0aad115600a86ab0d5e31d221ec02b10ad10363ff8e58880b122c24286a509a5100e5f68cd50792339a1e6c5290b890e8600a86350c7608721b6c52706b90d5e1789010869f1c5c732434d8e16139a1a5ce331c0a02ea056c4db01590d26384856310990b160a182e50dca0b1219fc5d50c0d0ca617b860685d339e427542a983ee02dc3b1426185ce0292080c3151ca502b62e78f2280431c5476a401b87e60ff406783e8802b0ba41a48015116609541288d4d1a22006c6a8801f810e3cc200dc01506920ba44598247191a09546a68cd9003e006c13e8d4f04de0aa4657401b802a0ba445982510a2e0ca405640158a1a0054107801b069a0084696827d06960d3400d8d5d05d209546b683890a4233941238231003e028c1a485b11ade17b4130402180360ba428b834d062600846b890a506ae02b66cb8e1480430d2c1a6801b1aba007c01782e90a1a144c4538527004221441ae8d6f071235b412a8db68043006c453834f069a35a4305801f05d214343e287c10ea6206c6ec8c55004234643178b0b1ad900861288df4803704041b682e90036007c04583bd005e00842868015041e2c2c123827d04e60cfc1e687c5015a0e821e6c3bd005e3e3c44d835a867f0cfc1a5834f19a234dc6978d2b1a66321c655860b0a7e0a1c35f410186da0ba400d801f077a00bc2868015069609f41078b0b1f6208c4139810119a234ac6998c8719560e24143873506b5040608082e9214a0db400f808b077a00bc01083cd0f8a02b63a280ad0312389a1e6c5170a1a0f32080c01b0a1a09cc1748fb1214a09f41b6801f077a00bc28b810107420f367c7842506ae19121d0c08b01461eec3e287ef0e8a02b47b48c27185a38c46194101811600bc19f834b069e34bc6958c3f190e3ecc08082031c150db6174801b0a2e1484459825504a23ddc13e8d3306ae365c6fb401b85d2006c29285210799006e174801b069200541a5856b074222cc12a824705a21fac2c5801f01160ef4017833f06960d3c05489130e7e1d146de87c5105a0e8c7c78f131af2358464a8403080a0db421e43a18b16007c04583bd005e143400a835b10ae1eec3e287bf1b7236a46de87451bfe0e841d180a9015a103434d816f03da1c1410782e906960d3c1188255048e1aec6718ce915fa31dc22a84fc8d7717b41518d611ab232522b5c01f01160ef401782e90696358c2b5835b0f761f146d48745015222cc1188255048e33c46c38c9704c20a8c6ac456b8696358c1748389079b2c2c6c343598a4e148c6a743298692222200fc50d002a007c10742c7901e0eec3f786ba803f0ba41a4825504a2091c00f8c0519b235346888c8d069209ec13f8271079a353c65785ed050e224a00fc2e904a2282400f82c71c09007e5048877003e2fbc13d8cd0803f0ba4128801f06522ee4600432985d209541188349069a09ec13e8329182e16c460c856b0a4242a41ac401f85d20954118802106920d2c1a6834f1c4e007c13d827d182e302c6098bdd0b623064290842f21523b1200fc01f002a02ec600487785d2094428b802106260d5c6cb8e331c2a389c43b8e4d11492ee600f80151c6602ea163c2e9048e09ec1378bef17c2) (ReplayFast.packedGroup 6 0x3f040bb827b08352f8657e862288370bcc74885750d0a1c5c6df8be107de0fc40fb81c51d623fac76485ff0d0e2bf43dc84cf03fa1dcc74487391b6a22a420d809306c62a5a758cb0b1d230bcc38b8dbf17c20fbc77886070d1217440fe90a51fd61a3c3b98eb69b7f09f40bb463d8c7a224a63ac84d08c907de0bb827b03ed169644985a483ef07dc129827d1de215dc74883ef1fd636fc0fb871f03fa1a4c3478ef519c603242e8808d076636d41cb8c7488d301e4416884d022611a2748c25103ed39b66a080a48e0f12a43834dbf85e207de7e081f69aaf1c445f086070ba23a5a6a3c0a5145219447364bbf87920ef45df49879aae36fc6a3818a892713944c384929acb307c5258d8919e62f2c6c58c1b106235923ffc7ff08a107de0fb82f29ad3134c23b844c83ef3a440e28f3d0aea1c5c0fb8be10bfe1a1c57e848f1ad20fbc3dc86851d123ac46da820f0e72024c0098a15133e260c605807117893cf638b81fd03ee3a4430385771de217447588feb0d1e338c75bd09d1b6a3a6660f8c758b622852253c113130507de74881f71d32033413c868e8927124c54d41f783ee05da249c4a5094e25f20fbc5fd0c023a441f782811fd63b2434781fd0632032c0fb85b90b7e16ec38b86ff0d12274463a88b30d661d7c2494e9196161c5c7c28ef1006e3adc10747078e0e3a4482d4b4590462d12095c12b0dfd3ce607b80f103cd138627086fe9e2715c434345bd8b7a1c447894f318e2e2f82791c31513f91b6638886d89e2716ec71f8f098d8a1bfa775c09d07613b86635822a860f0c1c5904ed588ee1322767c6f90db13b2e0ef80a110ad126e00e809d0935107e20f83629d8f215c01181e7022a0b726b4c3f1099d126e56c8d6889230adc5508a97093625da15bc491056d18fe4e8863e8ccf199c2ab43058a160c1275cc5070a2218fa75bc5390d113ad629b87da873f1c5c344839f0dee2282335c66b181228c2758c27b02ed1ffe3ff844c9d5f14ec6e646a18b6e16f43508e0a9d2f18e47fa4e958a42147466f4e8d914a3f3a73cc0a512363a3c5164e6d814a25547f98a2c9cbb365c16c4dc783c6371c14e4945917a01b44a24e5b9b2e0b72093c439024d39660fc8fdc8b4b169428c41038206133a413cae5104d394e7288ee68cef1c2433b4e4f83fa19d2726c52b13a21902605c44d06c6247a05ecb4b017a302a6b7c3b91add391637d86f30d19390e2a48a949c5f1bdc7174e3f8b761a22717c5a51b2d38b638886069c5714c427586469bef27446fb4e2393ee38f2710c54d0ee5036e50881310dea036a345c71b0d1508f602f8384846708f41198b7081b7007406d41f798d6089a0ddc1f703752c6e2a98b1a9c2703d407781e69c17365c37f4dfb80b208b26f2c05f070137662eb87170b761bfa6e7c94702d626c26c7c553045935566aa8d8e9b8b10d40c54dbf831610e46ab44e189c2199c28c4db7895a25524fcc92305ca27e26d1d0711695368631181130826055a6ccd0311d4110162028bc8981f303c5a54c57822638f25efd03918ad2f6e5ec8bdf07762f6a629c439086e352a620c54d07052d765ae8c4b16c60e2c6294b5d98820e3c1c48b5c98832d6c1c68c409b2f19a433285189b23177c2ed8bb91fe9361e2cf86fe8f631ec480346838cfa1a0c37f4d55887210dc6aa4d5f8482357a6bcc71f1cc932d66c88f4096ff2dfc65a838f195d06060c083109ae7305c83c8c0489973fac7f3440582b6318a127c405099506c638786d680ab093c02a41ab836206ac0f34d7185220fe26b4c15703cd015602a807e9ac31b2c4e8461b859e186a6afc5211ef53576009861a9ab33df404385310b75351608680229a87237445b8123117d0ede57e83b69a6f029474b89109a5f061c0f346598cbe1962696cbb912e934ae7968f490e7d186e30d82bc876f167c1db445588aa1bfa693c17d0045344e38b857b1cc933a63898eb499cf117423b847919c71bfc02f87b698d7017402c81e698bb11ac21145018a4e39b21b6c4390a02384c1b64c4f888a3c22622c0351421062e0c58c4f18ba10cc6224c4f884e10a4627418b831631aa345c6610d15288634e831514413036178901a90eb42fc589861b1819077631f81dd0c22184c2ff86050dfd077643a863e80bf077402f4c1383ba304a2a6c1dd0a9931460ee8c5089d7077427547eb83ba1faa529c1dd14a5316e0ee90b0930707744c146c983ba1b2259cc1dd1f592cc60ee8eb6964f077475c4b2183ba3f1244ac1dd112927de0ee89f693a307744e848a183ba228258dc1dd18b520e60ee8838962707746b9413983ba04e2572c1dd1fad1f7e0ee87de8c37077430d477f83ba1dfa089c1dd02250c060ee830095b707747674ad983ba38aa2a9c1dd0aa51a1e0ee868690ef077443b4aa383ba373a508c1dd1b89207e0ee881e8dff077437f41e783ba079a4c6c1dd13ee3fda4bac5bb0d1923960ee81a51b891dce0ee805f0705123e4c6848e8ed703cc041429b84e20a6a26fc5110a16160226ec5430ee50796305876a83bb077419181e51662137426f8325099d1bf611b86fc8e7b09347ba46fd871e1cf442546f5801e2392271c54b1b31127601a8130892b152c2c0412580620492249c3810aad0f06290803106bd049e6ee8031024d07961e0832703c9123e247897d0926)) (q (ReplayFast.packedGroup 6 0x20658586350826020404187191baa12e43d2900d01ee131c07890b5123a10ec3fe90751d0a2fc419d491d8e3211347fa891d131918d604190b70101104e04080830826236a2ecc99b1b76269a273ca23140205ac4a9441381021c6c04190b701e242d43c3900d0f4a0fcc585841317be18ec31a84e70bb20fa25efcff5180a0fa2209c65f0ffa247465784130c76176241ccbdf01491e7e1738cd881031e948068839010603dc70280371dfe02047fd8319089a11443cf8ad890730bcc16f808301ee03c485a806514623e1474f90a50a1611342288113084611e423a88391e7204f42d88e7898870c8c7f34bdf934e24246a0899897b72f6c5ef83c30792310a455d00d1155314624e8e05036a3142491c7450f8a0d7a455c8ab0f4a127404180f7006a02043c38ad9034e0cec38d892297fb207c09b4a6f97fa247a455ce171dfe335404188db07fe34bc6c78c6b19aa020c3c382df0e36247c45583ed1baa29bc201909521061a1c6e74a6f87fe01945318a99151629bc3f28a930cbe2c2c34448ab85be2fbc4dd8a6315322a5c4558a6e9b1f394c63580830f0e363c6bd4bfd948227cc5fe8a429ca731ac66a80830f0e1c6c6e78529149a41926e7c3ff0d123c6c1688a189a5f335467bd0b7010531ae5858eff18d533be1688a1498d71e9466a808301ee114422680871d3e37ac285805700a62b644548c6a81db113422880ed08ea3e32088c1150222079a66ac787124716146778879814a21e44ce8565143d21e62b4887885fb248c17e89bf0ac62702635c479084519f6435844689cf18ec31a867d18d6166c2ec8bb90d06139c77d86dd20da42546e74caf91523a4c0f183e917e7166c1da4bf186620c646974beb97e22fac66a8cda97e32fc41e283c717e52fc667b83c917e13016076844d0a2a0e9c2114403980a100a636cd43054a412a628c49d03f2314471948a198da32bc4504ded8c2e191a6c3c5e313a1166e2cd8d869b9f11fc2244c51834e31423dcd0830f71107623a841c9b8b267c4e782a1145d36fe79790189b7726b479189429b1f1b4c1584d8d8da640626bdce9d2031356e5898d8e9aa71c6c7724d4793b226a446282a3132927666a3829f054a27626a3c8e30542234269eca2f11b20a944cf4d2b8b4216743414cd985c6245262dc66118b525c62558970998b29341e64caf98da3f2421a8d8c994b35b41de8d4c991b0f6c7928fe0980b301476b8bf2863706143cd831b099d1ee63dc86fe980b0eec6024c6ba1060ecc1d886ad0d05305660a819118bd311e71e8362980b0f0c5f54bef99b22fbc1e48cf090cb099c4324a798b0a236c0414a4d8a1e14242c04a3da01a3e84504415d824605724fec9fd1e55119e04f81851e55053e2338461029e3fba311c6fb0df2188c2ec4a399d4a22924fec1851f1522ae0a188aa8f6736ec78247618f661d82491c9b314f2159453b48a19ab610dc6a9486584461462431c5151d6520e6228844d0972108a3c3c0630105107e212841e8eeb203c3c38f188e0f09f480d46658cca19a44598ef08d7f33145f383bd19851a560ec81b888ab1c5c22a436d80620db2166c0410599085610182148be700ac2f940ad865e02b2281c503212d0b1e29282c68cd70d1435f45938b2620e220dc23b0ee90fc65198a03145a27f44aa43ef8926106c4c2439399b232bc6a88c8d1a7a353c6028d0306b20a1c1a185430c1a21921b5cd4b1aa210dc62342cf99e233646528ded17dd01ee019807b017506f66e789bc80c70fc40314177a0163b1a031c2cf02ee09ec43185b9037a34ac76480630b7e180c2fe85c10b4e0fbc7ba8dfd1dca0c641898e5d05be365c37f866b1a8e1a5445080a506d6257c51c89a71492248c0f5907286d71c1c51e8929135a29341b5839291432874511895313fa2802431cd2b1d923fac4508063037a3bc42bb82dd0e3e07f4349855318d6218a695c8a1006e35ea016c02d1a5535ee0318f75037a40340408fa110ae402c7738ef10cca22ca6b2c7230f760d726a3c99f014a28542b48d46914322840de8f7500c63b242978d499ca6160a450cf7514ae018c0de852f1af6365c80542cfa16e06f2031c1bd216e018a166cf9d0a16083a0aac42b1b8a3522031c3ef1ffe018c0de82cd016202d442b8f751c2640ec813817680c70b346df80f3037a0b2c16780b1016a03bc07a8ec700c615dc72a8f750e3e37f4450831902a90b361668ffe860b005c11542cd9eea1c7c6fe8319059a17fc59080131ce10b366df81bd05963dd438f81fd1bfa0c644358ee51f820b3430385d31c2e42047c383051fd61dcc2268d64860b03c41828e9e9f232e9466982411a713dee26984cf08f211327bac1bd05d63ffa0fbccb9179636246a88c99082e33ca0dec1f71ffd06be0de81af1a453da64fb8464906320c46634f5b8a6e00e279fc61f1ef9264e20d8993095e261279ecc81198e08d45cf4eb7800e39426e7cdcf138524b649d892d127a05ac48241bd9a222fec6918d190a4a00bc2d781bd1ecd3a4638b868c9abb35741074e898b7235625b3c04b0557150415547618ec2331a32bcb670cad338e7788690883712c425a8abc83ef07dc129841a83ef05dc13d841b07e207dc7488feb1d1209f477885770e3e07f43498ef519c6287404683969d63307c53a4e9184a2106a744c2f10837) (ReplayFast.packedGroup 6 0xbbe1488c09111221cc14b422f845e0bbc11541b983c2076c0dc4757825a04bc746441799a632245d28d29195a105c69c43b59f021e441da42278fce089c3ab805907d11c2e2e5881881af034c06b43f18ec20fc22abc6f30aad116e22d8f828ccf0dec33344e98aa613a211ccfbf04711b2638584648bc7004478644b38a8e1b22050c0a1109912c642b82dc88272cfc2588413071e319c0c88c1c87cb0ae452982bb02220f942f144b1974a34a41c78d38893f127c25984b11385127e4a484af128d124615b849f09211dae49989b700d623aa186c6f10e1504667c08119061a0c2c30e902a892f124424b84b1131505ee0bd848487df0fbc54d46a78d4e294a073c0a701cd1d865198955062a280a2c9c59307991c6652c895f062a2832385c6f70df61382376c96114ba0c54507435b86b616ba34ac063067d199657e848a87eb286c052433f867e0fd22d2c49321762a9a147c0110412295c1da426b95b609ac147440580be079c3b980d300450a3e56d828e86ff0dfc1c0850f1ea109666f78bfa812b3a1404a40bd871e357a04ac0bd012a3a2405e869484730f7c0f341af8e2e115459040bd8c0202f20bcc9ad1336269c43f88811da2250a05ec0950af602f204ac1af012a09647ee81d902f2199416d4095a03609f480d81af0cc61c7c18c823904de09ec10480951fba076c1928ee50bca1bb43fa90670a2e365c7d58fb910d6162420f8c0b080a303c2d287e48ddb04ec38f8d3700c6320c2ff8a5317ca2e3c63b8cbf00da0b0c48a4663a0360c9418c871f1dca018c46b8a1d12a6288c52f88071a4a28546588a008b4b0f2433143d196ee0a1c5c141af835e16940d782590cae26720d7c601035d0b1e46688bd119e3c8c4634233850e106a0d7c23300c617945cf8d11198e2fec41980e307ea23a40d783db07163452119c0630bca2e7c6408d111a4608cc66382711952426c1638d1907ea0f441ed8d1507161c2c7cb469584b202f2331c02f1e890d6e700835a85ab0b5c16a8d9703c6165c765456183c63b2a05ec0bd1de23df42b08d790fce307c38c86ed133916966908b9f071e34422b0c0bd1de23df42b080bd0bca331c6908879173e348c6408d110a3a0e3c20d909b04ea406a2b0c17905b607647ee44c5898a242a05ece85017914b672185190cc63da2135c26b0a3108ce1198f3c817b14b4798876b1c2e02f21c9c25b01db269c4d6894302d6266a05ec5610a5a15d479887170bca1d8443e8e450d1a2c4c32d865f17ba1a542c4901b06320aec6fa8e71125609bc0078011002600942d2838501da068c1c980bd1c460f241b18f448ec317fc296867b0e2e15d479887611a5a166c2b08233125616c44cf45618a5a3cc42b0876b8bfe1dac38b887d0d1a2c4c5ee891d04511dae2ff80630e2e19ec60989d108aa1e94489876b05220fd22b0c52d173e385c6408cc7046a348c0318f310e2e34442ff85610d1a197c4ce838b1a2a0e141bf800f002e0f6c44c8bf7133d15862ba87170bca2744489867b0fd6166c654909b058e3462296c79520361c7c18c8561047340ec8088e7f047208cc2a385830a5a05e43fa85171f3a21ac20f844d13451e5675b852f1c2e24ac2c18549198e2e7c6918c811a222fec4198d150f2a08d41c580e3210d24d66da8d108473419c0bc4233846608e2495c03d1ce1247613387a4921712e470843618a6e0d846d348ab80c60fd22d2c6f70cb616923f5c7eb0ec108e66638b8f047231da448cae50a3120e641c890a85c30b841738a6090f32e7c6908d11071e20cc5cf8c811a422fec688823b213121de1dd8d6a907326bc17289b8851f0a3c28c47e591222eba3d2c54b20a50b8e49582e312691e7e6cb82d68f0f207c6ca476b9d4e00645a645b59b3e16d445447618d0219ec43b89d118a9110e03188c486c3110c1b04719933a098448c46c39ee6089c3f3822902a62a5208ac11506211a564f6891905c2267233ec111057d12f60a18a66893f127c4c244798e1a1c1455e44138826301c0ca8bd88827065c0c88c488603077c34a41a984ea1ea2040c76b01010536088814c83171bec71741878a0e399a0bcc0a50f3e02944cc82e5121105de50486f1066d05760ca8da4827b253415089788103385c0408035010640343d28fa101e203dc6288301093a04dc0d481a702f20cec378871b05e605dc7cf867c8103385c85a878700ca020c07b808108260fb480687a5030e161452684df076629e46d390b705be1a14246818b06c638f421088a9097a33a409e8cc5204216c44aa891b14660574501418b85be403452683b3216a019448f818b143227cc51f8a350fca290a0c5c67f09be1fdc6748cc50b62289a0aac987031610dc0aa41879dfe061a17ec7190e26190a0c3c08308261e9480683ed010203dc85a87871d0a38346d380371f0a3a7c6f5826f1f4240844478fc10a12014c56c8fed030e0ecc23c836308c60bf485b8a190b622a4c4f38a8b0d86298a17ec5b105fa3f546c444139dfe2c2c3b084130102020c07b80f10f0e019404382df0e361a2432d865f18ae0d8c537476199ee104e20982f30f0e16144558065006e3e843b088388c6b17b46c544138102020c2098fc10c85104e04184131cfa1bc401b8a3c88271e1c2c28081216a28c416f80a510f231846a68d890872247c5208f93147d))))) (q (q (q (ReplayFast.packedGroup 6 0x15c42bb449780da232222fc4d909ae2a7220cc79306bd105e3f28a6909450fce0208a1082eb3fac0ba808087cb1b4431f43478e2214ac36285b70bf6358444841e5868e0792174c8ab07e505962228da6821b030c2e582a302c9042604080410212229483d410983fa0c8c19d871b0de2010400c881f0212043406682f305ba3984115416183e60ba40b043bf9dc6190c02341a7903e069c59c43879dc60202188c3111b25013e2a1804e87071bcc7674311862241646a74311878e0f1460c42c78a92414215bc1131fdd0ac625c8411184e13d437b8e7484ab092412a809485570ed448e830a83c31b741f481e103b6078c7bc8b1a84d3177457e41e785a608a20d8c269030a3ed20bece25167d04b64af8241046e2da2023c047107a018c466817d025a3834558412d808e298c0be8ab102fa011c7f58ec903fe079c06480cb025a36d41f681b1066612e483083191d3241f42628c40836336d440c417d870e011a0a5c14b1d7e30520a5cc3f1802064c698404784a6011a08dc7051db504661df8d3e822f1c3c36b86a70361045637c82751d41011e08d827f056e046c122804705d600f4118820b04e207f41588e0d01de045c66887db084a037408a8111153626dc54a8ffd1515045e08b87db016202dc08a849701de3bdc226877f183d045e06e86a0822b3e0405b8116808f0adc08d8245046207f476682eb1f520ac470680dd016e09c426982c7008e1dc467a8cdb172231e44388e951ff1011e06e8e0d056202dc26982c7082e07f419d86ef0232247c1c183111f02144c0be8a27055e045444d8515008e20341f2814b18ce28141558cb516c10f968238959148202943d38a46870725645038315148d046603188a102aa2d9c08c85ed0dd90ade13d811b9b6a046c228811b056e0824706844d0eae0ac451c868e856f09f46da82b685770d0c026845e809f0a1c0278dac856f046c7648feb03fa0ccc07c8fc30196114455882b718820e0c18c84c4856f07f407c80c908a212e41d88e988297052c5ad42178a82085a0a5cc2b168a313208dcfeb1886018c466811b1d923fac12281fd1c1a0ac419d80f91f861bbc7d48209050622944118dc302960adc15d411b9dc6046a0fbc59b2139046e7d48ec91fd6091403180dd041209bc7f681f703fa3f04175868f06660c647e183e51496032c4528c1f18820e0c08d89af0832384222ec45d0aa218643364b859486291c5bdc5ab144d2de65118a1f0b56285236bc6f30df21b5a5bbcc550d8e2a8a5b9cf71073529be8178a6e813f027c11349b7994e33f46608cdd19f630dc21c800a90ab163456f45c390aa170c4db4b679aaa31a25aac0d50f292a2e5458b948d4332ac69a8ba3190e1a846994b4d80162e6a5a2cc250d42312a59fccfb17a208d464e42ab871e17b45aa82ab16a52b7e29185b31c02377252cc7b7183d129656f84a514b12b7e5198db714592b6e1e28d6e957b11f477549af9fd626ba33ac0630ce929664b284ab14b12ac60318e4e953733846518cbd0016337a54acc7318f631f40058c6e9527249c17945cd8b9a0722545cb7b17122e5c0058b8494f32f2411a8c96931b2634120823716e529be5d98bad07862d1a10cc21913b516f62db85bc94d310cc2138cec834f069c09842999cde37ec14c463f8a6218fa533c341068634ea531c32301091876186861d09c1298626a84d909b62ac251fc29f139d28f63428e688aaf1bc42ab4a358d3a1a6c534495f974e08d4645479186161e4469344af974634cc1208cd0894b12a425a895e881b029c80f4103899e040c5f042bb881a352c5e28d811b0a317c6498f7708720aea251cceb085a33e2163c2c7148229642578a2c858f0b1c51384a514650b1e25184a9148d05e60bc82c694371b446bd4a0d9a3e2fec1e38d109373387473981351f6913a631b86c50d9613a2350c2350d410aee01582ba8ccf08dc7e3412f8dde04ba2eec5dd0ccd23960f18da08d4b1a946b44875816e2d1237ec71b10e907ee0f681fa86eb0d0c1ba46a18bda2d9a183c7110d41077629581dc857b075c47242bb8a821bf2097c6f9060d02f601580bc8143077c0f180a0825b04bc0968022822b0af408a82ba881b10343b88958893f127c1f7484d98ea21344dc428d8de20a322f8c7090be1044608882b8844f367c36e82268863317c6c284311aed095e12b8080919b283404088cc8a233d5c2888f5c941b09444664a098dea29424f3c0131ae9187630e84608ea705fc332426584ca1d4a4dcc6f10d9126de53e856514fd092e1258080935f3f0c6f2488d9732340c1c58d048703194c84442ef976e2ef41c48bac853b0a740ed802081b30a4417740d5911a035406c83808d57144c18886ab057921c64388cf4931b2f3411a8c9a85df0bbc60485072039261e47088e7117e3c8c46a494d864a0ac41fe48958d8a1b2c44a49339d4e003c738491d83c20fa2466cc3b1199242e091891891d7077c33247538ea60a5a467c23704822de2466c3fd04fe393a463ca1d1232029481e89ec870f02dc1c348bd85de1f9a44cc8d9145e0a8c4e748798022083a439cbe9199a0ef4667481988a2111c0878e268ec707fc3b147e599ae33842148cda8f2b0a4404f86dc8eaf3fac3ab8fe6891f123c56f44979ef611421c3c387092342ac084810b1c250ade15b84970921) (q (ReplayFast.packedGroup 6 0x14ac30086d11dde05c42ca8aa31b7d04de01d81a501de04dc04281ad103d0bde3f78da90ccd097e2198c6484a702bc1ee84bb05d10936814856083cb17042db41b9865e1c2a010c2f1004238520dac7a91bfa0bcc37884b0835f22541fe418f8d4e242209dc8291036209428f860b03ca156c316412f893a178c0da8446825308c42bf412785ee3bd207fcefd0026115a055c0b3016e3e1a024c2531c2e353c5858253125602ac5a8858100920d6c012800f0a5e2e5407f826f170602240938685035e063c5e783c71e1e13b439f84f70fde097c1428ea707a1049e5858253125602ac5a880ff04de2e0c044858100922f54293843909da2efc1378b0b172a01241ad8011024e0f448568323129503fe58580ab172a094c4958581009220f407f8bd50872049c0948943025e04ec45f829f054a252c4b085ff0c0a427a09dc063019a2584150894a825f04bc34788be825f0a7c152894b02762582094c4cb037207146a38e191dc9049e2c0804906b600940078b0b09c61cf41608971173903fe12980ab16162ea42c0804906b60094009852f0d0a06bc0938b9d01fe04a43a887b5025e1a14129892b05060d6c0088e17107a14bc5ac8511063904be18b86b5025d06be212842f0c8a18545e140ab8b0201241298e170a5e2c2c055824d035e0ea464b8d0919e2362c1b680e3046a110c1a043a986b21a14129883d161614bc70b835b002224ac141831d0a221c7c0248e4906760bcc0ec8e5b0b4616c46788a79128d0c7670d83831c1e0a743cd8512835f094c1ad80130a5e06bc6c58127824e115c18e8ce4835f0d6c00983a9049a02ac1298b0b0b02003c70b852f0a4e10e467880e3192e29e40258f4103460d042a487b7035e160a126c25312563062055c253125630641ad800f0e7a094c02485811a122c2c2978e17015624ac30b82830c6209340d1836c8c63094c4958e170622362c0c7c6d5031d185e1ad800f09c60b041298ea70e7a160402480251c2e20f429788650c12185c3a78d088c2f185c39440ab8156038c67840ab81561d143e28ddd1ca21a146c546178c2a2f5a2c0c83d18c5144629782530d0a1442024c83d0092318a0eac0e3046a075479386328aff275c0378071117114467348fe90afe13121acc325031f1a141298a3d025f18142ff8e4c824f0ea430b8ce50d9a1b1c37f8893104d012641e825316160d6c009800f1256385c2978bc91a9e30640c881931a6a360c67880e3009234240978511192e29e402581271b161ca41ac8f4103463dc42a487d2824f1b54672404984a624ac60c81911a6a09bc65b8089040a2c2c5e48cf101c6064c6c1835b004a003c70b855905be01246c586d50d0a28f403188e70cf20292024c0ff1832063c0c98191166a2cdc6a783590872049c0248d63058e16c21a0c5810a92068a0acc32d102d049e1a0804d07163592024c4390682183401480ff1bba049c3dd87c102b21e5c40d8fdf1e0218c43818048879f0f6c67f424384a6090a0eac04d0a8608d47c4404982da1b0439683cf10be3d2402481d492e318343a744bd828a12f24afcba303222d2a21bd035109e40ca215c431086e10ac6be484186d6314c21a8d8489ff210427f8ade926728ec46048418a4618c44208850923b319c1208b6089bb0d0c26e48898a962222470c08116ad233e1238080892306cc2488c4e8a7714ec6b683bb1a99014607980508a7735b429d83c31b9a305a464c4f10d9a134a455c6011ab115862908d0e87531bec2b0431d863a404a069c0d3075122962df88cc90b30d1453347e580c61f923f9c32317e10ed66e083b48fd714ac3f5431b9c1a0c6a238c4710fe63b7a144c16d0e0a0cbc42c828902d521ee25c887a91431c4434a48958baa0ba2448c99d10ef273414f88d690e32d1c5a88f7f1691208e6d382e89033018c13b82911e691f9613b88cd1c091f6e2128c468f27076c76644219e3a11d428a906108423f4c08944958a5e12522f9c3db1fc100261c785211be200242f9477f8a7600e2367c3db1e6d188e2cb84751fb202bc00e84211306142c36786031e2912d67a18f6107d21bdc71d43298e3a0ca2259c4b3096a12a44b644b392e22a22134c37b0ff906ae13484e080a714a4846857d09663cea028d0a71e42014402981aa85b3078c16c8dfa8a0f3a9c04a42dd8c460fa2166c2511c65069613d8e0d0efe0ff2059c27b016642ac8668e3281670694855827104f600ec0598d9d10ae1bc437782dd1c120b320d2c27b04e2380c2838e0d0efe42ac0d281ad1ae23b8205ec02b01791dfe13d8e492155087e10f82be8ee3025c64644b189620b7405a8ec88dbb295403188e089db00bc27643478a620d1c44a46a7a0d6250a351c363089a29fa350ce170a5e2c2c31f466d80c6231405381c5128519a632e866905e5079e37b86f10aa6079a30dc8b31de91586378861a8897111c1b2844a861b36d412a42db861a11820c5c56103160b6a280c4390a0112561248494849b3dc412682911d4d18fe2c28e51012918ce026838b00e513ee124893286b7094c73840bd871e17b428e80bd09f60d6a15ec6f500a2003c15e81ad15b1186612880468bf72f2c6a8838f1b1117764678bd2860321dc6c140b988ca02e418045b78dae38b22a8c6331781144e351826c898b1b3436389d11121095612982548947) (ReplayFast.packedGroup 6 0x2554016808d08b227bc7428a2d0286404401680bf11b20cf40ed87611d0a023406c85730af2285410e886100da145432d8101021103660a19011005a02fc46c833d03b61d84742808d142a218403680d9021308d454c84790f61040634885791a5903661d08086803b0074132408d805a036405f808c81b304047fd408d81b2096c08a810902020234808892d037a0b9c1378d0c81b3042408080d9005a0a446cc83f8822b0c4c084810101b238141fe41099d0a0406080802d017e280a080c10902023f045194109811a0bd4040802d02021a4c05181fd019a19bc17986b520f602d405881030ec2255442b889b0fa228ac76184ef1459040e0fe821b04421bcc7f68275067504064cf810901b3267c38f802d01b2406c19e81db04de39ba06cc0810e3e036401685d700c6023433781011cca04b417982d30596088c37f83071bee02fc772861b0b7e20643b086a9020604a42478ba482031c7c01685d7011a19bc6e3835b041a02fc17980131642352206cc9e90059023608080a501b200b42eb808d0aea15bc79a829113b6099c37e8d9f1bb22bf43ca41019a7a036606c80a5011a00b403180cd16161c6c46d81fd0d2642dc6d782df0cfe164c19d811515ca1bfc2e380bf04ea0a5c1088d9f0b6a0404519806313de28a40a0870514ed0506164869d140504060d18a2f140628cc4f78a290bde122206cc0a5011a00b406c90110d0a04042ef83210f8d040606c8495053903662eb8f1320210236052808d0282020406c81a9020206140b0808509a606e44bb8973092641bc48e41b989a608d448e83ef092630b20b0c02d127a241449d8693017e08dc3b080a3203d0406046814101b206a40968081005a03340ff83ed02021d8c60487871d7a02c40b09083052a06e4482892f046e2d720dcca1500c600b4142807116ba405c177877508d6134411a897912fa25cc2b38499179906a604082a9005906160a08081005a3644066868f02c300b40d48ea082030504040802d019a07fc07c8d9102c200b206cc141010200b4080876301b236440b0c2711d4103664d98081005a1d8c0ff80cd20f6251c4868063137e26ec3c38ebd02462d7406c87e51cf504060a0890d010200b4066907b128e07ac4e189bd095a06140b089bb14be048c4038d25020202fc4d84185810200b4066907b1d423aac12d81bc82c336440164141933e0424016834f1e6a09cc148408d811a050438885c10c0d05067e08d3c821323641528a2e815b2d54174408d805a175c0468aa913820a947e088f4811b00b42ed85df1d2d00b60a0802d0e3e0424016808d015a0c340958a3282130bc42bd861f0d2102b601680630212050446c89cf123628b40e281f11b92383471a8955014a0c644f787031406194c0a183eb0d3a05b40568a24821304240a0c02d00c6236451f899e8213042401680a5027b0bc42bd8f3e821300b403185e50212236444e889f038a0c644aa8ed11405042601680630bca406c72482eb11b225544e7891b113a227c4f780c3065e3b443d3814314060abc3bd8185145500b644c8109027a00b409fc0b706460b3409f402d805a255209ec02d0212020418b813d027f0c8c3ab402d9b8a246c77180a5145e3f04084802d1242408450a82df05d628cc2b18709202a28d44e789ef1456172c26b8158805b28b47e08a3303d607f406e84ad14be273c44f8805100e1eac692816113de0bac19a831914060a240c6819f020204fc0a0802c82c3297c40488490b961f5440284ad09aa1c2417287a70ca6050c81e90331df236ac0dc81610a82157434c820682130b1418e813d1f820c8c4478ffb021221d218ecee3063a0c9c32186191ff50c76771890512e625ec7e0897d0c560214321906f18c90c5e05b813d827a251a162cfc1031208dc04281fd058a31947ea8ecd1b890b160fe864310863b3446d90b7147a08a4096899e846f246c11ac123144d08b60f882c48257170477885c10e2204ac30341b58b7e16e438b86011c7d05f61ed837e8277154c70586ff045a08a42dd821a826f148c3069004825b08c404080aa81670f2435c84fe81570e540558241046a3252055cbc7072a08dc5b8400b81560e54118800b025a04dc11b80b3168210e401e8efd0bb904de09680ab001610941ca8231169e00f477e85dd026e10e45b1412d8156002c212839504622f8c1208235007a3bf42ee8137087230a2055c395046202ac12082351c2e323a055c395046202ac11b8e1716d502ae1188e171761002e1ca823100160c5c096813b01662d3c5b1827f1d0605f42ee827101562d345c040b3872a0c5c118823f046e195c5a08b53016602ac05881b4862f0e5418b823704f62d0218bc27b169d04ee0058395046204ec18b8b4f04fe00f40be8efd0bba09c435c885517010c5e00583950a4208dc1e08b410f7e09fc6ff827102fa3c445b2413b80160e541188317046e2d0413f803d04e2380c0be8efd16ca14242f683bb078a17742c685ad16da263435c813b012e3f645b7431780160e541188b75169e09fc01e817d1dfa14ec1e285dd04e2380c04b898d0d722e0428490ad050e20344ee84bf13a5002e1ca823117c6090411a827f007a09ec6458c9d041e3bf413885090a16177463886b90016163463f80ab18522b7c29d83c519fe20344c683df1f0219f47e982be835b))) (q (ReplayFast.packedGroup 6 0xa61b8802915a5041e3078107081d017e2cb8347209d014e1c4824b1d89010e2ca8aa2803f010c56e8eaf003d00a626d84d91b95007e58a805f167620fc00f805f165d007e00f8b3b005200c412440298052014c00f81a515de08dc5734249853a2cda014c05f00520a24029801f052900a6014805f008601941248ad715d203d4077803b20f62842124c2af04910a76293829c855f2cbc57f8237878a00b2014c2af00be2c540148249078a2cba014c0291676047411b801f166e2cec293835f0f82200425b8b2e855f047402f801f16760a2411b8031055e0a560798ac9052a00b2157cb3b0a4e010c00f8ae315c20a761e28419096d0a5656883c515a90a260218ad701e62b2a02fcb1500a62cec14a8acf00560a74575828900be0e442808b290f7611d46dc8de7041a0f6c58e405f87160e3c58e805f16650a76567802b003e2cdc59d82af07160e3c58e8b330a920f5c594842d047e2c7c27e83db01ea0a72157cb3b07220f5c59442a9805600c4563429d957a1dca02fc3db058e2af417484f300bd0a5602880528513007c59d8b3715d62c7c0188439047f081c6f9902c80a72b74021cb3b0492097c01783c90d6e0a2459d82490086097c017852307920d7c3e08801047e2cbc59d82490086097c29183c900a60a540168af8852b11d426b8a2a84bf36d458a413389b613545308411155902be26b84d909aa2a7c2088aa080872cec212825f015e20fc7408043162d02be1248b3b052a10940578fa9162902be212843915d6043c1e4802f06a2148c26d829d09e204cc6d98b1f08ea02bc4c14133884a1ae40998b0c853b109429184db09ae13545508e5f163e3d643ee87451b663c5c35a8f32852b0a5458a802f16520f2435b4295884a3ea2144c02d15f509de26c84d5153d099626d84d906f1097e59d8433084a16440218b148493007c59b423f879612da10dc24b043508f61de8045805a2bfa00fc01f008a14ca029c3bd1bd237cc7c7401f95fe099400f802d077a2c7c11e8b0900a62ccc2cb8b3b04be007c029823d15fe08fc3388277163a0f6c1d7808709b6135455790151569007e59d823d160a014c00f8b1880a72bfc3008265049200b402982751629092612486010a5208f42e2870f12e9092657f86010b2e1664526828916222bd404787dd0f12203c143824915e10a2657f802d0b2e0994142c3bd163d09de1c487b306e108f657f827f047a2b7458a802d04eb0f1c597423d847a099613f8adc83c313840d5847b15fa11dc0f0423d95fe00b458a83bd047a2c7a0f0c55503c1097e13f8b3b15fe2c5441f8add085a109401683bd163e188c594424b9c0e0dc211ec59709b6136426a88a5119a17f4301823d09c229241f58a36847b135c26a905508f60fac5274237886610e4576423587120dc2111c2e920aa13c46204221877600b210ec3bb073a36c472b421b8a4a3d52106c4db09b201341c58372840f0eec1ce41e19d52078208ccadb0232353a0ffc3011a95057e036813f1d76057a0eec089011632ca0e5c53b184106f63498e6283731a1c52b41a98e3a181a0cfceb903ba08f460f41679c5638fa08dc2df1cb1024e049802c820720cc01640cd879200b2005c00b13a5017684e85b0801707f448f8063019a040c0058ee30e36236c61e808106760b7c07c8313014602fc7e08d5304ea3fb45988e771b3e01740b3819f209625645238a07170a046c51341a38e0a3b620cfc0a3010222a475e84bd20be22bc4b5410397fa00d401d80f8801703340fe891f033e06a407c800b116a3662005c1fd019a03e405880b505523f0432183bf05e61a9c081885711361f4408984d103fa033407c80a30346002c169882318ea2d520d4c08108b2019448f819f03523a147fd8a411cda411a0d4c2510101068e03181a2833f018c521819f1b3238143f282750d2630cc5858e7a833f3f043218063033e068e58580470b09067e7e0864318ca292c066819f010201dc17c824b1f9a410a0cfcfc10c86018c02385c318c10626215843118ca10a462c41858ebe10443cc416b9ce2385c007850682c312b40f78a5f1ba6067a0a0c43504bd04fe0f885f8822b182c3068bf51a0e0ef4680410983e607ac4bb401d80220072080c7ab03950236141820b0b8900b6046802c81b321142b19032811b03640468189027e0c72016c0d9005a3f040468459017e3b8c48d89ef014a28cc501869d00c628bc382810904b62554080816b1c1a28b2084c653065a00b406682911d420a5c51285c70422136c35d410181b200b405f8a031f8228cc4aa816d011a1164771891b03d61d844f780a505ca1a740a181fd019a096c13a82ff01f221a43d740d9805a02fc046810106460c9448d88d902123b3417881db01b239bc13b8d1282130234016845913de02941728653021227a45178349142904260528a331406227c44e8955145a129476883f10bda3e52080c91b020228bc706808d0c5e00b422c85d70e3e427c10889ef145a40f405241019c1a28b4046862f005a02fc22c84d503e604044ed8d9b100a0424193895511b227bc5018a2502da0cb44d5410983e6366c402870d09aa02944f78a03144a28cc3298eac8203023431780a5011a08440168459207a27ba06ccffb01b21c6c08040d981b2040648d8e85011a00b422c80a5145a41a44f740d99236) (q (ReplayFast.packedGroup 6 0x17a069c435165d02be58f8add047a097a02fc25f09ae13540998a85026a135c26a81331576135c26a8133150a097c56e8aa1078e017c070814e80bf135c26a84db02662acc1ed84d9158202bc56e801f165e10ec3fe829d00be034a070c133015e007c26b84d515423e64070415184de0a42099c4d5145a05c409980af04be2b7400f84d909aa0f24053815100c6057c0b288fc82a30ba456e825f079204cc00f8175074e05420bacadd050a097a0b8c133015e097c56e801f0dd6136c26c84d512ee26244c083c902e2230c031898f120e25b41a98985087617d44b384a1132218ec3fe8e6b04d20f6c475417189aa02bc4bb80dd07fa2b7412f83c9015e135426d898109b22624099801f02cb2cdc2ea85310c0618042dc81e0826702bc12f8add09aa04cc0b8816504ea25da0b8cadd00c6097c26a827511e5059656e80a7005a05c456e80a702c9057e26d84d513022a4405388f8826702bc12f801f09b21354099815f12ee26244b680e1055e0d4c1d383dd046e14c44c281e3203213a40d5415f826600d456e815f02ea00b4580819315cd05d612f8add003e0f1c07082af161e0e9c6c64133815e00d412f8add09b613544c08a91127e04cc1e3812315d905c60c98b0082cb00b401a8ae682bf00d456e8191032e2bb2099c03504be0d4426d84d50266112455640af806a135c26a815f015e0abc7458aa0815f00d40af801f037e1b4c17481650baa13ac301853104be0d442dc88b3063e3d34320865d0dfe1acc22480af08fe03820b2c3fd02ea06ea0afc01f029e1b4429882e904be2b7426b84d502be2a8426483bd0876059478a8b1e82cb135426b84d91582007c29884eb0b7222cc1bd82da82bf007c0a784c114361b44715414f89aa28b412f82cd15b9034e12f8add09ae13541668aa0806b034c174815f01a600d40b280e1003e2b7412f83bd07922c943688f6509a6053c0cf85311e0e19941bd84b482cb007c0b2861502be271c0a7815f006a130a0b2c15f029e034c01a811d003e135413b8a9702ca05c4363848b03be135426d8a9108c60df4020817e82e3047401a80d3029e13540af8a9702ca007c7b18613138d05963b484d514d6007c31286e7039a071c3708f6f02f62a9c0ce897682bf053c0698035003e136426a84450882038424184850dee077c3af8a9e829f034c01a801f09ae13540a7844501c22a820a7c4d709aa034c55d825f150a04d61a98aa081a7007c0b280d281c3097c56e83bd078e2c8a069c03504be2b7414284d701a629cc82b80d309ae038453940d3823a034c82b80e1806a02142b580e081a700b426d84d7038e07440e98a8f12720fb40af88f0806b00d40b8814f003e0bf45228084806b053c09a82af09b61354548814f026a0abc1ed803504ee13545188a64806b0f6c1ee814f026a0abc13b811d04be0d4400f84d5030a391c23f80d30382197c5518649006a3ac20e0c4d5154a007c31281c70dc20ad449d418587b6053c09a82af04ee047400f862509ae071c37084d508c21ff423186f703be121c56282b5128105c60a78135055e047400f84d709aa11040b8818503820f6c23084630dee077c2438aa08383053c09a82af003e110408e8171058a061626d84d703820f6c54782b10de206120e0c461051a118a0b8c4db09b209dc54683ed14e223bc26c802d038e07440e9815f126d04d60a7801f0a62165c0f18171088204d40e086c905b607641ed84f505d1070612f8add09b213540e08275153d07060318add09b613641f58a45049504d600f859703c614c426b84d909aa406446686d30d8a116c1ee84e1026a0ce4560413586de04d20b8c01f0b2e078c298814f038218547208e4708fe120427083dd1126420c0b88011064e26e20e0c01f0b2e07040f1c5310d96180c2e241c184be007c0a7821b07ba07040cf85970a62078c36284e0833f136426a819e83c7007c2cb853103c5086e2cb853108b6078e71585c48383165c00f853107d6406438986c503821bfa0a7c01f088a078c1ee83db029e0fac10d8b370da2165c80c421b803e13c44e88b1d0436094c599414f803e111412f84d909aa053c0cfc19f150505467778b36829f078c1ed83dd02a2007c81f8445023a097c56e8625038e1b8426a814f0ffa1bc41f28b37079224ec53282b51549078e00f903f088a2b7412f84db09aa08e417281e315220f2400f814f0ffa184474341e3803e111481f82e50472118c0f1824885cb0ba4164cabd20aa13cc2788e20833b0c540ce4151803e40fc22281511bae08e612f84db09b22aac546835314f5054600f903f088a097c1a884d709b20f6c75482c9033e054422f8353156d067e26c84d5153e0d4c55c4151a07e0f6c754847b074e11f41ee844509e613c425d83ed04722c4c0a88a51033d0b2600f844505910b361e48b368593007c81f84db09b20b246eb8a7a8593007c81f84d709b213541ed8ea91502415c54142c589b6135454842af84be2b741e483c71679094e62a8f0b04a62dda10dcadd04be00bc1c4821a853b135c26a8aa1158a262c05388ff00c61ac456142378a5608da14ac54b0c020c844ad85970aa20f320c2c6ef03090a26295860515462b942c1422387b6015c111424b92fe2a3405388f68493010422284f317f908de2cb8f151dde1b143658ae51fc60e9422d83dd1ac1) (ReplayFast.packedGroup 6 0x9438d800b0baa181c096823104e60a447314025804a002c118871b015e076c0fc820107fa06bc2ba856f0c02000c02482ed0cfe0cc4789868708aa2bf452984cf00b20f6c70b809280b30fa43ca84670505012601280af04020ff4300856f0aea06bc005823101021c6c030804900b2033e6da809480b338e41158661002e0162030c231010236d403040af8e360cf433f833b00163b9419287df015e0fac79885d50aea000c3438afd099e36d41ad8093002202e2057c71b067a0cec19287df06323b94012800b07fa13d405786870bc22762057c23109be293401686b3097211ec07e8c6d010a24ac5ed4025801608c404080cf03fa24ac07c400b820e1c6c118800b1e62009409686071cca08a42e8868b217e14e431c8bb91bd900960058231010200940b580250016041c024cf310e360cf40ed85d71cde1fac1338bdd0d190096005857504620bb401289f5001e083a012c00b00c63cd438d86850cfe0bb4005857500c6041c79885e50462020470b835b1256012400780110026009483f8f710bfe1a1c22a8d5d15fa0edc401885905061fcc0ab80af0fee244c21285890b623d1443b888d180621c45b58bab176a2df42a1813681c303844858902801708c407a800b025a020408c8c091c2e307c092ca1f054a235a08cc2ed0f5209ec0de400b81ea08c470b871b1dca020426f867f0d0a0d6c41e892b0c421bfc00780131ee20fdc76488a90ffe1f6c00582a114fa412c82f40f58e3603d2083cc3b05d103d673e8e8507f50386091895281bf02045c940a9873616c4016407b81ba0774054400384f63034001892b0e2e181c80780030e2e24ac30385d11de23cc41a780df00c6071478f807b045e04b43448bb91d7a2afa02cc059044a02e41f440d3848a1f9a030c717012a034c03086f71ab5037e06f830d1255037e06f80030e2e1edc30340df80c6071478f40d38aea0c3438b80950d1a304c45e40ab9c2e02ac60f8d730aaa0184115854f1dda0a6a05cc6ff15fa2fca00cc17d058e0f6c007801902a60ba455e84f3080902be28a861c811f00b46634001800208b202fc00102b1016e000843680ab000481a405380021cd2022c0011df1010e00080de80770004398403580021db2019c001102900c62518b1280531dac5c7401f86d621040a08c5e800b04640ff40038c02007c09681b50bfa001434186c5050209e403180030b4e17943de8e491c1a1e047a381d70d5605e200fc00300c60a0413c86010f7a39243c08f1f03b639da002c5b91155000e140862e8003097c00180010a92007c295835100762cdc002803304aa160a002c03b166e00a459780010006007c0028035084a111421d8aeb008600c41ed823f163d00d600f80010006001402280350087000400185490cb2060a01ac04500522cbc00f80030d02010c55186c70cf600ec59b80350002152429583db163e0eec57e845f09a206cc0db80b8808b00a4597801f00061a040218aa30d8e00ec59b800109b6135c76a80e108ee13cc1dd84a707c62a3a021c029165e0004001801f0f6e0f8402d82e90306066c27986150876339c0cc403b80522cbc00181ad003d00a60008029008900ce001801f0d0217942bd85ff05122744489859f043a2c7a014c03507720f1458f86cf166d00060008b1c8007007c29c8033008600a401a801f04f62ccc5868b0900062bac01d805316522cbc19b8e3308762322029c38f0a42056c21a81950249010e599803500022c745678aff0ee22c7c021827f166d010e2f6821c8053007c8528acf006a09fc00f8271007a3edc12f8b3315e62bfc57b8029166d00ee2178ddf109500ce01a8dcd162900a6290838f0bda08ca002c52b0a9215f2001c0350076069407a80ef016e2842000c0051652007c30a8003006601541b48c1f015e010c0298029091a3d3c0708001166d00a601980af0552000c02a8369183e00a46dc87bb00be14841ae80d315d5017e0018b3280a700cc05782a9000601541b48c1f005236e43dd842506ba14845994043803e010c01a403380a600d40198005003e2ca47818aea80a702bc0018005006a2ca45998389046a014c3e58425086a1f640708001011e2cdc13c8af6808700ec7814003803e017c30a80030c02229c021850f0a8e3cec0f18f088087229c295895b00861462001c003166d017e0018005165a09fc01a40039616156402a8107162a000c2928133078a017a099c4250006001400f813305520d743dd8db9041a2b3421d8ad08267007c22284411655041e0578acf00060004292820d1b721eec41b83c5000a2ca4070c035165e108458f40af80aa2c5202fc03501461bac26d81c703a61b8426a8a7514da00b41f583ed14ee23a443385f68007015458a838b159d000626d84d90a4a0eec10380031b7a0dcc3dd800080ab007c29b8005006a0d9c21f8b28800b00d400f8ef3162a00d400f8005085e109c5758491165d001600287bb1b720152002c4d709b2017c6e881070816102400284f906ba0e2c01a8aeb159e2c0c01d8de1057a351202fc7ed0f9201561068265046a00d45678af300aa2cca01ac01f15ba097c01a80af026a2c7402f8aeb085e374402987ed0e5e2ccc3e487c104ca21445798295166d017e00f80af01c2017c2798133165104d602f80af07b60b24070413388ea418415b40e19b4e)))) (q (q (ReplayFast.packedGroup 6 0x12ac4a140b19fca001a057c1d911c9026604c849a815714ac26240a383620ed204fc27d0669025e148809f13b5023e36b86370c7902360768c2f1339022e390807b800a39f203acee3110d01ce2d283ee800305b400040658b56068a02ec69f19e1015602a881080a3041c04a404d8b3a1684343404b87ba02e2023c5d70ba617541829082807b34ac31c4039861a0ca201ac0051c09008638f830d025637dc303400583fa3f0401c80a304f602dc05a82711c1a0cec3d48005006a3bf40108e1f1446254c50e8161140100d613886f31d420ba405a835b016e09ec01a80471c060bcc4ce8509025a1f9c16584af05563bda002c03903fa09ec706803500c636d446680ef05d202dc1f980b506b61ea405880a31f8200f40238e0305e6142442b8fc30156307c7bd899f079e001201ec03904f6383401a80631b6a03bc0fe80b707e602d41ad87a904e202c47e082df0c4a14e477e80211e5e190c17586151c3e11243f1884d091a02941c087190dda0d346bf8daa807307f401a867507da36d434780cb007a00e45b988a2807300f40fe80350cea0fb40318db5119a3fac349868f019200e4390802d0096032c2d8909d0b3e310460f403d83fa00d433a83ed00c636d44668feb0d261a3c06480390e4200f4016804d133a04b40f381f714de09040e5404d805a07f401a867507da018c6da88cd1fd61a4c34780c90072012e526805c807b00f40318fc116f100f603188cd19e100e67e0806305e218648408f2f1c2a184c6c38333211d00d604080771bd500ae42d885d109220d433b86e90be1009e37d845d07d1006632189fb18c90026031808c800f00245cf8b0b005600245cf8007004e023c00c803901e620ca013c02b00122e7c01b827f04e614cc00c8cc717f632a46888081004e00bc1238d1919020ef47188e2900f500ae01587071a4500ae0048b9f000e00e46638d110b4e00245cf802d10660f140288d1e804f34440518009173e348466380271a4609f4139802d141a088c68a8f850462091c640909b049a17947028018804f331c0668d1080333a141fe4009801200f413d802b0032348c6638db50442344200cc27f001336d40048d21004e348c3008bfb1a2209cc6638ca9092a32040ea8d15005a15246888bfb141a0ef400c8d18804f36d466385a70205002601389350012348c05e8cc6804f002469180271a2220cc1dd827b007a00ae68c80970695009e0048d23000e37345fd83c302523462004c027190201946da8d1100560e3c139827f198e32a45fd8259048208140448009077a283468c90911a2a013437282bb1fe2114c07d8401084a107468e4027806a009c03a8d22806b34642a0804b047608442ac8065006a331c03a8d2312ba1474794841b1042426c39d827117f609640394075842201946638db504e609fc688909b04b21052013c58b004d00d61c6838f1a2a3d4c6884027815e0d1428e8541009608ec1018b07018e14143b788130e821f646ff87c30eee16bc7d282170bce344408c8bfb004e022c03a8f591e2e00347b383a3018a0f640f6816f028e00d43f440c7815e147406385e70b5e20ac3e18fa5126902be1e180af17f5031e58389350a8208ec1c78473026a10f2057c3bb0232344203ac51d0476080c1c68b07004e022c1e18133015e031c2e78075026e2074412856d026a16ca09bc609009a0d0c6dc8dbd0e46140c1bb83a301f634742298c5c826b193434b86270e0600cc7a540758786022c013851d0476080c29f804d071a0d0c26e85050dc6204c325851b0e6e1cfc3ec87770e0601d40398f170746085c0f881690d36014a099c08b078602bc1e983d5004e08ec101853f009a0d0c28e841b1f46411410a85eb0efa1de46d4877702921cec3a187331bfe2074409807500e63c5c1d185b30ada195420381f102d21a6c236847082533d4c4188d148233001c6e64107804a3a9a07fc9d70252125c48640fd8a1e142402440f995ca0122076cc03186102b64b28123125101660e18a0a8093160c186857c804b0094137901a80530c340404025861e39ba00ac5d70e2e0054186856f0aea00a40248d2d004a198458984551d2216847378c11112e0b62024c0150ade0c342eb868713d20bb414c85a1002a15bc2ba85d70d0e2bf46e387170a5a02b2014c5d70e2e005403180490d0e15bc18680590532168448989f70cfe1154789857515fa096c342808113d2354c266846f010a0624076800b1722300c014405985da012600a85750c021c5c2eb80250cc200c45898e910c26191a012c0150aea15bc18685d705321fac43e82671bb1005638b85d71cca00542eb87171cca00943de80490b7e0bc402c4049804a1c5c73285d7010e3f744e881db17d9009638b8e650a1e197459388ab0092175c0e28063004a1ef44f48f3505e2133c4ed847b044d012638b80630a1e399445581c50bae00944f48f35017e1434178881913b60a442aa825b01f20e5c02480ec81f3285477b899d09663e4200ac0f50a1e142428a859918b600543c9829881eb009438b85bf02cd02be3eb8f5e8127134c62f4061807622b202cc7170c0e0a642cc8bb91c7d00962de8d5680170094118800b0d1642fc3e7831901fd002e012812d001608c402c81511cc5016638d80491c1a37f41fe40498092009438d800b0baa181c13e87ce8093) (q (ReplayFast.packedGroup 6 0x3c4040807904de01dc7e083871c2a185402e85390c2209448408f2f0f3e061c7ad80f301ee018423084650be60282030c1a71c3501760798061006a3f041c386430876061c7ad808100ee01e40788b0b00c6094446785391c2a420413782970c220b5c7428ffb099e1d4c1118007019634dc02e806517de33ba032c02d0bda296a030c0811dc6018c7e08dbe80a3134c1884013800a095c17682f100020194028806100e21c9408b8363089a024c00985e500e60222038c71b1b3a3834002825705da0bc416f806500a201840468071084a026c00589a7133224244a1814316be257c5fc80031351026e0008b57172a2e5c5c48a8b171602cc1388b4280e30bc4002808d0e363674038807380162e3a038c18f16bd019641e835480c318bc70b4057810a015a028c35500931a1429580490a8a03f40c380ab1b4e0d64342804d0a5601244a681868083018c78f80508063009c018830d0d4100c6192804c804f18042ff8711061a00c400a8f130102008671c80ce8027009c5208d5312b2004c46e8d53010a247c31789a30102290c005806b00422e240c8815c802723746a9831912b2281c521870d062605b400940279aa6009c0328a26804f3a1417880852192290c02088fb1196002c013404185e2021448f80211345009e0008b7b18710086005806b11c1007e0b6832b05ce01ac38181ed0ca2051474d8d1b06061b7c03087550ad2156c2af8627018203143d5804506ea163c0c640138136289a007c6f907ce3d446204001800207144664001804e000402088cd00c642ac45283650b721704007830d0b4e0bc438f8a09010a3eac72586f50262043c17485d50042004c016807100e6028c00f85fb183e35cc7b680d5070a1c04652811504da14f428f8b7f130e2f94071866b1775028e0008041004e233400780850262043c17882e90baa0084452844a80e7233400782f105d2175401088a506320c6c2254071919a004c016802700c6000437a80411f5604742e088d7144601c418c82730f2101c64a98a1d1dee1032009c00f119a0c340008063141222941b288a300260cc40ed88cd00c6003c178802705d217540108001008204c4087810b1c963eac85588a506ca170450a80711eda09cc439830b1ded01c616e8cd101463bda009c0131199009e0008041119a018c1f589e90402036a000c00f05e230ec6da88cd05d2180c2e085fd1bee00042dc88a5001e114422684cf21423a9435286ff1c16009c10480d6803f07842674001800201c446685c11c5617f43018ea30b722294031800f061a0d8c4fb88b300e6007c268847709c215343ed89e7183d01ce0708a4b18c901c646685fd0b72003c18680f4800323342fe85b9001e0c3407a88cd0b8238ac007806305be0bac48f800107d6134c0398c5f1b0a350c8238a4b00da050c0528e8f14810006007891f05d6233403182e91e6a38344e98319065e286446e80c3014a25644f98001140d003e00788cc80af0fd40c78c64801f003c100801384fa1e02007c00f000a0ff2007cdb5000a020c2e088a501520b7c13f827d1bea0714007812d016e004c4cf899d121202d44d38413133225244a28e36802709f40e280a9001e04b405b878103b22294002820f002637d40418603035e16e42e08e0b05da396c6fb899d1bb61144247818f00ad003e13e878103b607144528005041e004400782e904e60a446fa827f0106180c0d785b90b82398c069813b05da0fa46fb8f6b08fe42542278155029601cc4b58071178902de0028603035e170445285a7099e1e040eb85d90f0619a413540a98c02233200cc6b50031024e3b58071812601c403788ba8127232c036890e81130224027818e8113013c03e849f012501f64d4807d00c6020c4ce80a90112267a054c00307d635cc6d18361073d022633689a880fb018c04185750ade18041f58db5000617fc3438afd10a60d6c0078f71015216c44d94075864a079202bc4d31d463124633838f16c1013e0e289a8809b0d6c008830d1256015c03a86010506013413685ff009d01d602b82430a8e03f41ad8011061a24ac27d852f0c02181414180f904da0c2419d86af05e5015e2eb80150c0a14bc4e4909e809f19fc22a40379b1600dc58588cf0102094402780350c5e378c0bb80cc809f020403a8d8b1616233c040825104f609bc076831920223fec096803700ae013c65c405784a23a144678037199631f403e81fd1fda03c462280570a2e1fd4435877f0191015e088805680fb31f46658e851bc6279c07d82b900af342c16189ff016e253c51089ea809f16342f680ef00fa378c4f3805701f62e846428bff1a2e022402740fb843e145a077c5ed01ba0ab43c682f7193103b60968cfd193e308c65d82871fb602242c68785009e1e3c6b382a700ae037482640cd800e33cc6c485ed1741032e5d080068193107c22689d3212633ca063cc1b0792354205cc9631d1d02de4fc80a480e7124c4c9807280cb383418c82012192412c0328ecd0102022c6a1818f001602e448f81f1016d02e6070835300de36d45c540b792b2281c05c8a4680cb412c7068319219202dc48f8959140e291c0f58065014e022c6a140b7a192190c8258e852192029446680b6817b07b405cc0a700c902de82e80ac816b02d4193848d1b4e26b425489a6816b02d481289a6816b) (ReplayFast.packedGroup 6 0xc944d6401d80260c8c4a1401580260c644cd400d85ea00540f68013054626a400580a510fe220448485cd134e0fac742800d13420b7c4d2802f011a1fe200ac07500270c4c0058323064a0c6405080a50bca005414f808f0116019c049809900fe1c0c13081eb00261b740068083005e023476e401383d61c0c25681c91012201451090230e2a1eac00986270c52047c0c68ee90c9e0acc12e879c802b028400580a506320c94191894b1396222c03889dd1222007c4ea8319124e0bcc36180610259004e34e832f0f5600cc145818c801b2a4c742400b801a028400e8015017e004c192800b1aa60034002401d802a020470b802105da367c4ed800d00aa00040108d9f003a3834856802d04f616c2010cc1f005d00567fd9011017e002c74283931d0a0144006c0150016013c01080350bfe15d4798868715fa017401385e5038a003403e84cf0e7100862ff805d00521c5c43e8020809f1c5c01a86071fea00d479887170c0e17445dc800b001a013a010cb13004102ae2f2800900620bca028c29100a900160028050811b001404640a9800a03fa051c005215d02860028d46813f00146a1409d800a27c204dc00501750266002886e81270014436408f800a2352045c00511cd022600288d28107001446f407f800a22da03ac005118901c600288d080d700144714069800a2362033c005117d018e00283f680ab00141fc401b8036289a028c9a9133e26b44628943017a266a027c03519c500f601a81a8807700146e48082806301ec50f400d8bca0034027808501110036018800d006a01246bc81c5064a1e0486481d70aee38b414190a30baa174c2e8808f0a7200f428c85870c2a27f41274031806201d2006c03100e200342799036801b0c9c01a83250706018c78f8e2d0076003401a83250db61b6429585711de601fc31f403b806a0c9436d8383009238b2006c035064a0e0c1868e2c8013022c1f58a1701163a1416f89e9000a01ec0178009123603fc47489df03e237e43a487470eb21f8474d87fb208229c2004c919000a235c0458e8505da0b7c4f483eb00f600bc160805103e201ac4428883014a265c004806700d200ec3a387e10ff63b4c1cc800c807701ec0e28054801b0cbc3c587f102421f343ad8c911dbe1df401d8105001900260f880eb0e921d1c3ac878b0fc23a6c004406b83e2022c1f589e900a23a1417682df00f60014041802f00d603ac3a487470eb21e2c049812d042230240908e9b1462278a049c0351b6a03f45ca8b8b07920eec5a18cff1719022e04582df0cc5022e0e2808b05da01ec0178005010602345c3408b943a01ec049896f000a23040fa802f1266022c48140939232029404381ef00f600bc002808d01174024405874b0171021e00288d680ab00bc0028055126637e44b44055805e039c0178055126201ac4da407b80f2383418c807b00f2369c2468e0d06260c3401a8ef50baa35e4031802f11ae28544a980a700a207ec0b68a0080f7223c03cc063061a1c7c01a833e80ef00141fe407390720b841714071806a2282032c5d51de90186585830d02d501760248025061a3bfc0b54055814e03a2028c0c3018a2782017c005005e2244028802f004a00046bc8053802a40ec02682430a5e09bc4444051805e04944ce402f805e04f40178037861a049c01ac0010e0d00be017803700a2017401a402f806e11641758e85005d014681080bf005d00d601b8a1d123200dc01a8a1711ae287c50080a500a227b406290c903e217243848953144605b434e8052806f00dc01a8fbd123202fc0f98055065a050c50b88d7143e280405280c5201217243868653101220143d1803300760bec393405588b227b201bc91905e20d5476681e9219600d47de83570632285c46b8a0112a6116451180c502da27b402a8a5e806b00dc01a805d9b92287201ac0371f7a0a4412d89db0422098c10c8051143a27b448c8a01014a254c8648ec1144600d43d04051911e287201bcfbd0522096c4ed821104c6086427288c71aa60d5c27340358f5a0632017ca8711da0a8c4f24023875e0ec42848878800b07f40458005006a09ec33a401ba0de246a004c7fb0f9a0482002c08100ba1864002805d1616021a002cfc1119e001400480f100ca0a5c039805d01e603dc585806301ba36d400d8023174234dc742809f1ff6172c2018a15123628b408482930149008e6648be71996328466186bf0a3e3f54017842512463cb200dc01b07b6022c174401b961603dc078808100f201dc02e807301e6018c0048db500ca082c78a828300463a1403d8ffb063200dc3798111003601447ea4023834e02640be8023022605cc030400981e601cc032805d010201e407880f7001209f41288db50416024c17a831f00e20b3a049c7f501e601940408079031605f407b80f1029a20b402e8b0b01361e7c28a83ad0846024a04dc08101ee03c40a6882d0fea05f402e8b0b10d6024e0b982d1025e1a8a004c08101e6018c032807901e203dc14180090002218c29a8595029a0b540c082be80e701cc07b8001013d01ce052802d00ba02040798b0b04a236d40038a5b016219c4063401b8dde1bc4174805d010201dc07880f71616018c00d855708d202741d58f39015e1462038c42502720ffa032c0f7000a09bc19a406185a21a8a02ec8cf006a))) (q (q (ReplayFast.packedGroup 5 0x640038721014a0074864808b0e0a00340128089006a01c439582df00fe002418c8067011e1a740b680870ac640cc02f805b0202211201ac0a5004a0224329800d003a001c864808b0e0a172c03f8319011e011406c808680673a140034025800e0bac742401b92ae001a00cc00900ce07ac03f4001a192002c2128001013e00640454001a192002c00d8e851c1a109418c8313014a0b7c152805705d600044fd892912ca284c4ff81430246010a000d0c900361c2418982df084a319400080250ca619cc4228847105e00d401980ac806b245c091895080671a7402285e90d790096823891480030004864863500371094019400b84021c8419e82f11b6a006c000800b1c1a09ec5f7401b806a0804054801b098e009443d809712aa02744cf801100d227bc10989ce8037433c00d8038806b080461e40338066006400940038006287a002c003000900ce001904a8063000c5bc40278006028a012c00300c5008e00185848043000c4b0401f8006283a00ec00300d5005e00189248027000c52e4011800628ba007c0291235003670680068013223c003c0770007001c00680090006003c01a8e170b610036007802d01522e3a004c0130022001c0078025001a005c71c87e71b6a0e6c00440178022001c0674013804e004a008c013004e000c0078035009218146da801704860d6c41e805315ca00441478c35001a425423f8032802f18142b7867f0aea0074008835a8027003c00b8047003e003c00b80470026370c27d87a501a20b4c38f859a802f003c0098023002e004484183b30d5a06e400f40178026003c10785090766005c73880211c2e04b4174800f0bca00f452c807d015500867cd8509201a0eca009c013000e003c04a8047003e00940304013801e385a001c003000f003c040400384f6001c0268002800f009c13d8e0d05d1000e001800f0042004c003811b0081004e010800f0026228c0048073000d004e007801300190086007803f004200342eb8091006100866d7803f014a3ad40b9400f8042003c13d8251203500c672c809a80430084757800e80430c3401085e5114600c2010c13d006d003e03c8db5061a01ec01e85d1006a012c01680210076307c00785b080970c3403d803d0ba60fac1688fe1114500e6016808511c100ce20b8beb144d00a62b18709005220ec42789c5034100a63a6875d027e073c4584019884a0062007c6f3001d009e01a8064804300d401c401f806a3bd200ec04b0f71005661d803500ed004e01a8d78801b00340098001002a0284706871f0d2900560508013001a0132009c00d20360282006c013132a007400a8013001a) (ReplayFast.packedGroup 3 0x4c00485ab000e432400a800b014a1c0c0068e0d1d0a33c44478313063200bc00282eb003207b405e80a700b10066003800b014a00344a783491201004e00682a5001f001c86480150012002c052800d1d0a33c416f85ab001e00c2004c0070016029400690c900263a1416f8009135a0a9451180291251002600390c91d0a004c00580a5001a0bac49489ff0692288a000c00721920004004800b084a190c0428db507fd00060038da71c1a002c86484250c86223c8008000801b001c005800d091a369c003400d800e3834052801d001a01d42b2801b000e4324045803305be0c6404780690b5600ac2d4400d8036)) (q (ReplayFast.packedGroup 2 0x5c0068001000e07c4001806d002200247068e85111e0c6416f8021003e029c65887650ece1d643a580e502c5000600080070016029400680051432003c48f810d0692274c22c89f2801f001c00580a50002001450c8563001a000450c89a300de001c0058023004e037a002c007202a0014016800e800b) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23582 : (runProg 6 (evenMask 217) (s23582,get4 s23582 0) p23582).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h44 h76 h82 h86 h88 h90 h96 h100 h102 h104 h108
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s23582 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3746,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u96 (R u79 Z794 79) 96),(R (R (R Z5522 u26 26) u90 90) u100 100),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2087,(R (R Z6987 u44 44) u108 108),Z2087,Z2087⟩,(R u104 Z2897 104)⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4199 u26 26) u90 90),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u86 Z1122 86),(R Z5774 u100 100),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2339,(R (R Z7338 u44 44) u108 108),Z2339,Z2339⟩,Z3108⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4907 u26 26) u76 76) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1473,(R Z6387 u88 88),Z1473,Z1473⟩,⟨(R u49 Z2521 49),Z7591,(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3264⟩,⟨⟨(R u79 Z658 79),Z5168,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1813 u100 100),Z6790,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2696 u100 100),(R (R Z7843 u44 44) u108 108),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3799,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z960,(R (R (R Z5549 u26 26) u90 90) u100 100),Z960,Z960⟩,⟨Z2134,Z7034,Z2134,Z2134⟩,(R u113 Z2958 113)⟩,⟨⟨Z244,(R (R Z4389 u26 26) u90 90),Z244,Z244⟩,⟨Z1189,(R Z5807 u102 102),Z1189,Z1189⟩,⟨Z2358,(R Z7399 u88 88),Z2358,Z2358⟩,(R u127 Z3151 127)⟩,⟨⟨Z470,(R (R (R Z4973 u26 26) u76 76) u90 90),Z470,Z470⟩,⟨(R u86 Z1535 86),(R (R Z6612 u44 44) u108 108),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2544 49),(R (R Z7679 u44 44) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨Z696,(R (R Z5227 u26 26) u90 90),Z696,Z696⟩,⟨Z1894,Z6826,Z1894,Z1894⟩,(R u113 Z2744 113),Z3574⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3848,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z989,(R (R Z5568 u26 26) u90 90),Z989,Z989⟩,⟨Z2172,Z7128,Z2172,Z2172⟩,(R Z3013 u90 90)⟩,⟨⟨(R u15 Z305 15),(R Z4758 u100 100),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1341,Z5853,Z1341,Z1341⟩,⟨Z2381,(R Z7498 u88 88),Z2381,Z2381⟩,Z3201⟩,⟨⟨(R u15 Z517 15),(R Z5047 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6715,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2598 49),Z7744,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3375⟩,⟨⟨Z723,(R Z5283 u102 102),Z723,Z723⟩,⟨Z1933,(R (R Z6869 u44 44) u108 108),Z1933,Z1933⟩,(R u86 Z2794 86),Z3637⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3879,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1048 u22 22),(R Z5615 u100 100),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2236 u108 108),(R (R Z7164 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3051 127)⟩,⟨⟨Z359,(R (R Z4822 u26 26) u90 90),Z359,Z359⟩,⟨Z1402,Z6087,Z1402,Z1402⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7530 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3235 63)⟩,⟨⟨(R Z588 u44 44),(R (R Z5112 u26 26) u90 90),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6744,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2663,(R (R Z7788 u44 44) u108 108),Z2663,Z2663⟩,Z3451⟩,⟨⟨(R u79 Z748 79),(R Z5465 u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z2009 104),(R (R Z6927 u44 44) u108 108),(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u127 Z2852 127),Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3760,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u86 (R u82 Z902 82) 86),(R (R Z5526 u26 26) u90 90),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨Z2104,Z6999,Z2104,Z2104⟩,Z2912⟩,⟨⟨(R u1 Z200 1),Z4232,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1132,(R Z5785 u100 100),Z1132,Z1132⟩,⟨Z2345,Z7349,Z2345,Z2345⟩,(R Z3118 u108 108)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4923 u26 26) u76 76) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1491,(R (R Z6475 u44 44) u108 108),Z1491,Z1491⟩,⟨(R u113 Z2526 113),(R (R Z7625 u44 44) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u63 Z3269 63)⟩,⟨⟨Z671,Z5179,Z671,Z671⟩,⟨Z1821,(R Z6795 u88 88),Z1821,Z1821⟩,⟨Z2700,(R (R Z7847 u44 44) u108 108),Z2700,Z2700⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3814,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z965 u81 81),(R (R (R Z5553 u26 26) u90 90) u102 102),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2142,Z7065,Z2142,Z2142⟩,Z2976⟩,⟨⟨(R Z270 u22 22),(R (R Z4409 u26 26) u90 90),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R Z1204 u22 22) u32 32),(R Z5814 u102 102),(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨Z2362,(R (R Z7429 u44 44) u108 108),Z2362,Z2362⟩,(R u127 Z3162 127)⟩,⟨⟨(R Z484 u26 26),(R (R (R Z4978 u26 26) u76 76) u90 90),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u86 Z1546 86),(R (R Z6655 u44 44) u108 108),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2568 113),Z7693,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3320⟩,⟨⟨Z704,(R (R Z5232 u26 26) u90 90),Z704,Z704⟩,⟨Z1912,Z6837,Z1912,Z1912⟩,Z2765,Z3585⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3860,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u82 Z1000 82),(R (R Z5573 u26 26) u90 90),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R Z2184 u108 108),Z7133,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R Z3017 u90 90)⟩,⟨⟨(R u79 Z328 79),(R Z4775 u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1366,(R Z5975 u88 88),Z1366,Z1366⟩,⟨(R Z2395 u102 102),(R Z7509 u88 88),(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3211⟩,⟨⟨(R u15 Z525 15),Z5072,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6723,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2623 113),Z7758,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3394⟩,⟨⟨(R u15 Z731 15),(R (R Z5418 u26 26) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1943,(R (R Z6876 u44 44) u108 108),Z1943,Z1943⟩,(R u63 Z2814 63),Z3644⟩⟩,⟨⟨⟨Z152,Z3885,Z152,Z152⟩,⟨(R u86 Z1057 86),(R Z5675 u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2241,Z7168,Z2241,Z2241⟩,(R u127 Z3062 127)⟩,⟨⟨(R Z377 u40 40),(R (R Z4859 u100 100) u102 102),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R (R Z1416 u26 26) u32 32),Z6131,(R (R Z1416 u26 26) u32 32),(R (R Z1416 u26 26) u32 32)⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R (R Z7552 u44 44) u88 88) u108 108),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u15 Z619 15),(R Z5149 u100 100),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1765,Z6768,Z1765,Z1765⟩,⟨Z2667,(R (R Z7803 u44 44) u108 108),Z2667,Z2667⟩,Z3456⟩,⟨⟨Z758,Z5484,Z758,Z758⟩,⟨Z2029,(R Z6948 u88 88),Z2029,Z2029⟩,Z2863,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3764,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,(R (R Z5530 u26 26) u90 90),Z917,Z917⟩,⟨Z2110,Z7014,Z2110,Z2110⟩,(R u113 Z2940 113)⟩,⟨⟨(R u65 Z221 65),(R Z4332 u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1154,(R Z5792 u102 102),Z1154,Z1154⟩,⟨Z2350,(R (R Z7365 u44 44) u108 108),Z2350,Z2350⟩,(R Z3122 u108 108)⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4952 u26 26) u76 76) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1497 u95 95),Z6539,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u113 Z2531 113),(R (R Z7647 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3292 127)⟩,⟨⟨Z688,Z5188,Z688,Z688⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z6802 u88 88),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u49 Z2719 49),Z7852,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3827,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z970,(R (R (R Z5557 u26 26) u90 90) u102 102),Z970,Z970⟩,⟨Z2146,(R Z7085 u88 88),Z2146,Z2146⟩,(R Z2990 u26 26)⟩,⟨⟨(R u86 Z276 86),(R (R Z4416 u26 26) u90 90),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1247,Z5824,Z1247,Z1247⟩,⟨Z2366,(R (R Z7456 u44 44) u108 108),Z2366,Z2366⟩,(R u127 Z3166 127)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5013 u76 76) u100 100),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u96 Z1644 96),(R (R Z6676 u44 44) u108 108),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2572 113),(R (R Z7723 u44 44) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3325⟩,⟨⟨Z712,(R Z5249 u102 102),Z712,Z712⟩,⟨(R Z1919 u102 102),Z6845,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R Z2777 u22 22),Z3595⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u82 Z1010 82),(R (R Z5579 u26 26) u90 90),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R Z2188 u108 108),(R (R Z7140 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u63 Z3024 63)⟩,⟨⟨(R u79 Z340 79),(R (R Z4799 u26 26) u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1375,Z6015,Z1375,Z1375⟩,⟨(R Z2399 u102 102),(R (R (R Z7517 u44 44) u88 88) u108 108),(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3220⟩,⟨⟨(R u79 Z555 79),(R (R Z5103 u26 26) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1712,Z6729,Z1712,Z1712⟩,⟨(R u113 Z2634 113),(R (R Z7762 u44 44) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3415⟩,⟨⟨(R u15 Z737 15),(R (R Z5423 u26 26) u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1977,Z6881,Z1977,Z1977⟩,(R u127 Z2834 127),Z3654⟩⟩,⟨⟨⟨Z161,(R (R Z3996 u26 26) u90 90),Z161,Z161⟩,⟨(R u86 (R u82 Z1108 82) 86),(R (R Z5755 u100 100) u102 102),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2318,Z7304,Z2318,Z2318⟩,Z3086⟩,⟨⟨(R u104 Z386 104),(R Z4871 u102 102),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u96 Z1438 96),Z6255,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u104 Z2494 104),(R (R (R Z7559 u44 44) u88 88) u108 108),(R u104 Z2494 104),(R u104 Z2494 104)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z634 15),(R Z5156 u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1786,(R (R Z6774 u44 44) u108 108),Z1786,Z1786⟩,⟨Z2680,(R (R Z7811 u44 44) u108 108),Z2680,Z2680⟩,Z3465⟩,⟨⟨(R u15 Z763 15),(R (R Z5513 u26 26) u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z2076 104),(R Z6955 u88 88),(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R Z2880 u40 40),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3773,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z948,(R (R (R Z5544 u26 26) u90 90) u100 100),Z948,Z948⟩,⟨Z2122,(R (R Z7029 u44 44) u108 108),Z2122,Z2122⟩,(R u113 Z2952 113)⟩,⟨⟨(R u65 Z233 65),(R (R Z4376 u26 26) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5799 u102 102),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2354,(R (R Z7391 u44 44) u108 108),Z2354,Z2354⟩,(R u63 Z3126 63)⟩,⟨⟨(R u65 Z452 65),(R (R (R (R Z4969 u26 26) u76 76) u90 90) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 (R u86 Z1528 86) 96),Z6559,(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z7662 u44 44) u108 108),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,(R u127 Z3296 127)⟩,⟨⟨Z692,(R (R Z5222 u26 26) u90 90),Z692,Z692⟩,⟨Z1875,(R (R Z6813 u44 44) u108 108),Z1875,Z1875⟩,(R u113 Z2733 113),Z3559⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3831,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z978,(R (R Z5562 u26 26) u90 90),Z978,Z978⟩,⟨Z2156,(R Z7093 u88 88),Z2156,Z2156⟩,Z3002⟩,⟨⟨(R u86 Z290 86),(R (R Z4742 u76 76) u102 102),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5839,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2375,(R (R Z7482 u44 44) u108 108),Z2375,Z2375⟩,Z3195⟩,⟨⟨(R Z510 u90 90),(R (R Z5024 u76 76) u102 102),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u96 (R Z1655 u95 95) 96),(R (R Z6684 u44 44) u108 108),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z7727,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3352⟩,⟨⟨Z718,(R Z5275 u100 100),Z718,Z718⟩,⟨Z1929,(R (R Z6851 u44 44) u108 108),Z1929,Z1929⟩,(R u86 Z2783 86),Z3620⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1021 u88 88),(R (R Z5583 u26 26) u90 90),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R Z2212 u44 44),(R (R Z7158 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u63 Z3037 63)⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4817 u26 26) u90 90) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1390 u95 95),Z6064,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z7526 u44 44) u88 88) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3227⟩,⟨⟨Z567,(R (R Z5108 u26 26) u90 90),Z567,Z567⟩,⟨Z1733,Z6737,Z1733,Z1733⟩,⟨Z2647,Z7766,Z2647,Z2647⟩,Z3434⟩,⟨⟨(R u79 Z743 79),(R (R Z5428 u26 26) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2002 u40 40),Z6891,(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u127 Z2846 127),Z3665⟩⟩,⟨⟨⟨Z179,(R (R Z4133 u26 26) u90 90),Z179,Z179⟩,⟨(R u86 Z1112 86),(R (R Z5759 u100 100) u102 102),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2328,(R Z7316 u88 88),Z2328,Z2328⟩,(R Z3097 u44 44)⟩,⟨⟨(R Z400 u88 88),Z4879,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1453,(R Z6371 u88 88),Z1453,Z1453⟩,⟨(R u49 Z2511 49),(R Z7563 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z647 79),(R Z5162 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1791,Z6778,Z1791,Z1791⟩,⟨Z2688,(R (R Z7834 u44 44) u108 108),Z2688,Z2688⟩,Z3501⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R (R Z5517 u26 26) u90 90),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6974,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,(R Z2885 u40 40),Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5523 u26 26) u90 90) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2089,Z6993,Z2089,Z2089⟩,(R u104 Z2899 104)⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z4213 u100 100),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z5775 u100 100),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2342,Z7340,Z2342,Z2342⟩,Z3110⟩,⟨⟨(R u1 Z423 1),(R (R Z4911 u76 76) u100 100),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1478,(R (R Z6431 u44 44) u108 108),Z1478,Z1478⟩,⟨(R u49 Z2522 49),(R (R Z7592 u44 44) u108 108),(R u49 Z2522 49),(R u49 Z2522 49)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z659 79),Z5173,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1814 u100 100),Z6791,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2697 u100 100),(R (R Z7844 u44 44) u108 108),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3517⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3800,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z961,(R (R (R Z5550 u26 26) u90 90) u100 100),Z961,Z961⟩,⟨Z2135,Z7035,Z2135,Z2135⟩,Z2961⟩,⟨⟨Z247,(R (R Z4391 u26 26) u90 90),Z247,Z247⟩,⟨Z1192,(R Z5810 u102 102),Z1192,Z1192⟩,⟨Z2359,(R Z7401 u88 88),Z2359,Z2359⟩,(R u127 Z3152 127)⟩,⟨⟨Z472,(R (R (R Z4975 u26 26) u76 76) u90 90),Z472,Z472⟩,⟨(R u96 (R u86 Z1540 86) 96),Z6615,(R u96 (R u86 Z1540 86) 96),(R u96 (R u86 Z1540 86) 96)⟩,⟨(R u49 Z2546 49),(R (R Z7680 u44 44) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3317⟩,⟨⟨Z697,(R (R Z5228 u26 26) u90 90),Z697,Z697⟩,⟨Z1896,(R (R Z6834 u44 44) u108 108),Z1896,Z1896⟩,(R u113 Z2745 113),Z3575⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z991 u18 18),(R (R Z5569 u26 26) u90 90),(R Z991 u18 18),(R Z991 u18 18)⟩,⟨Z2179,Z7129,Z2179,Z2179⟩,(R Z3014 u90 90)⟩,⟨⟨(R u15 Z308 15),Z4764,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1343,Z5863,Z1343,Z1343⟩,⟨Z2384,(R Z7502 u88 88),Z2384,Z2384⟩,Z3203⟩,⟨⟨(R u15 Z518 15),(R (R Z5059 u26 26) u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6717 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2610 49),Z7746,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3378⟩,⟨⟨(R u15 Z726 15),(R Z5284 u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1934,Z6872,Z1934,Z1934⟩,(R u86 Z2797 86),Z3639⟩⟩,⟨⟨⟨Z139,Z3880,Z139,Z139⟩,⟨(R u86 Z1051 86),(R Z5618 u102 102),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2237 u108 108),(R (R Z7165 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 Z3056 127)⟩,⟨⟨Z365,(R (R Z4823 u26 26) u90 90),Z365,Z365⟩,⟨Z1403,Z6095,Z1403,Z1403⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z7534 u44 44) u88 88) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3237 63)⟩,⟨⟨(R Z590 u44 44),(R (R Z5113 u26 26) u90 90),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6745,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2664,(R (R Z7789 u44 44) u108 108),Z2664,Z2664⟩,Z3452⟩,⟨⟨(R u79 Z751 79),(R Z5467 u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z2010 104),Z6929,(R u104 Z2010 104),(R u104 Z2010 104)⟩,Z2855,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3761,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u86 (R u82 Z903 82) 86),(R (R Z5527 u26 26) u90 90),(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨Z2105,(R (R Z7004 u44 44) u108 108),Z2105,Z2105⟩,(R u49 Z2920 49)⟩,⟨⟨(R u1 Z201 1),(R (R Z4313 u26 26) u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1133,(R Z5789 u102 102),Z1133,Z1133⟩,⟨Z2347,Z7350,Z2347,Z2347⟩,Z3119⟩,⟨⟨(R u65 Z437 65),(R (R Z4927 u76 76) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1494 u95 95),(R (R Z6476 u44 44) u108 108),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u113 Z2527 113),(R (R Z7626 u44 44) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u63 Z3270 63)⟩,⟨⟨Z677,Z5183,Z677,Z677⟩,⟨Z1822,(R Z6796 u88 88),Z1822,Z1822⟩,⟨(R u49 Z2706 49),(R (R Z7848 u44 44) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3816,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z966 u81 81),(R (R (R Z5554 u26 26) u90 90) u102 102),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2143,Z7072,Z2143,Z2143⟩,Z2977⟩,⟨⟨(R Z271 u22 22),(R (R Z4411 u26 26) u90 90),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R Z1205 u22 22),Z5817,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2363,(R (R Z7439 u44 44) u108 108),Z2363,Z2363⟩,(R u127 Z3163 127)⟩,⟨⟨(R Z485 u26 26),(R (R Z4981 u76 76) u100 100),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6659,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2569 113),(R (R Z7700 u44 44) u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3322⟩,⟨⟨Z706,(R (R Z5233 u26 26) u90 90),Z706,Z706⟩,⟨Z1913,Z6839,Z1913,Z1913⟩,Z2767,Z3589⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3861,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1004,(R (R Z5575 u26 26) u90 90),Z1004,Z1004⟩,⟨(R Z2185 u108 108),Z7134,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3018⟩,⟨⟨(R u79 Z331 79),Z4777,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1369,Z5991,Z1369,Z1369⟩,⟨(R Z2396 u102 102),(R Z7511 u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3214⟩,⟨⟨(R u15 Z531 15),(R (R Z5088 u26 26) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6726 u44 44) u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2624 113),(R (R Z7759 u44 44) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3395⟩,⟨⟨(R u15 Z732 15),(R (R Z5419 u26 26) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1944,(R (R Z6877 u44 44) u108 108),Z1944,Z1944⟩,(R u63 Z2815 63),Z3645⟩⟩,⟨⟨⟨Z158,Z3886,Z158,Z158⟩,⟨(R u86 Z1058 86),(R Z5676 u102 102),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2295,Z7169,Z2295,Z2295⟩,(R u127 Z3063 127)⟩,⟨⟨(R Z378 u40 40),(R Z4861 u100 100),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u96 Z1425 96),(R (R Z6151 u44 44) u108 108),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R Z2477 u44 44),(R Z7553 u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u63 Z3244 63)⟩,⟨⟨(R u15 Z620 15),(R Z5150 u100 100),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1770,Z6769,Z1770,Z1770⟩,⟨Z2670,(R (R Z7808 u44 44) u108 108),Z2670,Z2670⟩,Z3458⟩,⟨⟨(R u15 Z759 15),(R (R Z5509 u26 26) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z2064 104),(R Z6949 u88 88),(R u104 Z2064 104),(R u104 Z2064 104)⟩,Z2870,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3765,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z922,(R (R Z5531 u26 26) u90 90),Z922,Z922⟩,⟨Z2112,(R (R Z7022 u44 44) u108 108),Z2112,Z2112⟩,(R u113 Z2943 113)⟩,⟨⟨(R u65 Z225 65),Z4360,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1155,(R Z5796 u102 102),Z1155,Z1155⟩,⟨Z2351,(R (R Z7388 u44 44) u108 108),Z2351,Z2351⟩,(R Z3123 u108 108)⟩,⟨⟨(R u65 Z447 65),(R Z4958 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1500,Z6540,Z1500,Z1500⟩,⟨(R u113 Z2532 113),Z7650,(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u127 Z3293 127)⟩,⟨⟨Z689,Z5189,Z689,Z689⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z6803 u88 88),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,(R u113 Z2727 113),Z3550⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3828,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z975,(R (R (R Z5558 u26 26) u90 90) u102 102),Z975,Z975⟩,⟨Z2153,(R (R (R Z7090 u44 44) u88 88) u108 108),Z2153,Z2153⟩,Z2992⟩,⟨⟨(R u86 Z281 86),(R (R Z4420 u26 26) u90 90),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R Z1259 u26 26),Z5828,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2367,(R (R Z7463 u44 44) u108 108),Z2367,Z2367⟩,Z3175⟩,⟨⟨(R Z507 u76 76),(R (R Z5014 u76 76) u100 100),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u96 Z1645 96),(R (R Z6679 u44 44) u108 108),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2573 113),(R (R Z7724 u44 44) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3326⟩,⟨⟨Z715,(R (R Z5268 u100 100) u102 102),Z715,Z715⟩,⟨(R Z1920 u102 102),Z6846,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R Z2778 u22 22),Z3596⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u82 Z1011 82),(R (R Z5580 u26 26) u90 90),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2189,Z7142,Z2189,Z2189⟩,(R u63 Z3025 63)⟩,⟨⟨(R u79 Z341 79),(R (R Z4813 u26 26) u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1376,Z6019,Z1376,Z1376⟩,⟨(R Z2400 u102 102),(R Z7518 u88 88),(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3221⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5105 u26 26) u90 90) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1723,Z6732,Z1723,Z1723⟩,⟨(R u113 Z2635 113),Z7763,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3420⟩,⟨⟨(R u15 Z739 15),(R (R Z5424 u26 26) u90 90),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1989,Z6882,Z1989,Z1989⟩,(R u127 Z2837 127),Z3656⟩⟩,⟨⟨⟨Z164,(R (R (R Z4065 u26 26) u76 76) u90 90),Z164,Z164⟩,⟨(R u86 (R u82 Z1109 82) 86),(R (R Z5756 u100 100) u102 102),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2319,(R Z7307 u88 88),Z2319,Z2319⟩,Z3093⟩,⟨⟨(R u104 Z392 104),(R Z4872 u102 102),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z6275 u44 44) u108 108),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u104 Z2495 104),(R (R (R Z7560 u44 44) u88 88) u108 108),(R u104 Z2495 104),(R u104 Z2495 104)⟩,(R u127 Z3250 127)⟩,⟨⟨Z643,(R Z5158 u102 102),Z643,Z643⟩,⟨Z1787,Z6775,Z1787,Z1787⟩,⟨Z2682,Z7813,Z2682,Z2682⟩,Z3467⟩,⟨⟨(R u15 Z765 15),(R (R Z5514 u26 26) u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R Z6957 u88 88),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,(R Z2882 u40 40),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3774,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z949,(R (R (R Z5546 u26 26) u90 90) u100 100),Z949,Z949⟩,⟨Z2130,(R (R Z7030 u44 44) u108 108),Z2130,Z2130⟩,(R u113 Z2953 113)⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4384 u26 26) u90 90) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5801 u102 102),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2355,Z7392,Z2355,Z2355⟩,(R u63 Z3127 63)⟩,⟨⟨Z455,(R (R (R (R Z4970 u26 26) u76 76) u90 90) u102 102),Z455,Z455⟩,⟨(R u96 Z1529 96),Z6564,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨Z2541,Z7665,Z2541,Z2541⟩,(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨Z693,(R (R Z5223 u26 26) u90 90),Z693,Z693⟩,⟨Z1880,Z6815,Z1880,Z1880⟩,(R u113 Z2738 113),Z3560⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3832,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z980,(R (R Z5564 u26 26) u90 90),Z980,Z980⟩,⟨Z2168,(R Z7094 u88 88),Z2168,Z2168⟩,Z3005⟩,⟨⟨(R Z295 u102 102),(R Z4744 u76 76),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5843,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2377,Z7487,Z2377,Z2377⟩,Z3198⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5025 u76 76) u102 102),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u96 (R (R Z1656 u88 88) u95 95) 96),(R (R Z6687 u44 44) u108 108),(R u96 (R (R Z1656 u88 88) u95 95) 96),(R u96 (R (R Z1656 u88 88) u95 95) 96)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z7733,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3357⟩,⟨⟨Z719,(R Z5278 u102 102),Z719,Z719⟩,⟨Z1930,(R (R Z6858 u44 44) u108 108),Z1930,Z1930⟩,(R u86 Z2788 86),Z3632⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3876,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1023,(R (R Z5584 u26 26) u90 90),Z1023,Z1023⟩,⟨(R Z2214 u44 44),Z7159,(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3045 127)⟩,⟨⟨Z349,(R (R Z4818 u26 26) u90 90),Z349,Z349⟩,⟨(R Z1392 u95 95),Z6072,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7527 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3228⟩,⟨⟨Z579,(R (R Z5109 u26 26) u90 90),Z579,Z579⟩,⟨Z1735,Z6738,Z1735,Z1735⟩,⟨Z2656,Z7767,Z2656,Z2656⟩,Z3437⟩,⟨⟨(R u79 Z744 79),(R (R Z5429 u26 26) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z2004 104),Z6893,(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u127 Z2847 127),Z3668⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4135 u26 26) u90 90),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R Z5762 u100 100),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2329,(R Z7318 u88 88),Z2329,Z2329⟩,Z3099⟩,⟨⟨Z406,Z4888,Z406,Z406⟩,⟨Z1466,(R Z6379 u88 88),Z1466,Z1466⟩,⟨(R u49 Z2514 49),(R Z7564 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z648 79),(R Z5163 u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1808,(R Z6779 u88 88),Z1808,Z1808⟩,⟨Z2691,(R (R Z7835 u44 44) u108 108),Z2691,Z2691⟩,Z3503⟩,⟨⟨(R u79 Z788 79),(R (R Z5518 u26 26) u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R (R Z6977 u44 44) u108 108),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,Z2886,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3758,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5524 u26 26) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2090,(R (R Z6996 u44 44) u108 108),Z2090,Z2090⟩,(R u104 Z2902 104)⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z4215 u100 100),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1129,(R Z5779 u100 100),Z1129,Z1129⟩,⟨Z2343,Z7342,Z2343,Z2343⟩,Z3112⟩,⟨⟨(R u1 Z424 1),(R (R Z4912 u76 76) u102 102),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1479,Z6455,Z1479,Z1479⟩,⟨(R u49 Z2524 49),(R (R Z7600 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z660 79),Z5174,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1815 u100 100),(R Z6793 u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2698 u100 100),(R (R Z7845 u44 44) u108 108),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3519⟩⟩,⟨⟨⟨Z35,Z3810,Z35,Z35⟩,⟨Z963,(R (R (R Z5551 u26 26) u90 90) u102 102),Z963,Z963⟩,⟨Z2136,Z7058,Z2136,Z2136⟩,Z2965⟩,⟨⟨Z256,(R (R Z4396 u26 26) u90 90),Z256,Z256⟩,⟨Z1201,(R Z5812 u102 102),Z1201,Z1201⟩,⟨Z2360,(R (R (R Z7406 u44 44) u88 88) u108 108),Z2360,Z2360⟩,(R u127 Z3153 127)⟩,⟨⟨(R Z482 u26 26),(R (R (R Z4976 u26 26) u76 76) u90 90),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u96 (R u86 Z1541 86) 96),Z6623,(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨(R u49 Z2547 49),(R (R Z7681 u44 44) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3318⟩,⟨⟨Z702,(R (R Z5229 u26 26) u90 90),Z702,Z702⟩,⟨Z1897,Z6835,Z1897,Z1897⟩,Z2750,Z3578⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3858,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z998 82),(R (R Z5570 u26 26) u90 90),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2181,Z7131,Z2181,Z2181⟩,(R Z3015 u90 90)⟩,⟨⟨(R u15 Z309 15),(R (R Z4770 u26 26) u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1362,Z5864,Z1362,Z1362⟩,⟨Z2386,(R Z7504 u88 88),Z2386,Z2386⟩,Z3208⟩,⟨⟨(R u15 Z519 15),(R Z5063 u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6720,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2621 113),(R (R Z7754 u44 44) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3380⟩,⟨⟨(R u15 Z728 15),Z5295,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1941,(R (R Z6874 u44 44) u108 108),Z1941,Z1941⟩,(R Z2800 u102 102),Z3641⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨(R u86 Z1052 86),(R Z5621 u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2238 u108 108),(R (R Z7166 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u127 Z3057 127)⟩,⟨⟨(R Z375 u40 40),(R (R Z4824 u26 26) u90 90),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1404,Z6096,Z1404,Z1404⟩,⟨Z2454,(R (R (R Z7541 u44 44) u88 88) u108 108),Z2454,Z2454⟩,(R u63 Z3238 63)⟩,⟨⟨(R Z591 u44 44),(R (R Z5114 u26 26) u90 90),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6764,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2665,(R (R Z7790 u44 44) u108 108),Z2665,Z2665⟩,Z3454⟩,⟨⟨(R u79 Z755 79),(R Z5469 u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 Z2013 104),(R (R Z6941 u44 44) u108 108),(R u104 Z2013 104),(R u104 Z2013 104)⟩,Z2859,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3762,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 (R u82 Z909 82) 86),(R (R Z5528 u26 26) u90 90),(R u86 (R u82 Z909 82) 86),(R u86 (R u82 Z909 82) 86)⟩,⟨Z2108,(R (R Z7011 u44 44) u108 108),Z2108,Z2108⟩,(R u49 Z2921 49)⟩,⟨⟨(R u1 Z212 1),(R (R Z4315 u26 26) u90 90),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1135,(R Z5790 u102 102),Z1135,Z1135⟩,⟨Z2348,(R (R Z7357 u44 44) u108 108),Z2348,Z2348⟩,(R Z3120 u108 108)⟩,⟨⟨(R u65 Z440 65),(R (R Z4928 u76 76) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1495 u95 95),(R (R Z6515 u44 44) u108 108),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 Z2528 113),(R (R Z7638 u44 44) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u63 Z3272 63)⟩,⟨⟨Z679,Z5186,Z679,Z679⟩,⟨Z1828,(R Z6798 u88 88),Z1828,Z1828⟩,⟨(R u49 Z2707 49),Z7850,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3817,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z967 u81 81),(R (R (R Z5555 u26 26) u90 90) u102 102),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2144,(R (R Z7077 u44 44) u108 108),Z2144,Z2144⟩,Z2986⟩,⟨⟨(R Z272 u22 22),(R (R Z4413 u26 26) u90 90),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R (R Z1208 u22 22) u32 32),Z5819,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2364,Z7440,Z2364,Z2364⟩,(R u127 Z3164 127)⟩,⟨⟨Z492,(R (R Z4993 u76 76) u102 102),Z492,Z492⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6667,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2570 113),(R (R Z7707 u44 44) u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3323⟩,⟨⟨Z708,(R (R Z5234 u26 26) u90 90),Z708,Z708⟩,⟨Z1917,Z6840,Z1917,Z1917⟩,(R Z2775 u22 22),Z3591⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3863,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1005,(R (R Z5576 u26 26) u90 90),Z1005,Z1005⟩,⟨(R Z2186 u108 108),Z7135,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u63 Z3019 63)⟩,⟨⟨(R u79 Z334 79),Z4780,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1370,Z6007,Z1370,Z1370⟩,⟨Z2397,(R Z7512 u88 88),Z2397,Z2397⟩,Z3215⟩,⟨⟨(R u79 Z550 79),(R Z5093 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6727,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2632 113),(R (R Z7760 u44 44) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3399⟩,⟨⟨(R u15 Z734 15),(R (R (R Z5421 u26 26) u90 90) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1948 u40 40),Z6878,(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u63 Z2824 63),Z3649⟩⟩,⟨⟨⟨Z159,(R (R Z3993 u26 26) u90 90),Z159,Z159⟩,⟨(R Z1075 u81 81),(R (R Z5753 u100 100) u102 102),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2303,Z7171,Z2303,Z2303⟩,Z3068⟩,⟨⟨(R Z379 u40 40),(R Z4864 u100 100),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u96 Z1427 96),Z6155,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2478 u40 40),(R Z7556 u88 88),(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u15 Z621 15),(R Z5153 u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1771,Z6771,Z1771,Z1771⟩,⟨Z2671,(R (R Z7809 u44 44) u108 108),Z2671,Z2671⟩,Z3460⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5511 u26 26) u90 90) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z2065 104),(R Z6951 u88 88),(R u104 Z2065 104),(R u104 Z2065 104)⟩,Z2872,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3767,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z940,(R (R (R (R Z5542 u26 26) u90 90) u100 100) u102 102),Z940,Z940⟩,⟨Z2115,(R (R Z7027 u44 44) u108 108),Z2115,Z2115⟩,(R u113 Z2946 113)⟩,⟨⟨(R u65 Z226 65),(R (R Z4369 u26 26) u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1168,(R Z5797 u102 102),Z1168,Z1168⟩,⟨Z2352,(R (R Z7389 u44 44) u108 108),Z2352,Z2352⟩,Z3124⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4966 u26 26) u76 76) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1510,(R (R Z6551 u44 44) u108 108),Z1510,Z1510⟩,⟨(R u113 Z2534 113),(R (R Z7655 u44 44) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨Z690,(R (R Z5208 u26 26) u90 90),Z690,Z690⟩,⟨Z1871,(R Z6804 u88 88),Z1871,Z1871⟩,(R u113 Z2731 113),Z3551⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z976,(R (R Z5559 u26 26) u90 90),Z976,Z976⟩,⟨Z2154,(R Z7091 u88 88),Z2154,Z2154⟩,Z2994⟩,⟨⟨(R u86 Z285 86),(R (R Z4556 u100 100) u102 102),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R Z1260 u26 26),Z5833,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2368,(R (R Z7480 u44 44) u108 108),Z2368,Z2368⟩,Z3177⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5019 u76 76) u100 100),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),(R (R Z6681 u44 44) u108 108),(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R Z7725 u44 44) u108 108),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3328⟩,⟨⟨Z716,(R Z5269 u100 100),Z716,Z716⟩,⟨(R Z1922 u102 102),Z6847,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R Z2779 u22 22),Z3601⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3873,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u82 Z1012 82),(R (R Z5581 u26 26) u90 90),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2203,(R (R Z7147 u44 44) u108 108),Z2203,Z2203⟩,(R u63 Z3030 63)⟩,⟨⟨(R u79 Z343 79),(R (R Z4814 u26 26) u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1388 u95 95),Z6023,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7523 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3222⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5106 u26 26) u90 90) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1725,Z6733,Z1725,Z1725⟩,⟨(R u113 Z2636 113),Z7764,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3432⟩,⟨⟨(R u15 Z741 15),(R (R Z5425 u26 26) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1990,Z6883,Z1990,Z1990⟩,(R u127 Z2840 127),Z3661⟩⟩,⟨⟨⟨Z165,(R (R (R Z4067 u26 26) u76 76) u90 90),Z165,Z165⟩,⟨(R u86 Z1110 86),(R (R Z5757 u100 100) u102 102),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2326,(R Z7308 u88 88),Z2326,Z2326⟩,(R Z3094 u44 44)⟩,⟨⟨(R u104 Z394 104),(R Z4874 u102 102),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1447,Z6311,Z1447,Z1447⟩,⟨(R Z2503 u108 108),(R Z7561 u88 88),(R Z2503 u108 108),(R Z2503 u108 108)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z645 79),(R Z5160 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1788,Z6776,Z1788,Z1788⟩,⟨Z2684,Z7815,Z2684,Z2684⟩,Z3498⟩,⟨⟨(R u15 Z767 15),(R (R Z5515 u26 26) u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),Z6965,(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,(R Z2883 u40 40),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3793,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z950,(R (R (R Z5547 u26 26) u90 90) u100 100),Z950,Z950⟩,⟨Z2131,Z7031,Z2131,Z2131⟩,(R u113 Z2955 113)⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4385 u26 26) u90 90) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5802 u102 102),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2356,Z7395,Z2356,Z2356⟩,(R u63 Z3128 63)⟩,⟨⟨Z459,(R (R (R Z4971 u26 26) u76 76) u90 90),Z459,Z459⟩,⟨(R u96 Z1530 96),(R (R Z6583 u44 44) u108 108),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u49 Z2542 49),(R (R Z7673 u44 44) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u127 Z3298 127)⟩,⟨⟨Z694,(R (R (R Z5225 u26 26) u90 90) u100 100),Z694,Z694⟩,⟨Z1892,Z6816,Z1892,Z1892⟩,(R u113 Z2739 113),Z3561⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3842,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z987,(R (R Z5565 u26 26) u90 90),Z987,Z987⟩,⟨Z2169,(R (R Z7113 u44 44) u108 108),Z2169,Z2169⟩,Z3008⟩,⟨⟨Z300,Z4751,Z300,Z300⟩,⟨(R (R Z1285 u81 81) u90 90),Z5849,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2378,(R Z7491 u88 88),Z2378,Z2378⟩,Z3199⟩,⟨⟨Z512,(R (R Z5028 u76 76) u102 102),Z512,Z512⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),Z6695,(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨Z2594,(R (R Z7736 u44 44) u108 108),Z2594,Z2594⟩,Z3359⟩,⟨⟨Z721,(R Z5281 u102 102),Z721,Z721⟩,⟨Z1931,Z6860,Z1931,Z1931⟩,Z2790,Z3633⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3877,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1038,(R (R Z5585 u26 26) u90 90),Z1038,Z1038⟩,⟨Z2229,Z7162,Z2229,Z2229⟩,(R u127 Z3049 127)⟩,⟨⟨Z353,(R (R Z4819 u26 26) u90 90),Z353,Z353⟩,⟨(R Z1393 u95 95),(R (R Z6083 u44 44) u108 108),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7528 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3229⟩,⟨⟨Z586,(R (R Z5110 u26 26) u90 90),Z586,Z586⟩,⟨Z1736,Z6739,Z1736,Z1736⟩,⟨Z2658,(R (R Z7771 u44 44) u108 108),Z2658,Z2658⟩,Z3439⟩,⟨⟨(R u79 Z746 79),(R (R Z5430 u26 26) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z2006 104),(R (R Z6896 u44 44) u108 108),(R u104 Z2006 104),(R u104 Z2006 104)⟩,(R u127 Z2849 127),Z3670⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4136 u26 26) u90 90),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R Z5771 u100 100),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2330,(R Z7319 u88 88),Z2330,Z2330⟩,Z3101⟩,⟨⟨(R u1 Z408 1),Z4890,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1470,(R (R (R Z6381 u44 44) u88 88) u108 108),Z1470,Z1470⟩,⟨(R u49 Z2515 49),(R Z7565 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z656 79),(R Z5164 u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1809,Z6783,Z1809,Z1809⟩,⟨(R Z2694 u100 100),(R (R Z7836 u44 44) u108 108),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3505⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z5519 u26 26) u90 90),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),Z6980,(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,(R u104 Z2888 104),Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3759,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5525 u26 26) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2099,Z6997,Z2099,Z2099⟩,(R Z2907 u88 88)⟩,⟨⟨Z194,Z4224,Z194,Z194⟩,⟨Z1130,(R Z5783 u100 100),Z1130,Z1130⟩,⟨Z2344,(R (R Z7348 u44 44) u108 108),Z2344,Z2344⟩,Z3115⟩,⟨⟨(R u1 Z426 1),(R Z4917 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1480,(R (R Z6473 u44 44) u108 108),Z1480,Z1480⟩,⟨(R u113 Z2525 113),Z7606,(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u63 Z3267 63)⟩,⟨⟨Z669,Z5177,Z669,Z669⟩,⟨Z1817,(R Z6794 u88 88),Z1817,Z1817⟩,⟨(R Z2699 u100 100),(R (R Z7846 u44 44) u108 108),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3813,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z964 u81 81),(R (R (R Z5552 u26 26) u90 90) u102 102),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2141,(R (R Z7063 u44 44) u108 108),Z2141,Z2141⟩,Z2966⟩,⟨⟨Z262,(R (R Z4408 u26 26) u90 90),Z262,Z262⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5813 u102 102),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2361,(R Z7408 u88 88),Z2361,Z2361⟩,(R u127 Z3154 127)⟩,⟨⟨(R Z483 u26 26),(R (R (R Z4977 u26 26) u76 76) u90 90),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u96 Z1542 96),Z6624,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u49 Z2549 49),(R (R Z7692 u44 44) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3319⟩,⟨⟨Z703,(R (R Z5231 u26 26) u90 90),Z703,Z703⟩,⟨Z1911,Z6836,Z1911,Z1911⟩,Z2753,Z3579⟩⟩,⟨⟨⟨Z88,Z3859,Z88,Z88⟩,⟨(R u82 Z999 82),(R (R Z5571 u26 26) u90 90),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R Z2183 u108 108),(R (R Z7132 u44 44) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R Z3016 u90 90)⟩,⟨⟨(R u15 Z320 15),Z4772,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1364,Z5959,Z1364,Z1364⟩,⟨Z2387,(R (R (R Z7507 u44 44) u88 88) u108 108),Z2387,Z2387⟩,Z3209⟩,⟨⟨(R u15 Z524 15),(R Z5064 u102 102),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6721,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2622 113),Z7755,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3392⟩,⟨⟨(R u15 Z730 15),Z5296,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1942,(R (R Z6875 u44 44) u108 108),Z1942,Z1942⟩,Z2806,Z3642⟩⟩,⟨⟨⟨Z146,Z3883,Z146,Z146⟩,⟨(R u86 Z1053 86),Z5632,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2240 u108 108),Z7167,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3061 127)⟩,⟨⟨(R Z376 u40 40),(R (R Z4825 u26 26) u90 90),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1414,(R Z6115 u88 88),Z1414,Z1414⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z7544 u88 88),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,(R u63 Z3239 63)⟩,⟨⟨Z618,Z5123,Z618,Z618⟩,⟨(R Z1763 u102 102),Z6767,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2666,Z7795,Z2666,Z2666⟩,Z3455⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z5474 u102 102),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z2015,(R Z6947 u88 88),Z2015,Z2015⟩,Z2860,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R Z5529 u26 26) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z2109,Z7012,Z2109,Z2109⟩,(R u49 Z2932 49)⟩,⟨⟨(R u1 Z213 1),(R (R Z4316 u26 26) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1153,(R Z5791 u102 102),Z1153,Z1153⟩,⟨Z2349,Z7359,Z2349,Z2349⟩,(R Z3121 u108 108)⟩,⟨⟨(R u65 Z441 65),(R Z4930 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1496 u95 95),Z6519,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u113 Z2530 113),Z7644,(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3291 127)⟩,⟨⟨Z682,Z5187,Z682,Z682⟩,⟨Z1834,(R (R (R Z6801 u44 44) u88 88) u108 108),Z1834,Z1834⟩,⟨(R u49 Z2713 49),Z7851,(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z969 u81 81),(R (R (R Z5556 u26 26) u90 90) u102 102),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2145,(R Z7084 u88 88),Z2145,Z2145⟩,(R Z2989 u26 26)⟩,⟨⟨(R Z273 u22 22),(R (R Z4415 u26 26) u90 90),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1235,Z5821,Z1235,Z1235⟩,⟨Z2365,(R (R Z7448 u44 44) u108 108),Z2365,Z2365⟩,(R u127 Z3165 127)⟩,⟨⟨Z503,(R (R (R Z5012 u76 76) u100 100) u102 102),Z503,Z503⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6675 u44 44) u108 108),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z7718 u44 44) u108 108),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3324⟩,⟨⟨Z710,(R Z5237 u100 100),Z710,Z710⟩,⟨(R Z1918 u102 102),(R (R Z6843 u44 44) u108 108),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R Z2776 u22 22),Z3593⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3864,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1006,(R (R Z5577 u26 26) u90 90),Z1006,Z1006⟩,⟨Z2187,Z7136,Z2187,Z2187⟩,(R u63 Z3023 63)⟩,⟨⟨(R u79 Z335 79),Z4783,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1371,(R (R Z6011 u44 44) u108 108),Z1371,Z1371⟩,⟨(R Z2398 u102 102),(R Z7514 u88 88),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3217⟩,⟨⟨(R u79 Z551 79),(R (R Z5102 u26 26) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6728,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2633 113),(R (R Z7761 u44 44) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3412⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5422 u26 26) u90 90) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1950 u40 40),Z6879,(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u63 Z2826 63),Z3651⟩⟩,⟨⟨⟨Z160,(R (R Z3995 u26 26) u90 90),Z160,Z160⟩,⟨(R u86 (R u82 Z1107 82) 86),(R (R Z5754 u100 100) u102 102),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2304,(R Z7293 u88 88),Z2304,Z2304⟩,Z3071⟩,⟨⟨(R u104 Z383 104),(R Z4870 u102 102),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1429,Z6163,Z1429,Z1429⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R (R Z7558 u44 44) u88 88) u108 108),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z622 15),(R Z5155 u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1783,Z6773,Z1783,Z1783⟩,⟨Z2678,(R (R Z7810 u44 44) u108 108),Z2678,Z2678⟩,Z3463⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5512 u26 26) u90 90) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z2066 104),(R (R (R Z6954 u44 44) u88 88) u108 108),(R u104 Z2066 104),(R u104 Z2066 104)⟩,Z2874,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3769,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z941,(R (R (R Z5543 u26 26) u90 90) u100 100),Z941,Z941⟩,⟨Z2116,(R (R Z7028 u44 44) u108 108),Z2116,Z2116⟩,(R u113 Z2947 113)⟩,⟨⟨(R u65 Z227 65),(R (R Z4372 u26 26) u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5798 u102 102),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2353,(R (R Z7390 u44 44) u108 108),Z2353,Z2353⟩,(R u63 Z3125 63)⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4967 u26 26) u76 76) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R (R Z1526 u22 22) u26 26) u32 32),Z6555,(R (R (R Z1526 u22 22) u26 26) u32 32),(R (R (R Z1526 u22 22) u26 26) u32 32)⟩,⟨(R u113 Z2537 113),Z7659,(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u127 Z3295 127)⟩,⟨⟨Z691,(R Z5212 u100 100),Z691,Z691⟩,⟨Z1873,(R Z6805 u88 88),Z1873,Z1873⟩,(R u113 Z2732 113),Z3553⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3830,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z977,(R (R Z5560 u26 26) u90 90),Z977,Z977⟩,⟨Z2155,(R Z7092 u88 88),Z2155,Z2155⟩,Z2997⟩,⟨⟨(R u86 Z287 86),(R (R (R Z4737 u26 26) u76 76) u90 90),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1277,Z5838,Z1277,Z1277⟩,⟨Z2369,(R (R Z7481 u44 44) u108 108),Z2369,Z2369⟩,Z3194⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5023 u76 76) u102 102),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),(R (R Z6683 u44 44) u108 108),(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨(R u113 Z2575 113),(R (R Z7726 u44 44) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3351⟩,⟨⟨Z717,(R Z5270 u100 100),Z717,Z717⟩,⟨Z1923,Z6848,Z1923,Z1923⟩,Z2781,Z3613⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3874,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1016,(R (R Z5582 u26 26) u90 90),Z1016,Z1016⟩,⟨Z2204,Z7150,Z2204,Z2204⟩,(R u63 Z3036 63)⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4816 u26 26) u90 90) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1389 u95 95),Z6063,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7525 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3225⟩,⟨⟨(R Z562 u76 76),(R (R Z5107 u26 26) u90 90),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1728,(R Z6734 u88 88),Z1728,Z1728⟩,⟨Z2645,Z7765,Z2645,Z2645⟩,Z3433⟩,⟨⟨(R u79 Z742 79),(R (R Z5427 u26 26) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2001 u40 40),(R Z6887 u88 88),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u127 Z2841 127),Z3663⟩⟩,⟨⟨⟨Z173,(R (R (R Z4068 u26 26) u76 76) u90 90),Z173,Z173⟩,⟨(R u86 Z1111 86),(R (R Z5758 u100 100) u102 102),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2327,(R (R (R Z7315 u44 44) u88 88) u108 108),Z2327,Z2327⟩,(R Z3096 u44 44)⟩,⟨⟨(R u104 Z397 104),Z4877,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1452,(R (R Z6331 u44 44) u108 108),Z1452,Z1452⟩,⟨(R u49 Z2510 49),(R Z7562 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z646 79),(R Z5161 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1789,Z6777,Z1789,Z1789⟩,⟨Z2686,(R (R Z7833 u44 44) u108 108),Z2686,Z2686⟩,Z3500⟩,⟨⟨(R u79 Z786 79),(R (R Z5516 u26 26) u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),Z6972,(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,(R Z2884 u40 40),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3794,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z951,(R (R (R Z5548 u26 26) u90 90) u100 100),Z951,Z951⟩,⟨Z2133,Z7032,Z2133,Z2133⟩,(R u113 Z2956 113)⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4387 u26 26) u90 90) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1188,(R Z5803 u102 102),Z1188,Z1188⟩,⟨Z2357,Z7396,Z2357,Z2357⟩,(R u63 Z3140 63)⟩,⟨⟨Z460,(R (R (R Z4972 u26 26) u76 76) u90 90),Z460,Z460⟩,⟨(R u86 Z1534 86),(R (R Z6611 u44 44) u108 108),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2543 49),(R (R Z7678 u44 44) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u127 (R u96 Z3299 96) 127)⟩,⟨⟨Z695,(R (R (R Z5226 u26 26) u90 90) u102 102),Z695,Z695⟩,⟨Z1893,(R (R Z6824 u44 44) u108 108),Z1893,Z1893⟩,(R u113 Z2743 113),Z3572⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3847,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z988,(R (R Z5566 u26 26) u90 90),Z988,Z988⟩,⟨Z2170,(R (R Z7123 u44 44) u108 108),Z2170,Z2170⟩,Z3012⟩,⟨⟨(R u15 Z302 15),(R (R Z4754 u26 26) u90 90),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5850,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2380,(R (R (R Z7496 u44 44) u88 88) u108 108),Z2380,Z2380⟩,Z3200⟩,⟨⟨(R u15 Z513 15),(R Z5032 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1659,Z6713,Z1659,Z1659⟩,⟨(R u49 Z2597 49),(R (R Z7743 u44 44) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3372⟩,⟨⟨Z722,(R Z5282 u102 102),Z722,Z722⟩,⟨Z1932,Z6861,Z1932,Z1932⟩,(R u86 Z2792 86),Z3635⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3878,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1046 u22 22),(R (R Z5586 u26 26) u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2230,(R (R Z7163 u44 44) u108 108),Z2230,Z2230⟩,(R u127 Z3050 127)⟩,⟨⟨Z356,(R (R Z4820 u26 26) u90 90),Z356,Z356⟩,⟨Z1394,(R (R Z6084 u44 44) u108 108),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7529 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3234 63)⟩,⟨⟨(R Z587 u44 44),(R (R Z5111 u26 26) u90 90),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1737,(R (R Z6743 u44 44) u108 108),Z1737,Z1737⟩,⟨Z2662,(R (R Z7782 u44 44) u108 108),Z2662,Z2662⟩,Z3449⟩,⟨⟨(R u79 Z747 79),(R (R Z5464 u100 100) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z2007 104),Z6899,(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R u127 Z2850 127),Z3672⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4197 u26 26) u90 90),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R Z5772 u100 100),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2338,Z7329,Z2338,Z2338⟩,Z3106⟩,⟨⟨(R u1 Z414 1),Z4894,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1471,(R (R (R Z6383 u44 44) u88 88) u108 108),Z1471,Z1471⟩,⟨(R u49 Z2518 49),(R (R Z7573 u44 44) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨(R u79 Z657 79),Z5166,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1812 u100 100),(R (R Z6788 u44 44) u108 108),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2695,Z7839,Z2695,Z2695⟩,Z3506⟩,⟨⟨(R u79 Z793 79),(R (R Z5520 u26 26) u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2083,Z6981,Z2083,Z2083⟩,(R u104 Z2891 104),Z3745⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23582 ok23582)
