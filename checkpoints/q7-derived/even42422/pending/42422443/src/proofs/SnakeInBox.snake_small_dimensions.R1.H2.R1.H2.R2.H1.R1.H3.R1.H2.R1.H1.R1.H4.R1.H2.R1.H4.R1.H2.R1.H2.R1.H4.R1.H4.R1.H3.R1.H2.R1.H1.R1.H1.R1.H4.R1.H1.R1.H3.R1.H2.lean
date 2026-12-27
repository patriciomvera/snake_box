import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s29430 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473789) (lf 57349) (lf 57349)) (node (lf 8707709974640019669132) (lf 954855488301465640) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 64327403610181) (lf 12819333180) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905641320661) (lf 107764085456946) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1155085) (lf 107214866432052) (lf 1155085) (lf 1155085)) (node (lf 94905178124558541550665754) (lf 8855419035764380090414) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832853149) (lf 990902975072010314) (lf 14832853149) (lf 14832853149)) (node (lf 1056879) (lf 882808886963765308) (lf 1056879) (lf 1056879))) (node (node (lf 14698111115) (lf 113262784905294) (lf 14698111115) (lf 14698111115)) (node (lf 581699) (lf 900825486912454720) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 891802890870751252) (lf 16040911047) (lf 16040911047)) (lf 3195173)) (node (node (lf 88859811120685952352403462) (lf 7084369465202851627036) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385788735498) (lf 105012756414476) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449731119) (lf 103365099356196) (lf 7449731119) (lf 7449731119)) (lf 3490127))) (node (node (node (lf 1204363) (lf 1597456) (lf 1204363) (lf 1204363)) (node (lf 32439284441139) (lf 102266124582956) (lf 32439284441139) (lf 32439284441139)) (node (lf 1761367) (lf 14764728412) (lf 1761367) (lf 1761367)) (node (lf 16712130743) (lf 129754989428796) (lf 16712130743) (lf 16712130743))) (node (node (lf 1140973579) (lf 13087244340) (lf 1140973579) (lf 1140973579)) (node (lf 9224227823600260169882) (lf 900825483422728244) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106994141370981130044981282) (lf 120952655151192) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023663) (lf 9003074060844199149628) (lf 2023663) (lf 2023663))) (node (node (lf 121508719730829) (lf 94561490010128) (lf 121508719730829) (lf 121508719730829)) (node (lf 1026937276696404162) (lf 7896134315027861192776) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 108807751488355205487820872) (lf 13556596756) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3457327)) (node (node (lf 15637749927) (lf 117658213859356) (lf 15637749927) (lf 15637749927)) (node (lf 113813078204559) (lf 107764957872148) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577312605488510992464) (lf 8560090981101837107236) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3391835))) (node (node (node (lf 11074117765) (lf 1080971123422527516) (lf 11074117765) (lf 11074117765)) (node (lf 29140480991253) (lf 116559775957036) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526426865737) (lf 1044940128856637490) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905775554793) (lf 114362765934666) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1225023081257508876) (lf 1116999922454822970) (lf 1225023081257508876) (lf 1225023081257508876)) (node (lf 68723839311901) (lf 1015860) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876069) (lf 8560027917512914272268) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 9003074072938827055186) (lf 3162371) (lf 3162371))) (node (node (lf 86441664369572614215221262) (lf 954873077803057168) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486430125394151096454) (lf 119860995244116) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150666052578913616040) (lf 882808885621522452) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3522875)) (node (node (lf 102815948431499) (lf 837761893560385576) (lf 102815948431499) (lf 102815948431499)) (node (lf 16174948559) (lf 765702102982148132) (lf 16174948559) (lf 16174948559)) (node (lf 7986913395) (lf 1098968476817227812) (lf 7986913395) (lf 7986913395)) (lf 3195245))) (node (node (node (lf 1646761) (lf 107213659013160) (lf 1646761) (lf 1646761)) (node (lf 16577388723) (lf 1080959575597154350) (lf 16577388723) (lf 16577388723)) (node (lf 138003542139035) (lf 107758515585092) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846250203) (lf 15838576728) (lf 16846250203) (lf 16846250203))) (node (node (lf 10182981059645553156100) (lf 954873085252239432) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 516151) (lf 12214829110) (lf 516151) (lf 516151)) (node (lf 15906676933) (lf 127552744914956) (lf 15906676933) (lf 15906676933)) (lf 3490065)) (node (node (lf 29140078370853) (lf 94568469331996) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912455614661) (lf 105012755857420) (lf 114912455614661) (lf 114912455614661)) (node (lf 68727060930605) (lf 127550328864788) (lf 68727060930605) (lf 68727060930605)) (lf 3211591)) (node (node (lf 59926403915789) (lf 864783495753891880) (lf 59926403915789) (lf 59926403915789)) (node (lf 8929206034056162730178) (lf 990883183862710310) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16309182643) (lf 134151559610406) (lf 16309182643) (lf 16309182643)) (lf 3277173)))) (node (node (node (node (lf 155655) (lf 3408255) (lf 155655) (lf 155655)) (node (lf 11142328850567594852366) (lf 95669054717996) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132995510293) (lf 13154115652) (lf 51132995510293) (lf 51132995510293)) (node (lf 136355885498580) (lf 11946098738) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 24740957921293) (lf 548916) (lf 24740957921293) (lf 24740957921293)) (node (lf 138001394393267) (lf 864791188308672564) (lf 138001394393267) (lf 138001394393267)) (node (lf 778331) (lf 1098989372571549770) (lf 778331) (lf 778331)) (node (lf 1007711) (lf 891816086218522684) (lf 1007711) (lf 1007711))) (node (node (lf 15944730714125) (lf 1117009268907638868) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630403) (lf 119859653066816) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 1062939679260966932) (lf 15503777959) (lf 15503777959)) (lf 3326245)) (node (node (lf 8486285992611741450374) (lf 102265050841116) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1053955576127045770) (lf 1044912086343999500) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194287) (lf 114360215797796) (lf 16175194287) (lf 16175194287)) (lf 3162451))) (node (node (node (lf 1597587) (lf 131952334995472) (lf 1597587) (lf 1597587)) (node (lf 92487031301390908245950482) (lf 105564659515436) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 65426915254343) (lf 15839256684) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577781943) (lf 115461874925636) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301985295) (lf 981884785264377910) (lf 5301985295) (lf 5301985295)) (node (lf 35738222026781) (lf 105561438289972) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876163) (lf 1044956066809110620) (lf 1876163) (lf 1876163)) (node (lf 2105473) (lf 9002956971651933814852) (lf 2105473) (lf 2105473))) (node (node (lf 990895282651873420) (lf 963864884028997648) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1026937276495052932) (lf 8855392028460266979400) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108807751488355205353373736) (lf 14764703764) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3375413)) (node (node (lf 1908905) (lf 10469998620) (lf 1908905) (lf 1908905)) (node (lf 1071971074416656526) (lf 111057050353684) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 132507192107217) (lf 8560136017098110894116) (lf 132507192107217) (lf 132507192107217)) (lf 3277149))) (node (node (node (lf 4765048839) (lf 107212853706780) (lf 4765048839) (lf 4765048839)) (node (lf 64325524299813) (lf 11543740460) (lf 64325524299813) (lf 64325524299813)) (node (lf 12691900403601495457864) (lf 882808887433527356) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 17249018101) (lf 115462680232016) (lf 17249018101) (lf 17249018101))) (node (node (lf 5570453523) (lf 900825483422752832) (lf 5570453523) (lf 5570453523)) (node (lf 68723570745373) (lf 1080977167783411764) (lf 68723570745373) (lf 68723570745373)) (node (lf 7047258149) (lf 93467883945996) (lf 7047258149) (lf 7047258149)) (lf 3293443)) (node (node (lf 2214830097) (lf 14630469648) (lf 2214830097) (lf 2214830097)) (node (lf 44535120453701) (lf 119861129461846) (lf 44535120453701) (lf 44535120453701)) (node (lf 7181262891) (lf 945863679390810132) (lf 7181262891) (lf 7181262891)) (lf 3440961)) (node (node (lf 8633859947400709554314) (lf 927833887449972776) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 50033618231379) (lf 882795693293994020) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986896979) (lf 93469628776486) (lf 7986896979) (lf 7986896979)) (lf 3285391))) (node (node (node (lf 5033271307) (lf 864785697394393132) (lf 5033271307) (lf 5033271307)) (node (lf 16711688375) (lf 7822257252446690033710) (lf 16711688375) (lf 16711688375)) (node (lf 1126020867820241050) (lf 1062957271447494724) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 68727732084845) (lf 129757942218856) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3959660571) (lf 14228676692) (lf 3959660571) (lf 3959660571)) (node (lf 1564855) (lf 8855301948771138011194) (lf 1564855) (lf 1564855)) (node (lf 15369543845) (lf 8707709956493916209164) (lf 15369543845) (lf 15369543845)) (lf 3277077)) (node (node (lf 774711505958748292) (lf 8855220867485170778140) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15638012103) (lf 860280996711710732) (lf 15638012103) (lf 15638012103)) (node (lf 132507057823917) (lf 1099005860212703252) (lf 132507057823917) (lf 132507057823917)) (lf 3342663)) (node (node (lf 130303739125925) (lf 8855337967672552390696) (lf 130303739125925) (lf 130303739125925)) (node (lf 8929206034056095482002) (lf 860285396771553322) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306159669) (lf 103365502009386) (lf 66528306159669) (lf 66528306159669)) (lf 3375481)))) (node (node (node (node (lf 1138821) (lf 92369915805712) (lf 1138821) (lf 1138821)) (node (lf 131403384971407) (lf 900814488306352172) (lf 131403384971407) (lf 131403384971407)) (node (lf 134705007206611) (lf 13556768842) (lf 134705007206611) (lf 134705007206611)) (node (lf 2023543) (lf 107764756545596) (lf 2023543) (lf 2023543))) (node (node (lf 95118293049477) (lf 113254932701236) (lf 95118293049477) (lf 95118293049477)) (node (lf 102816351084699) (lf 1080963973643681844) (lf 102816351084699) (lf 102816351084699)) (node (lf 1802448) (lf 1044949469739343952) (lf 1802448) (lf 1802448)) (node (lf 115457138689183988937637950) (lf 945859281747066940) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 51129237020685) (lf 117660831416406) (lf 51129237020685) (lf 51129237020685)) (node (lf 11953940565910847266882) (lf 954868682440998976) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 66527500755017) (lf 91265370996756) (lf 66527500755017) (lf 66527500755017)) (lf 3457321)) (node (node (lf 57727112241189) (lf 105563585773596) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535523139655) (lf 90166329114644) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911023) (lf 127554355527716) (lf 16040911023) (lf 16040911023)) (lf 3342675))) (node (node (node (lf 2483134469) (lf 878294296783290396) (lf 2483134469) (lf 2483134469)) (node (lf 837769598262853778) (lf 109962706092076) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 135254360342726) (lf 860290894866645042) (lf 135254360342726) (lf 135254360342726)) (node (lf 66528440393833) (lf 129755526299716) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13892706439) (lf 864793393975787578) (lf 13892706439) (lf 13892706439)) (node (lf 68723570860085) (lf 1080973869248479284) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892547) (lf 738667307118788620) (lf 1892547) (lf 1892547)) (node (lf 8658034801) (lf 8707908145663846449220) (lf 8658034801) (lf 8658034801))) (node (node (lf 270351) (lf 426000) (lf 270351) (lf 270351)) (node (lf 98530627489893313900199942) (lf 1117002667073142856) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789388489) (lf 846774590507466772) (lf 132506789388489) (lf 132506789388489)) (lf 3473719)) (node (node (lf 58827831877675) (lf 6862963506918730334248) (lf 58827831877675) (lf 58827831877675)) (node (lf 62127843434569) (lf 6376062996) (lf 62127843434569) (lf 62127843434569)) (node (lf 141303419314385) (lf 8560172045895129923620) (lf 141303419314385) (lf 141303419314385)) (lf 3514795))) (node (node (node (lf 1630343) (lf 11275624488) (lf 1630343) (lf 1630343)) (node (lf 11363716799950764785684) (lf 8855401020266358947884) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 51133398278219) (lf 1062952873400983612) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056315) (lf 129756331606096) (lf 2056315) (lf 2056315))) (node (node (lf 115460667555987) (lf 13087801408) (lf 115460667555987) (lf 115460667555987)) (node (lf 106115557073053) (lf 981902372551442484) (lf 106115557073053) (lf 106115557073053)) (node (lf 7852564549) (lf 97865930522636) (lf 7852564549) (lf 7852564549)) (lf 3244301)) (node (node (lf 319523) (lf 756690502795198492) (lf 319523) (lf 319523)) (node (lf 57729796874311) (lf 131956025983066) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906726059) (lf 1098986069003108372) (lf 15906726059) (lf 15906726059)) (lf 3547567)) (node (node (lf 33538124898341) (lf 7379517376979811090472) (lf 33538124898341) (lf 33538124898341)) (node (lf 102158438002440724053245970) (lf 945846088077295652) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577896691) (lf 107763280150566) (lf 16577896691) (lf 16577896691)) (lf 3457393))) (node (node (node (lf 11476770955) (lf 981879287706239020) (lf 11476770955) (lf 11476770955)) (node (lf 1581225) (lf 7600959373956556062766) (lf 1581225) (lf 1581225)) (node (lf 68725718605909) (lf 945864779774967878) (lf 68725718605909) (lf 68725718605909)) (node (lf 68726792364093) (lf 9002857882564526833714) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6107389979) (lf 16107462768) (lf 6107389979) (lf 6107389979)) (node (lf 1441222253865320508) (lf 116560715481146) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 7047274567) (lf 1044912086343942156) (lf 7047274567) (lf 7047274567)) (lf 3391773)) (node (node (lf 1026915284114751620) (lf 864776894657495068) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15638077641) (lf 860285394758287372) (lf 15638077641) (lf 15638077641)) (node (lf 131957302050988) (lf 9002758795676143108132) (lf 131957302050988) (lf 131957302050988)) (lf 3195211)) (node (node (lf 103915460010125) (lf 116559507521576) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933972369429) (lf 945860936517435434) (lf 48933972369429) (lf 48933972369429)) (node (lf 68727597867061) (lf 11409227818) (lf 68727597867061) (lf 68727597867061)) (lf 3473785)))) (node (node (node (node (lf 1138823) (lf 102265520603152) (lf 1138823) (lf 1138823)) (node (lf 1071961176664260750) (lf 94566321913900) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 120960574963908) (lf 14093639762) (lf 120960574963908) (lf 120960574963908)) (node (lf 7986667575) (lf 115461338054716) (lf 7986667575) (lf 7986667575))) (node (node (lf 94568470126730) (lf 119857706909748) (lf 94568470126730) (lf 94568470126730)) (node (lf 7010609527555859234970) (lf 12482723892) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942181) (lf 990907373118521426) (lf 942181) (lf 942181)) (node (lf 2105535) (lf 1098981670956761148) (lf 2105535) (lf 2105535))) (node (node (lf 85837127663781805736280076) (lf 85765396856848) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11953940565910645915652) (lf 119860189937736) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66528037642313) (lf 11945787412) (lf 66528037642313) (lf 66528037642313)) (lf 3244331)) (node (node (lf 11342766245) (lf 109961632350236) (lf 11342766245) (lf 11342766245)) (node (lf 114912858300559) (lf 778260) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856946281) (lf 7231925407792333471780) (lf 62129856946281) (lf 62129856946281)) (lf 3211609))) (node (node (node (lf 4630814725) (lf 819744752848519196) (lf 4630814725) (lf 4630814725)) (node (lf 8929061901273685835922) (lf 8855337969871575646252) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135254360342726) (lf 945860937054306354) (lf 135254360342726) (lf 135254360342726)) (node (lf 113643749955258445950943320) (lf 13288276038) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1224996691971784716) (lf 954870335869190202) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 35738221977629) (lf 14362001460) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925283) (lf 6272631652368769122316) (lf 1925283) (lf 1925283)) (node (lf 2105593) (lf 1044950569250914386) (lf 2105593) (lf 2105593))) (node (node (lf 778267) (lf 8321925136) (lf 778267) (lf 778267)) (node (lf 118211393167559) (lf 131955220676686) (lf 118211393167559) (lf 118211393167559)) (node (lf 9150666052579048063144) (lf 97862440861716) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3391803)) (node (node (lf 90068884532266470469812234) (lf 8855211866882985787432) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1513271052884099144) (lf 127550328922132) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 1153054011731837136) (lf 9002902910864219226148) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3178857))) (node (node (node (lf 1384583) (lf 1080956280485314600) (lf 1384583) (lf 1384583)) (node (lf 11437512784544503578662) (lf 864786790262145070) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 138003542139091) (lf 909834883244310596) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615675) (lf 129756465823826) (lf 8389615675) (lf 8389615675))) (node (node (lf 10182981046450943836164) (lf 105564056027200) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 103916332482716) (lf 864791192335286326) (lf 103916332482716) (lf 103916332482716)) (node (lf 16443580645) (lf 114358605185036) (lf 16443580645) (lf 16443580645)) (lf 3375377)) (node (node (lf 1368227) (lf 756690507627036700) (lf 1368227) (lf 1368227)) (node (lf 57730333745221) (lf 16107143280) (lf 57730333745221) (lf 57730333745221)) (node (lf 15772246187) (lf 1098992666072973332) (lf 15772246187) (lf 15772246187)) (lf 3260741)) (node (node (lf 59927477723179) (lf 7822257249148155150376) (lf 59927477723179) (lf 59927477723179)) (node (lf 118211795902611) (lf 1062939679261450276) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577880275) (lf 11140792358) (lf 16577880275) (lf 16577880275)) (lf 3391859))) (node (node (node (lf 11476885643) (lf 11677491246) (lf 11476885643) (lf 11476885643)) (node (lf 136352328237224) (lf 131953073193006) (lf 136352328237224) (lf 136352328237224)) (node (lf 1567303803656110108) (lf 1062958370959122502) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 114852675792889672121417788) (lf 1098976173398622258) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698127515) (lf 1597564) (lf 14698127515) (lf 14698127515)) (node (lf 17248559293) (lf 954865383906115642) (lf 17248559293) (lf 17248559293)) (node (lf 16040927463) (lf 11006148628) (lf 16040927463) (lf 16040927463)) (lf 3408159)) (node (node (lf 56628540153895) (lf 954848888547082268) (lf 56628540153895) (lf 56628540153895)) (node (lf 12175328519692063694914) (lf 891789698409218060) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584211047) (lf 8560054952304818077732) (lf 7584211047) (lf 7584211047)) (lf 3342667)) (node (node (lf 846771849111306380) (lf 136350717116456) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 64327135158293) (lf 1062942977796333610) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434676557187077582258228) (lf 9002812842170206535722) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (lf 3375485))))) (node (node (node (node (node (lf 90117) (lf 3539325) (lf 90117) (lf 90117)) (node (lf 1062952877763625100) (lf 1116985074887098408) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 48933972254741) (lf 12617244732) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905641205973) (lf 108863597101106) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 15944059559947) (lf 105564055535668) (lf 15944059559947) (lf 15944059559947)) (node (lf 94905178124558541550600218) (lf 9150666020136072118318) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733455517) (lf 1044946171204460618) (lf 121510733455517) (lf 121510733455517)) (node (lf 1056863) (lf 8560172059089269456956) (lf 1056863) (lf 1056863))) (node (node (lf 14698373275) (lf 963886881576763476) (lf 14698373275) (lf 14698373275)) (node (lf 614467) (lf 113262583201856) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 936838887815544852) (lf 16040911015) (lf 16040911015)) (lf 3227941)) (node (node (lf 127005875364007) (lf 100066027552796) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314800843) (lf 76972190007308) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194347) (lf 107763145932836) (lf 16175194347) (lf 16175194347)) (lf 3539279))) (node (node (node (lf 1335435) (lf 113260637044752) (lf 1335435) (lf 1335435)) (node (lf 32439150206995) (lf 7822257251347178405932) (lf 32439150206995) (lf 32439150206995)) (node (lf 48934106587207) (lf 15570108479) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880279) (lf 134153036005436) (lf 16577880279) (lf 16577880279))) (node (node (lf 1140973575) (lf 837769597188259894) (lf 1140973575) (lf 1140973575)) (node (lf 1548349) (lf 12885426228) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 127550328922200) (lf 1892581) (lf 1892581)) (node (lf 2023615) (lf 909834882774548548) (lf 2023615) (lf 2023615))) (node (node (lf 103364630364300) (lf 864785690750451728) (lf 103364630364300) (lf 103364630364300)) (node (lf 954873085387358340) (lf 9150512912042392404040) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 108807456308923179341512744) (lf 13959299092) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3522863)) (node (node (lf 1384613) (lf 119857237147676) (lf 1384613) (lf 1384613)) (node (lf 131405532684431) (lf 107758515421204) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577380161132323242064) (lf 8707664933691781955620) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3490139))) (node (node (node (lf 13221601413) (lf 1116982328255512604) (lf 13221601413) (lf 13221601413)) (node (lf 64324987412517) (lf 117659287601196) (lf 64324987412517) (lf 64324987412517)) (node (lf 12691900403601495457864) (lf 1062954527366152242) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16712130805) (lf 13556711498) (lf 16712130805) (lf 16712130805))) (node (node (lf 1204243) (lf 102265521143866) (lf 1204243) (lf 1204243)) (node (lf 33538661785629) (lf 954876376337989684) (lf 33538661785629) (lf 33538661785629)) (node (lf 7315726437) (lf 8707601870102859120652) (lf 7315726437) (lf 7315726437)) (node (lf 3187075) (lf 1099008059235991640) (lf 3187075) (lf 3187075))) (node (node (lf 1269903) (lf 109959484866576) (lf 1269903) (lf 1269903)) (node (lf 8486466154191170060422) (lf 131955623329876) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925227) (lf 103359999082516) (lf 1925227) (lf 1925227)) (lf 3350935)) (node (node (lf 129205167055019) (lf 864783491727261736) (lf 129205167055019) (lf 129205167055019)) (node (lf 16174948553) (lf 12819136548) (lf 16174948553) (lf 16174948553)) (node (lf 8255348851) (lf 8707908128071660404772) (lf 8255348851) (lf 8255348851)) (lf 3244397))) (node (node (node (lf 109962438164612) (lf 94568939159596) (lf 109962438164612) (lf 109962438164612)) (node (lf 16577388711) (lf 95665833541678) (lf 16577388711) (lf 16577388711)) (node (lf 120410684874907) (lf 990899676537126980) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846250171) (lf 16375513176) (lf 16846250171) (lf 16846250171))) (node (node (lf 5838921751) (lf 1117002671837872200) (lf 5838921751) (lf 5838921751)) (node (lf 516143) (lf 7379562422871689527354) (lf 516143) (lf 516143)) (node (lf 15906676901) (lf 129751768203276) (lf 15906676901) (lf 15906676901)) (lf 3522833)) (node (node (lf 88255274378863047984037892) (lf 774704906136551452) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490512069) (lf 76972189450252) (lf 13490512069) (lf 13490512069)) (node (lf 13429734148749317144620) (lf 129749620555796) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3227975)) (node (node (lf 59927477723149) (lf 109962437656616) (lf 59927477723149) (lf 59927477723149)) (node (lf 8043744303020015894674) (lf 1062940778773078054) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9224480056519836713138) (lf 6936777503711955402790) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3309941)))) (node (node (node (node (lf 155659) (lf 3473791) (lf 155659) (lf 155659)) (node (lf 11142328850567594819598) (lf 819749693805723692) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327672045589) (lf 13289119814) (lf 64327672045589) (lf 64327672045589)) (node (lf 1117027414004498644) (lf 127555295051826) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 9887652990688889487364) (lf 1597492) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103916399583387) (lf 12214255668) (lf 103916399583387) (lf 103916399583387)) (node (lf 778327) (lf 945870277333106768) (lf 778327) (lf 778327)) (node (lf 974959) (lf 8560181066288524214332) (lf 974959) (lf 974959))) (node (node (lf 18143888187405) (lf 116561319788628) (lf 18143888187405) (lf 18143888187405)) (node (lf 1663171) (lf 131954281152576) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 1098968476816801812) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162407)) (node (node (lf 8486322021408760414342) (lf 8855274910680699322396) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1053962173196812426) (lf 1062954524816015372) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943823) (lf 115459727441956) (lf 16040943823) (lf 16040943823)) (lf 3195219))) (node (node (node (lf 7158066364012550996100) (lf 136350381572112) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 92487031319405306755432466) (lf 7822284272944942678060) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 65426915254295) (lf 15838576735) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577650871) (lf 13154058308) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745222795) (lf 1080963977066709046) (lf 11745222795) (lf 11745222795)) (node (lf 68723839311931) (lf 13422362676) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876131) (lf 1062970465587028060) (lf 1876131) (lf 1876131)) (node (lf 8658067577) (lf 1062957271447437380) (lf 8658067577) (lf 8658067577))) (node (node (lf 120958896808076) (lf 11677319184) (lf 120958896808076) (lf 120958896808076)) (node (lf 1630279) (lf 9150539933640156676168) (lf 1630279) (lf 1630279)) (node (lf 136905372803303) (lf 15570108436) (lf 136905372803303) (lf 136905372803303)) (lf 3359031)) (node (node (lf 1400875) (lf 954848891231698972) (lf 1400875) (lf 1400875)) (node (lf 1071971074416623758) (lf 114355585286164) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 132507192074449) (lf 8707709969688055742500) (lf 132507192074449) (lf 132507192074449)) (lf 3293533))) (node (node (node (lf 9666409167489918418951) (lf 774711505823563816) (lf 9666409167489918418951) (lf 9666409167489918418951)) (node (lf 64325524299797) (lf 8855392013067104190508) (lf 64325524299797) (lf 64325524299797)) (node (lf 1549304248486510664) (lf 936852082962071612) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 16712114409) (lf 13959364688) (lf 16712114409) (lf 16712114409))) (node (node (lf 12013756563) (lf 12885426211) (lf 12013756563) (lf 12013756563)) (node (lf 106115557187757) (lf 113258019799092) (lf 106115557187757) (lf 106115557187757)) (node (lf 7852630117) (lf 6936741460621285212172) (lf 7852630117) (lf 7852630117)) (lf 3318163)) (node (node (lf 4362346525) (lf 16107044880) (lf 4362346525) (lf 4362346525)) (node (lf 48933166964805) (lf 131955757547606) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040960235) (lf 107758045659156) (lf 16040960235) (lf 16040960235)) (lf 3473729)) (node (node (lf 8633913990596238000266) (lf 954855485616848936) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 63228026216531) (lf 891802892548751396) (lf 63228026216531) (lf 63228026216531)) (node (lf 8255332403) (lf 6936741474914936373286) (lf 8255332403) (lf 8255332403)) (lf 3375473))) (node (node (node (lf 5033517067) (lf 11544059948) (lf 5033517067) (lf 5033517067)) (node (lf 1499305) (lf 105564793733166) (lf 1499305) (lf 1499305)) (node (lf 1126020867820175514) (lf 1098986074036666436) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 68727732084797) (lf 134155988795496) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 6107144219) (lf 14362894422) (lf 6107144219) (lf 6107144219)) (node (lf 1564847) (lf 864793391358541882) (lf 1564847) (lf 1564847)) (node (lf 9003074085041038983332) (lf 9002857861673805905932) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3293461)) (node (node (lf 1026915284316102818) (lf 783712105391308828) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 128107132035269) (lf 765688908842614796) (lf 128107132035269) (lf 128107132035269)) (node (lf 131957302051044) (lf 91270471270436) (lf 131957302051044) (lf 131957302051044)) (lf 3424585)) (node (node (lf 103915460059277) (lf 9150485872852442087464) (lf 103915460059277) (lf 103915460059277)) (node (lf 1744981) (lf 882810541734133802) (lf 1744981) (lf 1744981)) (node (lf 68727329415221) (lf 107763548586026) (lf 68727329415221) (lf 68727329415221)) (lf 3408249)))) (node (node (node (node (lf 1204357) (lf 94568939094032) (lf 1204357) (lf 1204357)) (node (lf 131403384938639) (lf 11543150636) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704470319301) (lf 13960208464) (lf 134704470319301) (lf 134704470319301)) (node (lf 8121147507) (lf 108864268189756) (lf 8121147507) (lf 8121147507))) (node (node (lf 774704907278172292) (lf 113262784528436) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 138001260109995) (lf 100063880069172) (lf 138001260109995) (lf 138001260109995)) (node (lf 2097372) (lf 1062963868517261392) (lf 2097372) (lf 2097372)) (node (lf 2105595) (lf 8560235109484052758588) (lf 2105595) (lf 2105595))) (node (node (lf 51131384569877) (lf 1117012567442522202) (lf 51131384569877) (lf 51131384569877)) (node (lf 11953868501719538221060) (lf 113263120072776) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 66527500754985) (lf 11408850964) (lf 66527500754985) (lf 66527500754985)) (lf 3506473)) (node (node (lf 1333122667058085924) (lf 7822284264148849655836) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 100949364644900102929465358) (lf 105014769303572) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040714415) (lf 129753378816036) (lf 16040714415) (lf 16040714415)) (lf 3359063))) (node (node (node (lf 4630618117) (lf 774708756574732316) (lf 4630618117) (lf 4630618117)) (node (lf 1089973376620322978) (lf 7600959372857044434988) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 14430126278) (lf 882810542271004722) (lf 14430126278) (lf 14430126278)) (node (lf 66528440393817) (lf 134153572876356) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 13892968591) (lf 12483584058) (lf 13892968591) (lf 13892968591)) (node (lf 68723570860077) (lf 109959484866612) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892515) (lf 9395404812) (lf 1892515) (lf 1892515)) (node (lf 8658034753) (lf 9003056050843736145988) (lf 8658034753) (lf 8658034753))) (node (node (lf 778273) (lf 113254932578320) (lf 778273) (lf 778273)) (node (lf 98531217785703672605851654) (lf 116562057658446) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803273) (lf 882803388063301652) (lf 136905372803273) (lf 136905372803273)) (lf 3506487)) (node (node (lf 32438747488267) (lf 7084324435803647606824) (lf 32438747488267) (lf 32438747488267)) (node (lf 44535523123217) (lf 120959097602068) (lf 44535523123217) (lf 44535523123217)) (node (lf 9445818464107210014928) (lf 8707745998485074772004) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3162467))) (node (node (node (lf 11208351879) (lf 13087604776) (lf 11208351879) (lf 11208351879)) (node (lf 1499191) (lf 963864886579478572) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 1098983325056270396) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615731) (lf 134154378182736) (lf 8389615731) (lf 8389615731))) (node (node (lf 29139004465171) (lf 1080969474624847936) (lf 29139004465171) (lf 29139004465171)) (node (lf 864795044787617948) (lf 131949717749812) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7852564517) (lf 103363488743436) (lf 7852564517) (lf 7852564517)) (lf 3260685)) (node (node (lf 352291) (lf 7084306414808068325404) (lf 352291) (lf 352291)) (node (lf 57730333745223) (lf 136354072559706) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040943787) (lf 108857557303316) (lf 16040943787) (lf 16040943787)) (lf 3178821)) (node (node (lf 24741897609229) (lf 100066832859176) (lf 24741897609229) (lf 24741897609229)) (node (lf 102158438020455122562727954) (lf 90166329540644) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846332147) (lf 108862791794726) (lf 16846332147) (lf 16846332147)) (lf 3482023))) (node (node (node (lf 13624254603) (lf 94568939749420) (lf 13624254603) (lf 13624254603)) (node (lf 16711688361) (lf 7822320302841473335342) (lf 16711688361) (lf 16711688361)) (node (lf 68725718605853) (lf 108858027212870) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658419804) (lf 9002893911361545863218) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10537361555) (lf 16107724912) (lf 10537361555) (lf 10537361555)) (node (lf 11806492703664705601568) (lf 119859250413626) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047274535) (lf 8707908114877520871436) (lf 7047274535) (lf 7047274535)) (lf 3490077)) (node (node (lf 1368103) (lf 900805692213329948) (lf 1368103) (lf 1368103)) (node (lf 1044949476249747652) (lf 860290892316508172) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 130307833233580) (lf 93469494558756) (lf 130307833233580) (lf 130307833233580)) (lf 3244363)) (node (node (lf 130304812884133) (lf 117659019165736) (lf 130304812884133) (lf 130304812884133)) (node (lf 51132995625029) (lf 105014769680426) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528305913909) (lf 127554758180906) (lf 66528305913909) (lf 66528305913909)) (lf 3539321)))) (node (node (node (node (lf 1204359) (lf 105564055535632) (lf 1204359) (lf 1204359)) (node (lf 1071961176664227982) (lf 7379517379178834346028) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134155184283858) (lf 1564760) (lf 134155184283858) (lf 134155184283858)) (node (lf 16712130803) (lf 12617187388) (lf 16712130803) (lf 16712130803))) (node (node (lf 774704907278172292) (lf 131952334995508) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9224227824150620029098) (lf 954865381221548084) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 876647) (lf 1044950569250971730) (lf 876647) (lf 876647)) (node (lf 2056439) (lf 8560280145480326545468) (lf 2056439) (lf 2056439))) (node (node (lf 103914386186381) (lf 10469212176) (lf 103914386186381) (lf 103914386186381)) (node (lf 125908377215173) (lf 131954818023496) (lf 125908377215173) (lf 125908377215173)) (node (lf 66528037642281) (lf 12616957972) (lf 66528037642281) (lf 66528037642281)) (lf 3309867)) (node (node (lf 11342766245) (lf 900805695703154716) (lf 11342766245) (lf 11342766245)) (node (lf 131405666967751) (lf 105015306240020) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129856946257) (lf 7305712384087305895972) (lf 62129856946257) (lf 62129856946257)) (lf 3277145))) (node (node (node (lf 1155205) (lf 864780749122306076) (lf 1155205) (lf 1155205)) (node (lf 33538661834789) (lf 9150485875051465343020) (lf 33538661834789) (lf 33538661834789)) (node (lf 48934106603593) (lf 105015306551346) (lf 48934106603593) (lf 48934106603593)) (node (lf 13872528070710259515496) (lf 127556637229126) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1225023080250851340) (lf 963877535123947578) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 68723839311925) (lf 14630469684) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990851) (lf 90169349013516) (lf 1990851) (lf 1990851)) (node (lf 2105585) (lf 1062964968028831826) (lf 2105585) (lf 2105585))) (node (node (lf 188431) (lf 12885426192) (lf 188431) (lf 188431)) (node (lf 127008023109831) (lf 136353267253326) (lf 127008023109831) (lf 127008023109831)) (node (lf 8855486620552901755048) (lf 1044932977064558612) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3440955)) (node (node (lf 102816082665643) (lf 9150359772062875484200) (lf 102816082665643) (lf 102816082665643)) (node (lf 1513254010252492816) (lf 129755190755348) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1153054011731804368) (lf 9002947946860493013028) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3211625))) (node (node (node (lf 1646727) (lf 1080971124227833896) (lf 1646727) (lf 1646727)) (node (lf 11437512784544503578646) (lf 900815587817979950) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 121510733439131) (lf 936856481008582724) (lf 121510733439131) (lf 121510733439131)) (node (lf 8255135803) (lf 134154512400466) (lf 8255135803) (lf 8255135803))) (node (node (lf 10182981059645553156114) (lf 13423108168) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 105565801250972) (lf 109963377180726) (lf 105565801250972) (lf 105565801250972)) (node (lf 15638241477) (lf 115458116829196) (lf 15638241477) (lf 15638241477)) (lf 3408145)) (node (node (lf 1400995) (lf 774704901304713244) (lf 1400995) (lf 1400995)) (node (lf 57730333810761) (lf 16644014200) (lf 57730333810761) (lf 57730333810761)) (node (lf 1941613) (lf 115454627168276) (lf 1941613) (lf 1941613)) (lf 3293509)) (node (node (lf 59926403964941) (lf 7379562412976084877352) (lf 59926403964941) (lf 59926403964941)) (node (lf 120410819158163) (lf 12819152934) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577880243) (lf 120957419880486) (lf 16577880243) (lf 16577880243)) (lf 3539315))) (node (node (node (lf 13624369291) (lf 13087653934) (lf 13624369291) (lf 13624369291)) (node (lf 1531963) (lf 136351119769646) (lf 1531963) (lf 1531963)) (node (lf 12839492372788973043740) (lf 936859779543466058) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 114852565098911132447113276) (lf 9003056040948131495986) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12550627475) (lf 954876383787122766) (lf 12550627475) (lf 12550627475)) (node (lf 140750441922748) (lf 9150566947541339553850) (lf 140750441922748) (lf 140750441922748)) (node (lf 16577798375) (lf 801730896981164052) (lf 16577798375) (lf 16577798375)) (lf 3490079)) (node (node (lf 30239724199943) (lf 963856087936040988) (lf 30239724199943) (lf 30239724199943)) (node (lf 12175256455500754599946) (lf 909804096918732812) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584211023) (lf 8707628904894762926116) (lf 7584211023) (lf 7584211023)) (lf 3359055)) (node (node (lf 1062952877763674276) (lf 11275305000) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 51133264076869) (lf 1098983323848310826) (lf 51133264076869) (lf 51133264076869)) (node (lf 112434528969722038816768052) (lf 8707709972986590625834) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3391869))))) (node (node (node (node (node (lf 155653) (lf 3359103) (lf 155653) (lf 155653)) (node (lf 1433647) (lf 783720896652492844) (lf 1433647) (lf 1433647)) (node (lf 64327403610133) (lf 13153894463) (lf 64327403610133) (lf 64327403610133)) (node (lf 1117027414004498644) (lf 114361155321906) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 24740152582155) (lf 426019) (lf 24740152582155) (lf 24740152582155)) (node (lf 103916399648939) (lf 1080959576402952238) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832803997) (lf 1062960575552520266) (lf 14832803997) (lf 14832803997)) (node (lf 1007735) (lf 9002893916859104002108) (lf 1007735) (lf 1007735))) (node (node (lf 8043618171440365453450) (lf 981901280086278228) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 680003) (lf 116561118134336) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 90165859352596) (lf 16577781959) (lf 16577781959)) (lf 3260709)) (node (node (lf 6715398561535624495238) (lf 819740902410338332) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1053962173398212802) (lf 990896930777956364) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194343) (lf 108862657576996) (lf 16175194343) (lf 16175194343)) (lf 3211601))) (node (node (node (lf 1597579) (lf 116561319460880) (lf 1597579) (lf 1597579)) (node (lf 63225878454323) (lf 837764097012875308) (lf 63225878454323) (lf 63225878454323)) (node (lf 65426915254355) (lf 15570821224) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577880247) (lf 108864805060676) (lf 16577880247) (lf 16577880247))) (node (node (lf 3154255887) (lf 864791194952532022) (lf 3154255887) (lf 3154255887)) (node (lf 35738222026805) (lf 954868679756480564) (lf 35738222026805) (lf 35738222026805)) (node (lf 1925349) (lf 129749620613208) (lf 1925349) (lf 1925349)) (node (lf 1958079) (lf 945863679793578052) (lf 1958079) (lf 1958079))) (node (node (lf 120956816408716) (lf 900814488306286608) (lf 120956816408716) (lf 120956816408716)) (node (lf 1026930679425286276) (lf 7896161336625625464904) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108807751456828358694338600) (lf 14093533204) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3162419)) (node (node (lf 15637749925) (lf 131951865233436) (lf 15637749925) (lf 15637749925)) (node (lf 1071971074416656582) (lf 108858027065364) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 13577380161132323209296) (lf 9002812838871671652388) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3178845))) (node (node (node (lf 13221798021) (lf 1116999920441557020) (lf 13221798021) (lf 13221798021)) (node (lf 64324987412501) (lf 131952938975276) (lf 64324987412501) (lf 64324987412501)) (node (lf 1549287205854937160) (lf 1062947375842844722) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 16712130793) (lf 127556905664586) (lf 16712130793) (lf 16712130793))) (node (node (lf 3422724115) (lf 107214866972730) (lf 3422724115) (lf 3422724115)) (node (lf 68723570810925) (lf 963883575726948404) (lf 68723570810925) (lf 68723570810925)) (node (lf 7852597349) (lf 9002749775282748817420) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 9003056064037875679324) (lf 3219847) (lf 3219847))) (node (node (lf 1564827) (lf 14227767312) (lf 1564827) (lf 1564827)) (node (lf 8486466157489704943750) (lf 136353669906516) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742795) (lf 1044938474622779412) (lf 7315742795) (lf 7315742795)) (lf 3375425)) (node (node (lf 6862972516324592599178) (lf 900812289283096616) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 131955422773448) (lf 11006631972) (lf 131955422773448) (lf 131955422773448)) (node (lf 7852679251) (lf 9003056033251550101540) (lf 7852679251) (lf 7852679251)) (lf 3260781))) (node (node (node (lf 1138699) (lf 819749701120606252) (lf 1138699) (lf 1138699)) (node (lf 1107989974220161190) (lf 7822239238048180518958) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1126020867820241098) (lf 1044942872669577284) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 16846119099) (lf 127558113624156) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269787) (lf 13825761358) (lf 1269787) (lf 1269787)) (node (lf 1581247) (lf 105565599039546) (lf 1581247) (lf 1581247)) (node (lf 16443547845) (lf 134149814779916) (lf 16443547845) (lf 16443547845)) (lf 3178773)) (node (node (lf 88255274414891845003001860) (lf 783712100559470620) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128107132035271) (lf 738667311078342668) (lf 128107132035271) (lf 128107132035271)) (node (lf 13429788191944845590572) (lf 134148203937812) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3260743)) (node (node (lf 103915460059301) (lf 7600959370658021179432) (lf 103915460059301) (lf 103915460059301)) (node (lf 8929188018558074372242) (lf 12819185706) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2007157) (lf 9002812839971183280166) (lf 2007157) (lf 2007157)) (lf 3342709)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506559) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96218744414351) (lf 837764092583641132) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135043605) (lf 13288333382) (lf 64327135043605) (lf 64327135043605)) (node (lf 134706416615636) (lf 129754318340146) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 9887652997285959254020) (lf 113254932578339) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 138001394393259) (lf 927841584031383604) (lf 138001394393259) (lf 138001394393259)) (node (lf 778319) (lf 114355585351760) (lf 778319) (lf 778319)) (node (lf 909407) (lf 9002920938456868274236) (lf 909407) (lf 909407))) (node (node (lf 33537319477269) (lf 981902379597906006) (lf 33537319477269) (lf 33537319477269)) (node (lf 1728707) (lf 136352327729216) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 11140382740) (lf 1908841) (lf 1908841)) (lf 3375401)) (node (node (lf 8486322024707295297670) (lf 837755300919853084) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478159274122) (lf 1062926485121916940) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943791) (lf 11006574628) (lf 16040943791) (lf 16040943791)) (lf 3277139))) (node (node (node (lf 1089541) (lf 10939760656) (lf 1089541) (lf 1089541)) (node (lf 102816619585683) (lf 7896071249239915102252) (lf 102816619585683) (lf 102816619585683)) (node (lf 103367511432038939215052822) (lf 16376127604) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9150697582724241866934) (lf 120959433146436) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13892706443) (lf 1116992774085738550) (lf 13892706443) (lf 13892706443)) (node (lf 33539064504365) (lf 927851479636181044) (lf 33539064504365) (lf 33539064504365)) (node (lf 1925351) (lf 1062977062656868447) (lf 1925351) (lf 1925351)) (node (lf 8658067569) (lf 1098986069003272260) (lf 8658067569) (lf 8658067569))) (node (node (lf 270363) (lf 1080959575597105168) (lf 270363) (lf 270363)) (node (lf 47834058006599) (lf 954873080487510088) (lf 47834058006599) (lf 47834058006599)) (node (lf 132506789404873) (lf 15838576660) (lf 132506789404873) (lf 132506789404873)) (lf 3408183)) (node (node (lf 32438747504683) (lf 774711498374479912) (lf 32438747504683) (lf 32438747504683)) (node (lf 1071970524325265550) (lf 115455096930324) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 132507057856721) (lf 9002857874867945439268) (lf 132507057856721) (lf 132507057856721)) (lf 3342685))) (node (node (node (lf 1171591) (lf 864783498371137576) (lf 1171591) (lf 1171591)) (node (lf 64324987297813) (lf 9150539918246993887276) (lf 64324987297813) (lf 64324987297813)) (node (lf 1549304248486494280) (lf 990895278490615868) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 17249018089) (lf 120960238452816) (lf 17249018089) (lf 17249018089))) (node (node (lf 14161240211) (lf 12886237248) (lf 14161240211) (lf 14161240211)) (node (lf 106115557187741) (lf 1080980466318344244) (lf 106115557187741) (lf 106115557187741)) (node (lf 7315693637) (lf 8560054939110678544396) (lf 7315693637) (lf 7315693637)) (lf 3457287)) (node (node (lf 4362346513) (lf 16643981328) (lf 4362346513) (lf 4362346513)) (node (lf 57729259987013) (lf 136353804124246) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846266603) (lf 1044942872669356052) (lf 16846266603) (lf 16846266603)) (lf 3506497)) (node (node (lf 8633913991695749628042) (lf 1080956277062271016) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438020456222141603906) (lf 909817291058266148) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7718199347) (lf 97867675353126) (lf 7718199347) (lf 7718199347)) (lf 3408241))) (node (node (node (lf 9597722763) (lf 13087637548) (lf 9597722763) (lf 9597722763)) (node (lf 16711606441) (lf 864786794288775214) (lf 16711606441) (lf 16711606441)) (node (lf 1126020317460381850) (lf 909835982755938374) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 68727329366109) (lf 134156257230956) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3959644179) (lf 14631067738) (lf 3959644179) (lf 3959644179)) (node (lf 1581121) (lf 109963645616186) (lf 1581121) (lf 1581121)) (node (lf 7449944167) (lf 882782498684698636) (lf 7449944167) (lf 7449944167)) (lf 3326229)) (node (node (lf 8412490009117514285188) (lf 819740897712701468) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14027399365) (lf 12818939916) (lf 14027399365) (lf 14027399365)) (node (lf 1080994218402152620) (lf 6567788577942053109796) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3490121)) (node (node (lf 130304812884139) (lf 900812292772921384) (lf 130304812884139) (lf 130304812884139)) (node (lf 48933972369477) (lf 882798991828877354) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727597867109) (lf 111062083518506) (lf 68727597867109) (lf 68727597867109)) (lf 3424633)))) (node (node (node (node (lf 1335429) (lf 10939170832) (lf 1335429) (lf 1335429)) (node (lf 855780147877691534) (lf 927836086473228332) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134705007206597) (lf 13959422032) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121147479) (lf 111063291478076) (lf 8121147479) (lf 8121147479))) (node (node (lf 85771370446980) (lf 116561319460916) (lf 85771370446980) (lf 85771370446980)) (node (lf 138001260109979) (lf 864793387331960884) (lf 138001260109979) (lf 138001260109979)) (node (lf 2097360) (lf 115461539430482) (lf 2097360) (lf 2097360)) (node (lf 2105591) (lf 9002956967253887303740) (lf 2105591) (lf 2105591))) (node (node (lf 51131384569869) (lf 136350381604984) (lf 51131384569869) (lf 51131384569869)) (node (lf 11953940559313576148996) (lf 116561655005256) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 57731273269289) (lf 801734195516096532) (lf 57731273269289) (lf 57731273269289)) (lf 3522857)) (node (node (lf 162734700568614) (lf 8855301932278463594524) (lf 162734700568614) (lf 162734700568614)) (node (lf 100949364644900102929432590) (lf 93464864047124) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8855513644349823500462) (lf 134151425392676) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3424599))) (node (node (node (lf 2483200005) (lf 89620667072540) (lf 2483200005) (lf 2483200005)) (node (lf 1089971177395601554) (lf 7822320301741961707564) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16510542034) (lf 909832140035276850) (lf 16510542034) (lf 16510542034)) (node (lf 66528440295513) (lf 114362497499206) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 927837190347636870) (lf 13087752250) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 68723570860061) (lf 13825065012) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990891) (lf 882782497342128140) (lf 1990891) (lf 1990891)) (node (lf 8657969217) (lf 9003074065242245660740) (lf 8657969217) (lf 8657969217))) (node (node (lf 221207) (lf 116553870114832) (lf 221207) (lf 221207)) (node (lf 98531217821732469624815622) (lf 117661569302606) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803241) (lf 891810587452260372) (lf 136905372803241) (lf 136905372803241)) (lf 3522871)) (node (node (lf 58827831894059) (lf 7379472340983537303592) (lf 58827831894059) (lf 58827831894059)) (node (lf 62127843434513) (lf 120952655151124) (lf 62127843434513) (lf 62127843434513)) (node (lf 1153054011731837160) (lf 9002893903664964468772) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3309923))) (node (node (node (lf 13355835527) (lf 954870334661230632) (lf 13355835527) (lf 13355835527)) (node (lf 65424633258023) (lf 9150666019036560490540) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357895706) (lf 891820484734795844) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615723) (lf 14093582418) (lf 8389615723) (lf 8389615723))) (node (node (lf 46732801187861) (lf 1080969471201927232) (lf 46732801187861) (lf 46732801187861)) (node (lf 105565801365676) (lf 7822257256844736544822) (lf 105565801365676) (lf 105565801365676)) (node (lf 6778560549) (lf 107761535320076) (lf 6778560549) (lf 6778560549)) (lf 3293453)) (node (node (lf 417827) (lf 7379454319987958022172) (lf 417827) (lf 417827)) (node (lf 48933703852101) (lf 14630748250) (lf 48933703852101) (lf 48933703852101)) (node (lf 16846250187) (lf 1098987168514752532) (lf 16846250187) (lf 16846250187)) (lf 3195205)) (node (node (lf 59926403964965) (lf 7379535391378320605224) (lf 59926403964965) (lf 59926403964965)) (node (lf 120410953392339) (lf 990882084351082532) (lf 120410953392339) (lf 120410953392339)) (node (lf 16443662547) (lf 114360350015526) (lf 16443662547) (lf 16443662547)) (lf 3506545))) (node (node (node (lf 11476787339) (lf 11677319203) (lf 11476787339) (lf 11476787339)) (node (lf 2040001) (lf 113261375242286) (lf 2040001) (lf 2040001)) (node (lf 68725718556701) (lf 990900776048754758) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672658419772) (lf 9002902918560800620594) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10537361547) (lf 16644595832) (lf 10537361547) (lf 10537361547)) (node (lf 11806492703664705601568) (lf 136351925076026) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7986798663) (lf 9003074034455920082956) (lf 7986798663) (lf 7986798663)) (lf 3522845)) (node (node (lf 30239724216359) (lf 10469408796) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 882810539720867852) (lf 1663051) (lf 1663051)) (node (lf 131957302001836) (lf 6567806592340562624548) (lf 131957302001836) (lf 131957302001836)) (lf 3260747)) (node (node (lf 130303739076749) (lf 119858042454056) (lf 130303739076749) (lf 130303739076749)) (node (lf 64327135158341) (lf 93464864423978) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727329169461) (lf 129753781469226) (lf 68727329169461) (lf 68727329169461)) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 109962102112272) (lf 1335431) (lf 1335431)) (node (lf 8781505959233624260750) (lf 7822239236948668891180) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134154714497220) (lf 778328) (lf 134154714497220) (lf 134154714497220)) (node (lf 16712130791) (lf 120958896275516) (lf 16712130791) (lf 16712130791))) (node (node (lf 94568470126724) (lf 131954482479156) (lf 94568470126724) (lf 94568470126724)) (node (lf 9224227824150620029082) (lf 1080966172666970164) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942183) (lf 1062964968028889170) (lf 942183) (lf 942183)) (node (lf 2056431) (lf 8707908141265799938108) (lf 2056431) (lf 2056431))) (node (node (lf 121506572230797) (lf 900812289282998288) (lf 121506572230797) (lf 121506572230797)) (node (lf 117111478853765) (lf 136352864600136) (lf 117111478853765) (lf 117111478853765)) (node (lf 62129453998121) (lf 13153894420) (lf 62129453998121) (lf 62129453998121)) (lf 3326251)) (node (node (lf 1384615) (lf 113260167282716) (lf 1384615) (lf 1384615)) (node (lf 114912858267791) (lf 97862910623764) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129722695761) (lf 7674647265562168016932) (lf 62129722695761) (lf 62129722695761)) (lf 3293529))) (node (node (node (lf 1351813) (lf 13087506460) (lf 1351813) (lf 1351813)) (node (lf 33538661834773) (lf 900814491796176940) (lf 33538661834773) (lf 33538661834773)) (node (lf 66526426882133) (lf 990896933328093234) (lf 66526426882133) (lf 66526426882133)) (node (lf 13872528070710259515480) (lf 129755660517446) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 10035389081661512728588) (lf 981891933633462330) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 35738221912093) (lf 16107044916) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990819) (lf 6567779557548658819084) (lf 1990819) (lf 1990819)) (node (lf 17248952513) (lf 1098993765584666706) (lf 17248952513) (lf 17248952513))) (node (node (lf 778263) (lf 1080969471201902608) (lf 778263) (lf 778263)) (node (lf 8486466157489772093634) (lf 13825441870) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9150634525732254580904) (lf 1062947375842476052) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3473723)) (node (node (lf 96218878664843) (lf 7379481348182792060968) (lf 96218878664843) (lf 96218878664843)) (node (lf 14027448521) (lf 129749620613140) (lf 14027448521) (lf 14027448521)) (node (lf 1153054011597586640) (lf 945846087607533604) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3260777))) (node (node (node (lf 1384581) (lf 1116985077504344104) (lf 1384581) (lf 1384581)) (node (lf 11437512784544503480342) (lf 11677368366) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 138003542139083) (lf 945863686705791044) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846315739) (lf 14764703832) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182981059645083369476) (lf 13423370312) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 532543) (lf 116560447045686) (lf 532543) (lf 532543)) (node (lf 15638241445) (lf 9395961868) (lf 15638241445) (lf 15638241445)) (lf 3440913)) (node (node (lf 1466531) (lf 7084324429206577840156) (lf 1466531) (lf 1466531)) (node (lf 12101532530700077023300) (lf 9150666041026793046100) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 68727060930667) (lf 1062964968028782612) (lf 68727060930667) (lf 68727060930667)) (lf 3342661)) (node (node (lf 33538124849165) (lf 105564391079976) (lf 33538124849165) (lf 33538124849165)) (node (lf 120410953375891) (lf 882796792805621798) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315731) (lf 127554489745446) (lf 16846315731) (lf 16846315731)) (lf 3178869))) (node (node (node (lf 13624500363) (lf 100066497314868) (lf 13624500363) (lf 13624500363)) (node (lf 33539064487979) (lf 11677958190) (lf 33539064487979) (lf 33539064487979)) (node (lf 1567320846287667228) (lf 945866978798223434) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 114852675792886373586534460) (lf 7305793462074738245692) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14698111123) (lf 963883583041880142) (lf 14698111123) (lf 14698111123)) (node (lf 1597507) (lf 109964048269376) (lf 1597507) (lf 1597507)) (node (lf 15638257863) (lf 846766893925957652) (lf 15638257863) (lf 15638257863)) (lf 3522847)) (node (node (lf 56628540203047) (lf 1080949679992504348) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175328513094792527882) (lf 936825694683004940) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584210991) (lf 9002776810074652622884) (lf 7584210991) (lf 7584210991)) (lf 3408207)) (node (node (lf 1062944631225090188) (lf 8855392010868080934952) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 64327672078421) (lf 12819251250) (lf 64327672078421) (lf 64327672078421)) (node (lf 112434676543674628493180980) (lf 8707908131370195288106) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 3416479))))) (node (node (node (node (node (lf 90119) (lf 3383707) (lf 90119) (lf 90119)) (node (lf 61026049810471) (lf 7379481350381815316524) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327672045637) (lf 13154902084) (lf 64327672045637) (lf 64327672045637)) (node (lf 136355885498596) (lf 115460666966066) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 15944059559941) (lf 1335348) (lf 15944059559941) (lf 15944059559941)) (node (lf 103916399648923) (lf 837769590141796404) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510666338460) (lf 1062960569982378058) (lf 121510666338460) (lf 121510666338460)) (node (lf 1007727) (lf 7674737350748855124028) (lf 1007727) (lf 1007727))) (node (node (lf 1286173) (lf 1080980471888609364) (lf 1286173) (lf 1286173)) (node (lf 1614019) (lf 117660629778496) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 1044925280483049492) (lf 16577781927) (lf 16577781927)) (lf 3309861)) (node (node (lf 8486322024707362447522) (lf 7084387479601361141788) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 981897982089117834) (lf 990868890211549196) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194319) (lf 111061680865316) (lf 16175194319) (lf 16175194319)) (lf 3244369))) (node (node (node (lf 1335443) (lf 119857706909712) (lf 1335443) (lf 1335443)) (node (lf 63225878470707) (lf 7379562415175108132908) (lf 63225878470707) (lf 63225878470707)) (node (lf 48934106587159) (lf 15570108511) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577781975) (lf 114362363281476) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301739535) (lf 13087719478) (lf 5301739535) (lf 5301739535)) (node (lf 35738222026797) (lf 1080969471201902644) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990885) (lf 134153237332056) (lf 1990885) (lf 1990885)) (node (lf 1153058960071049406) (lf 8707809066472044118084) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 120958896808090) (lf 11543085072) (lf 120958896808090) (lf 120958896808090)) (node (lf 8412670170696942895236) (lf 8043735289215570313288) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108807751488355205487591464) (lf 720916) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3326259)) (node (node (lf 15637749925) (lf 136349911810076) (lf 15637749925) (lf 15637749925)) (node (lf 936862535504150670) (lf 111063492804628) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 13577380161132188991568) (lf 846766895805202468) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3244381))) (node (node (node (lf 1105927) (lf 89620667662364) (lf 1105927) (lf 1105927)) (node (lf 33538661720085) (lf 136350985551916) (lf 33538661720085) (lf 33538661720085)) (node (lf 1549304248486510676) (lf 1098983324385181746) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 141303956283625) (lf 134153975529546) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5570207763) (lf 900825489529700416) (lf 5570207763) (lf 5570207763)) (node (lf 68723570810909) (lf 981897974504865844) (lf 68723570810909) (lf 68723570810909)) (node (lf 7047258181) (lf 91268860657676) (lf 7047258181) (lf 7047258181)) (node (lf 3285391) (lf 9003074085033454960744) (lf 3285391) (lf 3285391))) (node (node (lf 12751945870) (lf 14362001424) (lf 12751945870) (lf 12751945870)) (node (lf 1646665) (lf 14228095060) (lf 1646665) (lf 1646665)) (node (lf 7315742763) (lf 1098981670956531732) (lf 7315742763) (lf 7315742763)) (lf 3408193)) (node (node (lf 8633913991695816810658) (lf 11274715176) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1728595) (lf 860290893927120932) (lf 1728595) (lf 1728595)) (node (lf 7852679219) (lf 9003074047650059616292) (lf 7852679219) (lf 7852679219)) (lf 3342701))) (node (node (node (lf 2885787659) (lf 837764099630121004) (lf 2885787659) (lf 2885787659)) (node (lf 1581239) (lf 8855256906177794457646) (lf 1581239) (lf 1581239)) (node (lf 990912328639266970) (lf 1062957277017636932) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 1130536563082215610) (lf 134155183489116) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 1946378259) (lf 13826023502) (lf 1946378259) (lf 1946378259)) (node (lf 1564859) (lf 7822284280641524072506) (lf 1564859) (lf 1564859)) (node (lf 16443547813) (lf 8560136003903971360780) (lf 16443547813) (lf 16443547813)) (lf 3195157)) (node (node (lf 88255274414894044026257412) (lf 95667980976156) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14027399367) (lf 747674510333100044) (lf 14027399367) (lf 14027399367)) (node (lf 132507057873069) (lf 1044956066809085972) (lf 132507057873069) (lf 132507057873069)) (lf 3293511)) (node (node (lf 95119232770189) (lf 7822320299542938452008) (lf 95119232770189) (lf 95119232770189)) (node (lf 8929206032956583854226) (lf 11409285162) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727597867123) (lf 97867943788586) (lf 68727597867123) (lf 68727597867123)) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 3539327) (lf 1106053) (lf 1106053)) (node (lf 131403384971431) (lf 864785690750517292) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510330785989) (lf 13557555274) (lf 121510330785989) (lf 121510330785989)) (node (lf 136355885383892) (lf 134152364916786) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 95118293049483) (lf 113260637044788) (lf 95118293049483) (lf 95118293049483)) (node (lf 138001394393243) (lf 954863182198259764) (lf 138001394393243) (lf 138001394393243)) (node (lf 17248788689) (lf 990906273606893648) (lf 17248788689) (lf 17248788689)) (node (lf 909375) (lf 8560226102284798001212) (lf 909375) (lf 909375))) (node (node (lf 33537050976269) (lf 1117010368419266646) (lf 33537050976269) (lf 33537050976269)) (node (lf 1613893) (lf 12885917760) (lf 1613893) (lf 1613893)) (node (lf 66528037642343) (lf 846767993437601812) (lf 66528037642343) (lf 66528037642343)) (lf 3424553)) (node (node (lf 1384489) (lf 7379562406379015110684) (lf 1384489) (lf 1384489)) (node (lf 1695823) (lf 1098983321835044876) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 120957285662756) (lf 16040911055) (lf 16040911055)) (lf 3293523))) (node (node (node (lf 1409392645) (lf 756694358065217564) (lf 1409392645) (lf 1409392645)) (node (lf 133602945163411) (lf 864785694777147436) (lf 133602945163411) (lf 133602945163411)) (node (lf 135804116164807) (lf 16375513183) (lf 135804116164807) (lf 135804116164807)) (node (lf 2039929) (lf 127556503011396) (lf 2039929) (lf 2039929))) (node (node (lf 11745222791) (lf 100066497888310) (lf 11745222791) (lf 11745222791)) (node (lf 33539064504349) (lf 954873077803057204) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990887) (lf 1099008064269221996) (lf 1990887) (lf 1990887)) (node (lf 8658067521) (lf 8560280149878373056580) (lf 8658067521) (lf 8658067521))) (node (node (lf 270359) (lf 109955995041808) (lf 270359) (lf 270359)) (node (lf 98531217821735768226848834) (lf 9150548940839411433544) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 136905372803301) (lf 16375513108) (lf 136905372803301) (lf 136905372803301)) (lf 3424567)) (node (node (lf 32438613270539) (lf 6715389554328785485864) (lf 32438613270539) (lf 32438613270539)) (node (lf 1712209) (lf 12818513940) (lf 1712209) (lf 1712209)) (node (lf 141303419347153) (lf 882795692824231972) (lf 141303419347153) (lf 141303419347153)) (lf 3318163))) (node (node (node (lf 1368199) (lf 900812295390167080) (lf 1368199) (lf 1368199)) (node (lf 11363716799950764785700) (lf 954857687324721196) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1794139) (lf 1044940129527726140) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284712) (lf 127557308317776) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14161436819) (lf 12885450816) (lf 14161436819) (lf 14161436819)) (node (lf 103916399599773) (lf 116556554731572) (lf 103916399599773) (lf 103916399599773)) (node (lf 7315693605) (lf 8707628891700623392780) (lf 7315693605) (lf 7315693605)) (lf 3178765)) (node (node (lf 303139) (lf 1015824) (lf 303139) (lf 303139)) (node (lf 48933703852103) (lf 14362312790) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906726091) (lf 1062957271447273492) (lf 15906726091) (lf 15906726091)) (lf 3522881)) (node (node (lf 1417261) (lf 92367298658344) (lf 1417261) (lf 1417261)) (node (lf 102157552558725185994768402) (lf 936838888822538276) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 111830139851395719213236274) (lf 103365233573926) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3441009))) (node (node (node (lf 10403029131) (lf 963864889196724268) (lf 10403029131) (lf 10403029131)) (node (lf 2039991) (lf 109962840309806) (lf 2039991) (lf 2039991)) (node (lf 1810525) (lf 936857580520210502) (lf 1810525) (lf 1810525)) (node (lf 68727329366077) (lf 846774592386596914) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3959644171) (lf 14631329882) (lf 3959644171) (lf 3959644171)) (node (lf 1441187619047702560) (lf 900822188377571386) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 7986815079) (lf 891789697939456012) (lf 7986815079) (lf 7986815079)) (lf 3375389)) (node (node (lf 1026913085091496068) (lf 837755296490618908) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15638012101) (lf 9396019212) (lf 15638012101) (lf 15638012101)) (node (lf 1080994218402152620) (lf 6936723459416915230756) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3162443)) (node (node (lf 130303739125901) (lf 113260972589096) (lf 130303739125901) (lf 130303739125901)) (node (lf 64327403610195) (lf 936842187357421610) (lf 64327403610195) (lf 64327403610195)) (node (lf 68727597867093) (lf 114360618450986) (lf 68727597867093) (lf 68727597867093)) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 100066497314832) (lf 1597573) (lf 1597573)) (node (lf 1071961176664260774) (lf 954857684640104492) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1098999269653364932) (lf 14094426194) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121147447) (lf 114361826410556) (lf 8121147447) (lf 8121147447))) (node (node (lf 94567463469188) (lf 117660831105076) (lf 94567463469188) (lf 94567463469188)) (node (lf 138001260044443) (lf 900822184887795764) (lf 138001260044443) (lf 138001260044443)) (node (lf 843877) (lf 115455096979538) (lf 843877) (lf 843877)) (node (lf 2105583) (lf 1044938474623008828) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663781805736280084) (lf 136352529088632) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 97926681115941660810297348) (lf 117661166649416) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500738601) (lf 1098971775351734292) (lf 66527500738601) (lf 66527500738601)) (lf 3162411)) (node (node (lf 162734700568612) (lf 864776898684125212) (lf 162734700568612) (lf 162734700568612)) (node (lf 114912858300615) (lf 1564692) (lf 114912858300615) (lf 114912858300615)) (node (lf 1974385) (lf 6936777502612443775012) (lf 1974385) (lf 1974385)) (lf 3178841))) (node (node (node (lf 4630683653) (lf 107212853116956) (lf 4630683653) (lf 4630683653)) (node (lf 1089973376418857106) (lf 7896107278036934131756) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16510542022) (lf 936846585403932722) (lf 16510542022) (lf 16510542022)) (node (lf 66528306077785) (lf 115462009143366) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 44531361898509) (lf 927848738104918074) (lf 44531361898509) (lf 44531361898509)) (node (lf 35738221977645) (lf 14227767348) (lf 35738221977645) (lf 35738221977645)) (node (lf 1925315) (lf 1062926485121302540) (lf 1925315) (lf 1925315)) (node (lf 17249018097) (lf 945864779305205830) (lf 17249018097) (lf 17249018097))) (node (node (lf 221199) (lf 131948911951888) (lf 221199) (lf 221199)) (node (lf 98531217821735768159698950) (lf 119860592590926) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9150666052579048063176) (lf 936846584397053972) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3359035)) (node (node (lf 90068884478223274941366282) (lf 94569274638376) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62127843385361) (lf 127556167467028) (lf 62127843385361) (lf 62127843385361)) (node (lf 1085498367919587536) (lf 891802892078989348) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3342691))) (node (node (node (lf 13356032135) (lf 981877088682983464) (lf 13356032135) (lf 13356032135)) (node (lf 65424633159703) (lf 837765192095268910) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510733439179) (lf 909834889686761540) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615707) (lf 127557442535506) (lf 8389615707) (lf 8389615707))) (node (node (lf 10182836931262867980292) (lf 1116998271643877440) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105565801365660) (lf 105565330604086) (lf 105565801365660) (lf 105565801365660)) (node (lf 15906709733) (lf 108861046964236) (lf 15906709733) (lf 15906709733)) (lf 3326221)) (node (node (lf 1351843) (lf 92369446043676) (lf 1351843) (lf 1351843)) (node (lf 57729796874309) (lf 136355548954736) (lf 57729796874309) (lf 57729796874309)) (node (lf 16846250155) (lf 111056580591636) (lf 16846250155) (lf 16846250155)) (lf 3227973)) (node (node (lf 33538124898317) (lf 102265856147496) (lf 33538124898317) (lf 33538124898317)) (node (lf 133605092925651) (lf 1044925280483532836) (lf 133605092925651) (lf 133605092925651)) (node (lf 16443662515) (lf 115459861659686) (lf 16443662515) (lf 16443662515)) (lf 3539313))) (node (node (node (lf 13624270987) (lf 11678277678) (lf 13624270987) (lf 13624270987)) (node (lf 2039977) (lf 116559910174766) (lf 2039977) (lf 2039977)) (node (lf 1567320846287716436) (lf 1044943972181205062) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 114852675792889672658288700) (lf 9002947954557074407474) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550643867) (lf 1335420) (lf 12550643867) (lf 12550643867)) (node (lf 1441222253865320480) (lf 12483264570) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 6912794663) (lf 765702099425329172) (lf 6912794663) (lf 6912794663)) (lf 3359007)) (node (node (lf 30239321546759) (lf 927827290380206108) (lf 30239321546759) (lf 30239321546759)) (node (lf 58829979639883) (lf 882782499154460684) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211051) (lf 6936741473815424745508) (lf 7584211051) (lf 7584211051)) (lf 3293515)) (node (node (lf 130304812884109) (lf 131952670539816) (lf 130304812884109) (lf 130304812884109)) (node (lf 46734814781461) (lf 990885382885965866) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434676557187077582389332) (lf 134151828045866) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3219847)))) (node (node (node (node (lf 1597575) (lf 1335312) (lf 1597575) (lf 1597575)) (node (lf 1466419) (lf 7084387488397454164012) (lf 1466419) (lf 1466419)) (node (lf 134155184283844) (lf 14765514844) (lf 134155184283844) (lf 134155184283844)) (node (lf 16712130775) (lf 127555966140476) (lf 16712130775) (lf 16712130775))) (node (node (lf 1171471) (lf 10939760692) (lf 1171471) (lf 1171471)) (node (lf 9224227824150619963546) (lf 102262903357492) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942187) (lf 1098993770618060882) (lf 942187) (lf 942187)) (node (lf 2056383) (lf 9003056046445689634876) (lf 2056383) (lf 2056383))) (node (node (lf 121508719730843) (lf 11274616848) (lf 121508719730843) (lf 121508719730843)) (node (lf 125908377182341) (lf 13422788680) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500509225) (lf 13288128532) (lf 66527500509225) (lf 66527500509225)) (lf 3359023)) (node (node (lf 15637749927) (lf 116558702215196) (lf 15637749927) (lf 15637749927)) (node (lf 131405666967695) (lf 105015977410580) (lf 131405666967695) (lf 131405666967695)) (node (lf 13577380161132323242088) (lf 801730899531415588) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3359067))) (node (node (node (lf 1613957) (lf 963877533110681628) (lf 1613957) (lf 1613957)) (node (lf 64325524299827) (lf 113261241024556) (lf 64325524299827) (lf 64325524299827)) (node (lf 66526426882121) (lf 990889780932476978) (lf 66526426882121) (lf 66526426882121)) (node (lf 13872528070710259417176) (lf 134153707094086) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 1225023081257508878) (lf 1080971125435793466) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 68723839311917) (lf 16643981364) (lf 68723839311917) (lf 68723839311917)) (node (lf 8929278100447367282850) (lf 6936714439023520940044) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105537) (lf 9003002015344788996178) (lf 2105537) (lf 2105537))) (node (node (lf 778255) (lf 13422362640) (lf 778255) (lf 778255)) (node (lf 7896134315035445444742) (lf 117661971955796) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9150666052579047833768) (lf 1098976173398310932) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3506491)) (node (node (lf 129204361732267) (lf 95668786282536) (lf 129204361732267) (lf 129204361732267)) (node (lf 132505178595529) (lf 134153237331988) (lf 132505178595529) (lf 132505178595529)) (node (lf 1990771) (lf 1044925280483475492) (lf 1990771) (lf 1990771)) (lf 3178861))) (node (node (node (lf 1646725) (lf 92369916493864) (lf 1646725) (lf 1646725)) (node (lf 12282388647) (lf 954858784151732270) (lf 12282388647) (lf 12282388647)) (node (lf 121510733373595) (lf 945863680263340100) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846315707) (lf 15570108504) (lf 16846315707) (lf 16846315707))) (node (node (lf 83418980840616371454885892) (lf 954873083104755784) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 516155) (lf 117659958689846) (lf 516155) (lf 516155)) (node (lf 16443613413) (lf 120955675049996) (lf 16443613413) (lf 16443613413)) (lf 3457297)) (node (node (lf 1351717) (lf 7379472334386467536924) (lf 1351717) (lf 1351717)) (node (lf 12101532535098593321030) (lf 12818571352) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 68727060930661) (lf 1098993765584617492) (lf 68727060930661) (lf 68727060930661)) (lf 3162439)) (node (node (lf 59927477723173) (lf 7822284270745919422504) (lf 59927477723173) (lf 59927477723173)) (node (lf 133605361344659) (lf 91265841168422) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846315699) (lf 129753513033766) (lf 16846315699) (lf 16846315699)) (lf 3195253))) (node (node (node (lf 7453250302387237781643) (lf 102265520603188) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 94905178124558541550665770) (lf 8855401021365870575662) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832853205) (lf 111057050468426) (lf 14832853205) (lf 14832853205)) (node (lf 1056891) (lf 7674728343549600366652) (lf 1056891) (lf 1056891))) (node (node (lf 12550627467) (lf 1117005970372755534) (lf 12550627467) (lf 12550627467)) (node (lf 565315) (lf 7822320312737077985344) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 882795691481792532) (lf 15638257831) (lf 15638257831)) (lf 3178789)) (node (node (lf 88859811084653856798556166) (lf 85770228891676) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175328519691862294538) (lf 945860934504169484) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7449927759) (lf 97867541135396) (lf 7449927759) (lf 7449927759)) (lf 3440975)) (node (node (lf 1062952877763674252) (lf 9150539916047970631720) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 51133264076821) (lf 11946156082) (lf 51133264076821) (lf 51133264076821)) (node (lf 112434676557187076642734132) (lf 103366038880306) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 3441021))))))
set_option maxRecDepth 524288 in
private def p29430 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b361838ecc9f8b0c1c7e24f658a123d920b8c15702e13e4e0ab8f929f3f15247cf4f6386163d8a7b5c5e11ed53d4e1858f529e330bfc78c4f2f899e3cba79ac0511e6903c616f80f09e03055c7804f5d86163d727a3c3011e8d3c161838f049e070bac781421785d6085a10ec2eb043905a60ab816882d7055c0b541c582b607120e4c15b0391071e0ad81c6864f0c1c1934325860e0c92191c30706453fe6183832886430c1c190438d86160e321c3c30b070d0e16185838484cb0ba413243e1861a0f82150c2e705410a6e173829a85330b9c14c418b82b2062a0c3c159030d06360ac818c8397056c0e5423182ba08c211ac15d04690fa618683e887c70c341f1418582b206121a1c30906853b961738ee48473057411c423382ba08ca11bc15d046d07360ad81cc868b0c241a2434186120d0219ec30906790cfe184833e87130c2c1c4438b86160e2a1f3c30d07cd3b661858ed89f6f056c7db416f82ae05ba7a6c15d1e990dae021836a9fef13643034ff580a6062237cc6f902813fce01b83169fe33e3c18b46eb8f5e1bac06e4fef89b214e477fc4af0c0d1c3e3f7870e8e5f1fbc39742299dfe08a27f6c5890b693fae0dd82989fd303dc0914fe78bf63f9618b875b0fc53f8e0628fd29fc33d843864fdf9f2a1f8a7eec0531c3a06227edc4e10651084e3538213028d387605780ab00550c5e17f8316813b005c254809c99bf34a470e810f19bd35267ed83ef080a10046a44fdb9fb60fe41fa8d4a9fb7356c2068ea487cb0c341f24fd982ae00f47e184a301391bd63a886f49faf13fc29e4fd58b0a160c25f47ed8fde1fb2754cd511d5a0fc47544fd385fe00dc06e8f8f062d0f962f083e49fa30c34183841c9f9f03d404781229f9b3b9c7e18fcb8c4e10da7e4ce331a5e0fdc72d43e5819e0f9214ec2e705393f1e2a38067094206dc3db871d8e861c727e2c04506513f0e027818a9f83141c28186a69f7f06ec14d422982aa08a27dec1e319753eee18683e49df3056427f81868e3f3be438f4fb9814a082a14fc2e7053d3ede2ac807d03953ed635585f10ced086e175821a9f67131c2924fb1842e3ebe2c8858d097d3eb6211844886270bfc1894fab82a6019c0dc4fa987863e9e35d84949f4b24fc4cc808914613e660ed8f989f471ab433b4fa180663e6a7cfc15300d606e27cec15703e205c27cdc4cd06313e66266854705fe054c033803303721c5c18c475b8f5e1d6a0b7c4e9008a05ba7cbc0c7006a09341fc8f091e293e563d786ea9f2701040b44171808205c27c8c4df0c0d3e3e3ae86ed8e861bb27c6c4ad095e199a7c5c4a5094e199a773c5091dcd3e2606a81169f0f1afc17d4f858afa0b8c05282089f071fec3fe87cc9f0315f42b085a285e71abc1794f7f85fe133418a4f7d99aa07c47084f7b899619bc2b24f799dea1bfa7bbc5c7080a031406e82291eeb1c943724f738d7e12527b8c6450c9a1a9a7b7c06b036d1c963fa87249edb3db426984cf1d693db66d984cb1b693dae06783e884b70b8412d4f6989ba02727b3c30900aa02cc1a24f6584be3b9a7b1c073070d3d86403871e8de31ff43784f5f8b4a05b677c877a813b055c0b640998132004404e418982b206227aec07307113b9e0ac8ee69eb704dc05e4f5981d611527abc57d0b493d562be817504150ea605983a89ea701cc1c540f18cb603c41404f5185ce198c2c186a69e9f12142494f4d8bc2033c11a4f3389423ccc2b24f4b848a103406280de9e9313240b24f4789ee012419a4f4586e2018a7a1c5890b713d0612481df02cd3cfe01d80949e7b031c12680dc9e771f0c3814f398cda159279bc6c30ea53cd625484a306ce0d02799c7bf0fea1eca798c66d081617f2797c14f006207840b346e9829e09240e881668d8f1d6436386e901b13cb614581469e570c542b28f298eae1f0e3f387c29e4f046c0494f258cde17f238bcf250e2d1dbe3b78f258fea1d4a791cf1f02c53c862cb83c49e3f063c0314f1d818e037278dc76f0fea1bfa78cc4d1006e103418c4f1787f2031c06f4f1589a609340b34f138c5610d2788c0bf0ff61ff436d4f0f81be3c363828f0b8f921ba2784c7050d8e1ba406e4f0782821e843fe86f88c8f1dbc3fa86ce8c83190432386a69e0b010c1924f038b12086a780c4dd02d516f61858f008b6f16dc34b85bc9e03156403e83888937126c2914eff8e4a1fd43ee43a98b260ea210cc2eb04313bf62c983ac8ecf1ebc3b34efb8d2216944028ef9900e1f2a3afc7f50edd1b0e361875e9def055c0b74ef58fea1c5a779c7610ee11e36363878c8f7713c419946c58d8a1eea778c525093a17da1b5c4db06d51d8636287609ddf18dc6724eed89d23baa3bbc5650ede1fd43df436b860e0dac192421585d60852365c6cb0eed1c2e3fa870a8e331f9c38c4eeb82ae05c236fc4f30a4915d63e986de8ae315d4252857085f70b9417d4ee9814a02fa773c05703153b9616682fa9dc71cdc40387f885eb0b7417a460f811202e2304c60f094e1822770ccc903c237d276fccbb1b26076c6b94edd83c2339276dc2ad15cd3b6607a80f90715058e0a781629d2b0c3474a88e911de0f244754ed78d321a4c07b829c9dab36041218dfe9da738842ce8e1e9da3014c0a34ecf8332080a766c04306513b2e17f840306253b260ec81df1ae5) (ReplayFast.packedGroup 6 0x3372873c5610cf9439630a863ca1c703cc09150e1819a051a86fc3d5086143761b69096a1b70dc429f50d98cae11c47d150d7890a124286ac2e701ee051a869c0f7053d43462c980b30755433e0e98bc2a19b360466981d31bd142ae07190aaa1970a0c864c7390e8d431e03890c58aa207227c2c14d1f0a1ad47b0874505ed15060448cba8a7f14fc25185409eb7052437086f31eb5430e071861902821ccc12d50c18076024a85fc3d5086942ce85980fd046142f60399086a17707b42b850ad8b2642b2859cf4d216608ca85cc6bf092542de2ab81caa16b195c33c50a1a142045a859c5df08d103c611080f0a163387410d4467861a0c2c23350af844237fa856c0b3043542ae30c825aa0b70ea47db900c9f731ab40a4856101123ee23bfd05b0efd42a607186191f79429e07e8146a14b196432b8afaa1471bd408c50a18de61cfa838c1bd04310e4e1ca839309e241c41bf509f87aa3c4a833c2cb20cd42760dd900d81664032073c6d70eb9034e06980e6a1371b143aa50999d32350c2068e80a12f00fc1915095878e1072849c76d01d6195c0a0842708a5424625284b50c15423e273816aa1070704841508d807a138c775508b85ea0464379874ca11301c4843c03b012d42168298316a0cf419c17d503f8d3a40fa841c22d005542060d5906581d2419207ac0f301ea00aa832c2b520c91df63d0877ca0ff14747ff507d81e6049a83dc32b072941e636b87c6a0ef188c35345db8bb61a9a104c581041141d629290738d8a1c02838c6cb0ded41be019808ca0db155c0e6506b85820bca834c6bd05f502f605280bca0cf06ec3498697053e050c81f50658cb20a0a831c551038d4186357905f85ea19e482ec7db0e8d416e3ca842ca0b30484249505780860c8a2c6c215043616340e5505582ca414e384875ca0a302940d680bd1f0a413e7b086d8a09b02a41ca504b8dc602f2824c66508d9039e0738116a08f15a425f5045865a410e30c80e30859407e2bd901ea0830bd481180bca07f06ec10c46f58dea200a81ec1cd03f940ee0d581fca073013c0c44f5b9eb6046281bc4ff031140d62708320a067138c0b5446b81f211aa818c57b072540be284834288ab03ac239865708a940b679d8564a02f1964406857d035a1f2c7b08737202e0822815c1030cca11aa2d3c6a1086d16862d386810b4140a60a590278d6a0bd2812c0bf20471b843a65021822234aa80fc0a7072540763e885a4813701cc04d501b865a0e523ebc74f0fad406601e8fc686bf0cb41af5017826e0a0a80ac03b20273efc03150118af61692807c589043140362c98218a0170d1c1ac83531b063614804c03f200f01440314fc99a923f22802c7150fad400e0f88f92a003136c1904fff817e1b8c2d24ffd8f1a1d627fdc65708a53fae7c186789fbb1f6c3db4fcd8eb61bda38ec71d0df53f1e26e8ef69f7f01340a3400d801a1bda7dec1410f693ee605e85a30dc71b8c3eb4fb189a23f9a2d9c5870b653e6e19c84369f2f029c05f4f81807a05a27bbcd8309a236527b7c589042d3d660d582829e97033c2f082369e9300f477b4f398cee132c33c421385d6084a798c1531f8d3cae17f8f2a9de313147784f1585d63ec2774c1551eed3b2e0ac8fdc9d5305647e6480f9a923aa2406c6ad1f01202e2658f309013132c79c460f8292183a403c2e71fd50ca61858328900b077c7de47fd85c63ee23fdc2eb1f7d0bce16e82f28fef053c7cb47f585fe3e6a3f7c5491edd1f9e2448f588f770c043dd47e1806a3c52374c4d30dd11f4e0a78f488f6300dc7a547af80763d1217bc2dd05ed082617182088373054c0dc41b782a606da1c0c30307011e8e0a68ee8865f0c04197433586020cd212ec2e104b905fe0a8817e830305440c0420b85c6082a1bec30306f90966170825884ff0b7c13f4165829e05920b3c14f02cd08ae0aa822a85e30b7417842ef85ba0bba18ac2ff06291d4601b8eca86230bfc188431985fe0c621e8c30507a10cc6180833086670c04199433786020cda1e6c30507990f3e18283ce88ab122422a4393891a0e4a366c7510d991d3e3a8874e8e831d443a047358ea21cd2391c7510e451c563a887148dc71d4437141418f620502379c7b10de51e063d887808edb1ec43d146e18f621b823a1c7b10ed91c263a187088daf1d0c36b47278e861c9a006c7af00191eae3d787aa8f3b1ebc3ce46d58f5e1b523c7c7af0f1d012e3e9804a8fa31f4c3e847218fa61c82388c7d30e211e563f787948ed71fbc3b546fd8ffa1bf23edc7fd0ff51e863fe87a08e731ff439c47b3900e1eca364c8070d911e7e403879e8f27201c3c9477b900e1dea39bc8070e6d1cae403872a8f931f243f047a98f921ea23cdc7c90f351e9e3f387a68f0f1f9c3c347738fce1dca368c7e70da11e663fb87988f0b1fdc3c244a18fea1282360c7f50d811e263fa87888d23202c34847d9901e1a423dbc8090d211ed640686908f67201434845cf8fb6173a37ec7d90b9d12863d984a08df71edc25046f78f6a12820a0c6fb02811b3637e81408d931bdc0a0404b8d9a012a006c6c900191b06360800c9e83053c2658f4085030b7c140428385be0a0a229c48908a510b6245842c872b12341ca437b86060dea1bfc30306fd0de6181837887a70c141e94fdb860e3f6a7e1c1591f85)) (q (ReplayFast.packedGroup 6 0xc643ae870902ce09048d841b5994e135401c82ff186a2e9c12091b7190a07540da51b785ce0b9462b4ca7a36e329c61451bb89aa00e417f81cf0369329e0fb8ca6a36f135401c81d5236e2edc8dcc7070eb60c625dbc4d500722f6c17482e502c6063c0c882790c962eda8dbc1d509aa00e417f91b1048206d60b381b50dfd46c626a803917b60ba417283190eba1c240b1818f032209e43258c4096eb0b9c172812105ad04360868c00941b137c30641b597b6054417382e905d62a3c54d8a5f044e06d2086cbc3174205140868b7516e22d84091803909aa08ec5c581670dfe1c245064a6d84fa2da406282ff05d20bac17282b505522b64536822702fb2f6c0a882e705d605f2506c0c505fe32bc50691b1236e09f437d8b68a36f0bfc5ed815105ce0bac52b817b0d8201948d046fb97b6054417382eb05ca089c1548a5902fb05f40bd86fb0d82150c03281cca36325e45c0c4031701283617382e5141a283c154895a9717073c0e881df16d2418c5c5410d97862e840868c06a287002c1154ca789be2fae2a7857284ab059c0e781d1227e2f92086c2e7021a2fac5cd823b153609f412a4beb89aa00e417382e5048e2a6c55282a70552059c3838f9501c104360868b9b080630ea086c23b021a0954206840317d52fce26f914297d72fcc5f584a5096a1834653425589aa00e45c9913f23622fac0e78bbb0a86129425a81670e061f0c7bd860d177d043611d84d5007207440b387071f2a2e5c13e82e705d22a1c5ed8255018a100c20682e705d22a1c5ed82eb14ae05d44e082e5152a09dc06b8abf021a1acc31e82f7236b1d3c3f9472784561c9c37d51b38d660bda8a7c55b03f544be37680dc995f0b9c17482e5150e2a24154896c98af07dc16a4ba19742315c5e14c5d83f6025a62bc1a3225d30ce0f3913e9743087c5d084d509a630ca5d0cc0717422db45cb8c25195e18bc62b9157049a103401c8bdb02a2453c0e78c5d0fc1453e04c8c17020e17148a78f16a337151c2b1518d8032025a792c3191e52158a657c2e905ca06a413c4c9f89ae466a64ac0210461315e17382e918ad317660b83f9018e3c225f8c3f90b8a3c920dac17d036a12825f5c2e705d646325d0cb97174200e45ed819122ae31743e987071f2a1d6c5f5840d062e0d6478e8c9497d70b9c1748beb229a2e3a5f5c03917b606443e987071f2a2fac5f882e705d20bac03881cd191312d41194bf1a2ae0b9c1748bf117f6031c1fb85d701be08e40838c678026008404a4beb80722f6c0c887d322ae0b9c1748beb229a327a5f5cbdb09e60b9c17480c707ee08cc2df85d717d5317617382e9049a315e11985d718592fae17f8bdb02a21bfc3c484a107a6151c2a4844f195e45bc6444ba1843e2fac619824d17412fae8ab8c5d060a2dd45ed84f30322087c0a882e705d20bac11882331866030c0108ba10b7e12d401a83f9039a1f4c5f586ff0f1212841e985470a92113c633916f18ad46c617382eb0aa246328d7c1e102c546b62a38808a35711441bf4f3b9e76158a8d4c1d517c9469e27885229de73bcc1be51a58e361b548a451a38baa3eea8d0c2e705d646728cfc4b50399467610181f90aa207328cdc5ad0a6d1d9e3b386f68e3b152438e8f9ea3331c5c18a5187895a15ca5edd18717b5465e256856a9ebb153c7ae51958eb2171c3e485fa9fc710347f151938ad6464625a8606a31f048404a4c6ba10a0592619c2e705d231ac8a68c32a31b01c40e6518b824207ea8c4c0670115461e0ce9120a30b156403e81cca30718dc58e51818a920df28bfc061064945f636086ff02c945ee2568388a2f30b9c174914ca2e313141229170a2ef1e343b25175899241d43e95173891a02a40a0513d818a090489e4f21871e3c828b8c5c722bd1e3e3c78706831b142402b818ca2df153c7a9516d86c60c828b5c019012945a603487070daa02328b3c4f1065d459622b8f52a2c701441a1516180d202328afc637080a17ea8acc4e522b145762ea8604a2b70dbc8005159882a3b328abc2e705d2033c2f08238a2ab153c2b55153807e0c9281dc08120751c8e39187d8a27f0b9c175913ea0c70b9c1759062a2a303748a7cfdf0bf545362eb8232a2970aa454f514980ce02328a3c073012944ce8998164a28b136430551438baa1832894c4e1225125be4b8896f055625fa8a0c637157d44fe03881c4a27b037478687d2a27713941905137806a44da89cc5cd01920f4289bcf0902c944d60b391338bf61f243825131820e0b5a897c2e705d208cc11884a700263bda351c6a304f144b601f836f064944ae2729129807e3fe2893c5c70bf51a8e34c86a30c9d449601e912389ce3bda890c2e905d6447e0278184a23b15f42d1511b87823e9a88cc2bb05e52b8e16f86590f652a5e5718aa105562a5a571c2b105762b8a820c6b5029a410288bd05302c544560ad8159042d176e2ef85da8cf3196433c507180563874838511389ca3c12888c493221f1a5421b510d8c2a10fc31c510b8afa0edc2d251098dca0372883c6950d4216d2882c1030cca11a2881c48522031ae424950ffa0460bda87ec0e90cb20a0287dc62904c943e635c90f7878a125287ac2d105f543ce30c80e304b943c6397873aa1df135418b50eda1c200aa875cce103c23642808c51b202143a66c68e6103c2) (ReplayFast.packedGroup 6 0xc6256ac4c315a945ce17191729eab0b8c7aa520589aa48128ffc1db23fd2fce2088bf297e313945f850fd856a43f2903c14b20d53e8617f8fa08fdf054c3f747e1829e1f82787c03d1e1d431e0f790c6a40b00e418a520382ba056c900c2d505b603dc15051ff80ce151c0db51fd88ae0e2a8fdc58d038947e63158436a3ef13e427d86a6a25b136c8964f698c2e096a787c1a71ed139ee2a584d7097d39de28083409ceb01540a34d679ace34e411d8d049acf091c11e8d9e9ab3101c2068d669aab03147874d379a6e09041268e769a6f35641218d369a6b34d412182411aa934d669a824d1ce934ee8fb8e7b049a34ea8fbc243048235a280cc1a7203147d67e08ed1031547ce0a291f18bb608da128c22104a147be05390248b17162c25f51ed8ac21ab42d151eb814e0ed42bd8394a3d301ec22f838a94d300e453451e780e2072a8f2c19918a5478e1a68ff2a3c307bc04b51df884644e28eec0c504823f4a8edc5d507d147662eb86069e1f00d478781649777066c0314bb388a22ecc5dd513380020c5a114c0c50b8e08a48b8505589ca3b327f3c035048e059a28ac51f0bf5144e0cd91248a23125c24e85111fce0c5c28990548a23125c24e85110a2a44ca8ebc03501b931ae01c835918d547560ce8fc2a3a712d42538572a3a300e463551cf84be08ca8e6c4e11e09472e11a82a0a393157429051c78cda17da8e2c27b1f313f162748fc4a3870e448d451c1a1360c5a073c31901ce02328dbd1b70ea92cbe2118b2ea37f1d7c1be51bd8aa2072a8ddc359062946e60738314a36f1b1429051b184fa3e7a8d6c1a31e9106d626a81b4a357452407387f4a353012427b8332a30f128c8c3517d89c2457e1b69152a27f076c8d6512fa25e1d72845c2250941417e2eb8236a05f00bc063830507ee1b1c7d0501d8fb619d20b8c4e702e13eae01c911706313dd606e8f6b9fbe17f2104c0a904113c962228f218f321d5278ec4e122a53c5e35a857b029a0ed4784cca705ed32be35a82f0994f40743a54c9fa0ba19da642c30d1ed5315e2718f4898a707cc8194c47849a0592621c051067d31063328103053d30f624b8316987707dc04c4c398d5e195c82f4c358a8a30c62668f248b97172c32c822a97f7015c8174bf188260c825f4c0c50b8e091406e8f7504552efe262915e82ff01240bf4bbb80d246aa5dbc1e10fc11ce639c82809767127c1e94ba78b5a15ac256854d0a963dc464f4ba189fa0d025cfc2851f6d2e6e12481dd02cd2e4e14281ca971f18dc2214b8b8aa207b42b94b858aa215ba5c0c4af03152dfe2a7838896eb0724256818896e715641c54b71a0e6058a5b4c54506fa3c842b14b61871e0df2045c06901152b562a2859d0ac50df6034854506f92a3e1258bf1021e1f8c7ca8f16950f151c0ed8faa94db097c0c54a5f84be08d252bd12f0f2127067848f2e8eef18ac21c46fb894a128c1cb834100320e2212ac051068906d601c8166836701a42a2877706f905ee064823b045605ec0b341b18e0e1d6c0d7c03909aa0c62086cbc3174204341f58c07007213540d781b103662dc45b08b731716090406281670dfe1c1c38487251f2a037c0898a6d170a08ac20885cd16fd06ce0d981b5047609045cf41b5980206cc26a803907d609543838f95172e031406e41b389aa00e45cd8c31048e09543838f9507d606cc0898c3d08223c7461c41b189aa00e41f582e705d20b9452f8a8f036a30c40d8825518821c1c7ca86fb150e2a241558a928df71bec61882e513820ad41548aa8938306cc5cd46fb97b60b9c1758a5702ea06a44e041b589aa00e417f83eb05ce0b940da8bbf18a6031412a86ff0e0e1c247ca80df0df62a541608a9e8df7041c657827d0df62fea0dacb97180203142e384d5007206d412a4a8f94be135401c8b7116c22dcc5c58b8f018a059c2e381b58dfe1c1c38287251f2a1f2411587b1056a17f20d9c3eb01c106be5b68bc3180e04345d091b7036a135401c83eb035e297c0d98b9317760754534d1b902cd06ce0d78a5f036a0fac5348c29036a135401c81b32352059a534c4d500720fac5ed815117d2310c62381d523721f8252fcad51736093462341af836a0fac0d78a5f177609046214a5f89aa00e418c875d0e12297c5c981d5176d297e1208a5f17d106be26a803907d646e40d74a5f83aa46c20d7c2e705ca2e9c0b3410d821a301a0bec021012d05ee39286fe821b04345e18ba1035e2d845c08ba116e205ec5b480c50482135401c82ff17b60b9c17482eb151e2a6c52f822702ea059437f870902f905ee062824117022f6c17382e905d62a3c54d817b14bd06be0d78b75081229a25bac1af16ea2ebe2018c1a96eb2dd45d94a6987f62eba532c14b211506be0d78be5036b07ac89f41af835e2ff20d8cb9b188e093426a803917b606440b287070eb60c5c1ac8c3a835f06d45cb8ad5035e06d461641af818a135401c82ff17b6054417382eb0b8e06cc3f08165039e29940bb817902ea29a40d781b1001906ce0628f0882f706cc0bd4ad5848609045df41b589aa00e417382e5036a2b5418c875d0e122edc5d3c1cf05a92b560358bdb05d62e9c61a8241018a46ec5328a5f02f7135401c82ff02a205d40bd917c94cb0b9c17482eb15aa29940d68a1c986b0b9c1728c5718852e9e26a803903aa))) (q (q (ReplayFast.packedGroup 6 0x18dc7f2480f901e352420183ed1abd4bf66c68e5f0322376297dc4d70add4be61a483571d154bde02792dca5eb11dc3d3c7a70ead3f962688037081a3f942ff52f399c2064466352f18a06387a977d2ef1a5e101c68e52ef8816102471952ed9b12393c0c88dd48a0736040c88dce830f140c0c345a38b464afa975cedf03aa3b826bbc1db03c635da4e0c0c513814ba64ed89b5057a2552813c5a3204d2d7628f851d16b9168e3eb85a2a30301ac8c052e787e20ffc75f5085836a135401c90849b8b13446e252e5818e0fdc7e95053836a414c90252e389a639b2970c4cd098e370a96fc4c9099e135475852dd8a06062296dc4f325b306448ba4f779eee134c26a8e32a5af171c2fe52d59cc6103469352d39c6638ac2028d1ca5a339440ea8deea59f135c29d52cd9be6387c0e88d909d87147c28e8b569bfb074c6fe4ec19d823aac75a83ef1d4d3b0676183ed08023b02761cec307ea3aea7d8c037081a3ec2816c1e120594a8e2f092a2a59713347b652c99b12078466c52c7a58e4b2471d834b1c5d4b261a983591c494b1e71c8e2b069a397a6fdcdf51bf54b166c88df303aa39a295ecdeb03aa360a764cec9257a38bc1a48e3a9d93389c71a834d1c9d37d67648df503a2364a6fdcde91c4207546c04ca78d6a329c8144dab99d237ec0e98daaa5871a9487083e2a58314642d2433d8d4210d419e52bf8d6a0bda85ac4d52169096630b82588b471ad42d152bd86a20d5c71252bb8fa2167a95cc7d7204d4ade067841ca56b195c075847308a54a7634b86a125394ace26f91d88e5b1cb47b44d098d4a154c0e68d0900ea051a3a0c2df0c2e08843ec87350e824ac67b492af826a0a02956c48109254aae1588ae4a55346d491a473982b6055c0fc472d8e721cb2157c2af0562265a235c48108d54a9e3908730a5074a0c58750e5a36a4392952c54b0ad54a8e06783e6a5431ecc3348638a4b7012492d529f877a125294ec4370736125294dc015004602528b5c00f22d54a661a68d009b47137c2b5407f838201fa6ced05f1b39342603c929895d314646834aa79a1209146d149958bae08d24c5c98b154e2ba415789949a7b090c69e52998aa6073294bc021046d0cf6280833c95f7128c57d498d854a0ae415d898ca4eb175c93a529582b6055c0fe4afb894a1652531c0eb01d22bea4b2c9650582298a4c5c98b12fa0aa454e498b85720a944c5496b85720aec4b5529385420b5a036c06f00da051a2c6c6a5041e08442c652858d4a4a149338f2c850f032c1438230a4c701541a0442d8c2a0cb4931842ca52301e40a3528f8d4210dc946c50124294a2e11b8264a513106420f85d50c0d49d693a841ca4870c3492152878fb61be2942c553038d4a0e2398b08a5031584560425584aa0dca93fc17521e549ce7d485850b0e49ca93ec14b05820bcc8da863ca4f70f0c2db5279895e12d42ca46f588ea1bd2850cae30cb20ad43fc86769abb43f415a80e92141163e2a5856e8b17163c2c5463d8d5617bc31e4d4f9aba0fb46a7495d858e257293bc30d061210c293ac15d061a178425f52738d4249a26cfc2451b3d26e628c851f137149c61b3843687af0f5c21a526f8bde19da936c0b5028d49ae2f985f1140149a690a8436a4cf01d40e44b2d96622cb42f98ab2a4cb2d6c2f98ac08eff02a4071877ea4b3195c07586f58cee1bd408b50f78bea2afa6ddc5f10bde272a3bfc32d0c321dfa6d0c5f1138936767a5841c9a771a5c35092589a6f008400d80b49a0f34ec6838da11b89340e69b8dbb1a0609146ce4da1848a09346d04d358d2e43da3bfc77f07291fae3ed87ea9a0f34ec6834d019a6a3402931c13b072916362c68146a4c31a9435082650522051a92fc0cb028d497633487b2a4b713dc19b4ac99dea47fa0b2c03902c924de49b83b3159142d601c90b482ff13dc0bf5239819648e292cc6030c9d495e3d08746a4ab43841f350b5a22e4812851c0eb214642d2929c26703153c6e1e48ebc86ff3c6c1bf5251806a058a927c24d081a29a284dc341015e08527d9cfb321360c42926c001062936e609082da9b37091467b4d019b7234041228d9aa49711fc85c52499e960992923cb430ac22d1a922c561161d490e1ec802aa483158458f523f80ae062291ec56113f548ee8da863e8b1b050c2c68214a4730a1c11b523787aa105a6b4c2211ed135366a68d591ad148d635585f10c7948ce14291e69adb09146b652318c1213aa917c5eb1f9948b613882750a7d48ae2c983c49e4f01bc79352298d860cd22c6c28b00f21632913c28b03951c5e8ff87171f414896196842ca447068c7c052218242026290fd0e107d1487634b86a10c9d486e1b48051174128963f687ce943f287c15d82a51449287e50f82b1145d48665248a21055628a290bc071012d3f8e1228fe2a42b01441a0422b8e4a08aa909c0df2423002c046520f8fd218f2906c0f301a147be1db91ee82f717340bd49c18062270238ec3030e3941c688a9070a187122c8614f3183b63cc2795c4cd1e55144601c8510a38f132c8e34c6b898e31aa8ddc03323752a3e2658a8ea27b00d489e520ba1d639a2873c6ad21cd405e15990169dd309147744e7b899a0c4227cc4f91cf547ce06591f294d3135453451af806246ba8f1c4c723c508a61228228976f053c5db52098066) (ReplayFast.packedGroup 6 0xb9425684a50aae3dc4138853c95eb0b942c48f87037a084c57a8217051a3dc45238a130be2292257acf8705ca2bd4145820d028d2bd627f819f0b12400410c4a6394c60a141448217043247dc0cf80af14d9298e2ed91f1239e08cc010821704c2072c2ab86a6837b09c40de42838bb608ca0ded12d0d7a43d42c48fa9223630d485c934505ca0a0c27f81bd090e298c800814694c713fc22d846108661a9c7b882631fae129c31641bda1ea419c85c82e508fe09a40de820d028e0414870841c84d313fc172821904d202bc7c5818b0cb7098c35342838b121af487a8f8720ce42e4237934504260a8c10b81ab226a14bc932847f0cb60a0c9a58abb1532419432b80eb2129196e14185f1214a4d2c57a8b5320ca298c84a428393522d5457b80e90cb60a0c84ac73f0eda42542295265a69243dc9325135a26a09d485c86bd21ea121c7d4821305ca14f48fb8459263e35245a3531fa1ee4d22596cb2d21ee2abc2f88b2aa26b1af48338fa921720b9423f8275263e14f261dc4d32269242e61d8f0e912b225448589170be6228244ad0f7121217c444a534d803202ac0c58f02a1ef17bc87b534b92ea17c44d345dd8bba176435344398c461a9c2ee8438a6932d1c55b85f116894d162c486bd05ca4d1c9a2864b1fed4d1617286bd0b124d1c7f684df1f22183432190b90d4e11fc2a693490ccd4d0e0fb9220a683103c81a51e58b1247942718b8b042d4cf605581caa4a7481418183b8a00302bc9294c3b83ca13741344c35974213f493180571e0509a610b821900a6067c27f934104d2062a5bfc7eb1f691e1e77186768e37048479f42138d7a165c1098f431fda0f0438d84a509b6137426c8e331b2a39b401c933d2002121423f83eb070a391c61a81cf01323b7238dc2710d7a084c7a183c31fda3e1c2c482e504ea4d0429e90b9042e12b425791f7200211fc146866684273ea410943038f0e1d5a109cf870b12081435e82e5268616ec1e09345042e0864029814301562dfc181871b04264d1c3038273031612b461d9349a0ce15ca9a3c5d30ba21a9a109c26904c6181c2e9821298770b942578fc10c1a492c7c6471b860639ac7238df722be38cc61d81cf03ee1fbc672871b0eb646ec7314c3ba3ca365461d91a786b2398a61dc0390992165c51883150eaa15cc55586c5095a058493191a71c7d0c0e8f286bd0946130425384df0ad213849318e6b1c8e37dc6ca8e331c7e0c0c2a4815300724d1c2788c3b062a3b943a98aab15da473c25082251c1d4d1635e8589268616ec1e08f87268a128c26084df09c613847358d951c664d1c01c855103da1af42cb8a31062a1d543628c3b1dca2aac0e581610032469c1a08e3e987730ec7d28ce4a68f0d3479a8e3ea68b2e2c7c353438b5a3dca9a0c19f1fad400635e8f431fda0f0c1e09001267f192c3045001a002398c719933f1bfa2c5299fc34b243638fa99ec6bd092543960a686b321ca0bda99dc1490592022408c5339829a0afc17a5337829a0ecc05f53358b0205d43fe533389ae14da885c61d0c3612fa371c3b70d6a1e8c371910aa657053499553318d163afa924c62b24914cbe30f864ea65b187c7cd532ba1fe02fa7abc3c10b0e1aec2dd471f8a361ac40528f570e3e3d526cdc367200d32f634585a4996332c41228cbc9aeb366c6ba532988263fe2993c61f086d0f7e1ef846ca64b15f4052907e93fb27f44f353238a0a1a9a990c6bf21e949ae93589fea63f3e348fb531d834605ba577ca9715dd0c9e2748326885b10fc2164a03a22a00ac70e804f043527fe55f89ff0bea280a4e6c519139924de00a801d00c524ce49b931d125e0ec4499531d876e0ed45564937926e2ac298dc14d204d476e20f91db08312b9e15882bb15cd4b060a682f4944b14642be8a2522192bbe58082a515dd3b6e0a686b523de0bd275fc6b1258111c623883c91d7d1c8e24682e30b021c8c105442d8af61ac428c85a50f9e1f543ca842c95373c3406b442d8f0210b2515ca2b1536285c1528a2295370adc1538a9a945728ac76d8aa4a5a7146431f4dfd9bfa4b549695319a632284451382bb14794c6698c8aa1057e2aca98cc2b7058a2c0298bc43b12114bbe25792629ccf4bbc7168e67081a34a298ac3b52081289651285a493fb27fc28c89fca47748ec17b472d82920b2404490a28aab15541c2412f8a9a15b2096c12f025a1cb2957c7490e8a1cbc39b92af04b54c4e34e86930b6949268fc8f1321264922988c6930d36193a769ced31c2d4c3e35c84948a6b14d4986c6b70b752b3626a83f7018e44da070c03f00c5036e070800501b524d65668aa5126a3c5c561530b89ae12b42a68f710a714c2608881151a3540868108ce0a5d70c249755307841e4bda982c40d21094c0e1a68e12a60314742d052ff99c2074c6f952e1944a18e28ddc4c723752a3e0178a8ea5971354970523f8ab64b2a826c581209946be26791ae87af188c1eb50938a1248fa393c489212505560aa87268dd7031c3754ba789ae2e9a83fc3b720fd39de1cd8e76a5d7140425f4ee19e520c426d5ccb91b553b7e76f92eb1dc2074c6714fe58322377a6fed2d31b8710042018d2e9aef065465fc70f0e9132e665c8cbe99e716745a14ccb9b8637f46794cb983c607640ef8cb8997f35dc65f81d5199535de0f08d769abf)) (q (ReplayFast.packedGroup 6 0x1ae429b831e867712bc259833b07050c7e04286bb228e0ebc617831f26a21a5c35c8c87263e2c52643c3eb190e0e9419c833b064214dc824535189164d4499686b916994d4661793510bde122c5a75351a28e0ebc9a8935388fe12429a8c48b167d36863cc8444990f321c6d0845726a210141fc8c96a6a32ec41f78baca69f321c6d05049a092328a1c1c58b074a0e0c7e584be86f70dec630534989fa458a997c6950929451e8a38b49891612245a45147891a451c1d7910f0672122459b510fa21e125298fc31f263d4cb61d78494a63f328c1aa8c64a28f0ebc24a86bb0912451c58c8489076e25228a3c48916a141262008c64a08f040c82446618cba198425f4f53839e1f8279ec4d1269d13ee27d8623097d2cf659e85ef16753c8e207803f06511e161a3915287731e141dc4eed8086451a622c0411ded2e3e3b7838080071234244800286f70ff4631431f863e0dec0428c2f007e454c7fc836307d63c8c776840f1e7a1e5c5c78c73188a325a79ec6c30f1242949a58c709ddb31d47768ca09e470ebc23784909ddb42948b38b8e9b432ed42028ca0990f0ff42058bb08f1f1e3c9a54c45a14a45dc9a5437b863e302461784c506f51456019860f0ede0c521c0c48d091201ac2a48380877712b42b7431f810a0d1c1ab835b22a63182042cc2f010a136c27083bb063e32b41ad8ca4863f0d1c27484db09460c7c5eb8ca3069e31dc8b183470912425c28a8c9b081e0f54654866d16a914561f5934b0f221bb45dc80351e790c7e1a384e909820d6c18f8515212e325c1f5840f18fe32845afc3791dda0c0a18fc35b06a20d1c27484c116be31145e99097063e31cc64b805107d6103c6508b830606078401887a91e45311627484c10a2b00fc2e2835b068e0c8c1f5851517a52d7e1ad8351068e13a4260905707d62f4c5af85c50a2b4d2c3c887890e121f7428a8bb096bf128c2528f5320ae325c1ea916318e5145601a85148777021426d84e1075e30742db83ba96731adc99743bb96be30bc31b8085188a167427084db091a122c1d783bb16962ce49968b5698a31b0c8528c72988b13846154bf98f361ef25c7c48b171d0eee24683ba973f12042484b5f810a136c6134085981230bc04284c116be0dee5cf8c1c80071d8c36187730ea60dec0018314973f122c200863706223c84221460f891a122482344778802101c6504085985e2d7c61384dd010a2f12181c489263d021604283031b4200e4902875d0e123d043ac87a90dda122409c8133027e183c05c86db0de22e7c2b08bf91732103423b811901b52fe61268b98973f48143ae87090fc22e62307cbb717310216346848d091204cc09f868326920c0c9028da10ea61d743af86ed0e124d4426b8bbd0fc2073c2cf87d50dc202e4307808503a607743d8837b17f231446228b9f190d4d469a48ca3240a1d643cd848b080211129a7c3f5269d3ff67fe8316a6934d2465684e317ad4d3e18b8ffd2697122424585c507994d2626b84dd17b12d7e5af934906ae0d54651534996be31941ad8c608a2b093428a87d2a68b00ec8a34a57806a295a99ec0730055498e1f78c60a1db01c40154b5f981213741aa834924c631cc5e9921b0072494c64b8b5f1e322ec25afc0510ea61d743af870906f231fc1d08bb116be12ac2548bb7170600ec03990eca4a7122424583f50b8a494c3fa531f8cda11da931c4d71949494e7fe83cca3eb122c1f884451f1647963c487968897112c8b3c79b0ec944d6274832486f31234244854506f142de1f59096a14b12342459166a12b00fc1b781a900c5411e034837a9e471c147915001822211e27c5c4890916031c1e74f7986f63bb63af87a49c07187c21a43bb96362c4c35d85b28607123490283030775368624692529b33116c1f383e30c4610da699c0451dd933fe7a48cf1894640e25ddc03d009e2eea676c2e90c421a9a12ec6110d4209740b9821a96e7159c82349ff8d6a4c92284c07d16e5015e02b8508921714bc29584be82fb004c0be4213802a008c04b40ab84e202aa0cfccff049a090c69940af99da33bc1a68cf08157162435e80ab1fda16ec1e08f870786084c172819f20ce07b410b8219028602bc284827504ce47d40c58f8d249640d448545098a120d020decf7902cd067e13386bd01563fb42c485bb230e0f047c391e507864d14109859705ca4d340cf8f03042e498c5c591bd14c6130425384e1050a1a9c13a862d084206f496392fd1b4106f60de890ba58e2cb20dec3eb258e2aac2228d071a021e6c31b84f10f7a14820cfc18b015e051c10c828b237902ae2c482e51f0e06f47d4890b1ee616b485c9221033e3b7c0558a631ee209c44ff4a63851a42da4ffc2e50b123e1c7d4890b1ee616b485c81bd2442067c76f80ab223643a435e8a63186a4d141098269039609ec166828b051a47dc29e84db13fe0fac7018d991b4327ac6d089ec9c07380c55581611332150449f4e0387d643a46cccd99005a404a6cccd99069634745f48e009b33380c5f48d1e99ff33fc1228d9893ff43a459689ff1f1634040b0834b1b053e2e55f8441269127fe4ff926b0882272a57ac5891e064cf410b40ab81564a42134c4ad094a14f20cfcaf521723e1c0de85891f521af417282d9023e12040a380ab033e085c7c581ca833f067c10682689f17) (ReplayFast.packedGroup 6 0x210441b84bb0952211446a86070a3617c473542278d62029c1da857b0a363ffa072c2630315027646893b3013a419c41093af01ca029c48088b704ea089c449804b11fd039604e882108de0394113c267114d03969d7857f20ce007c258830b061a094c170822701ca03ac07488bd118a22dc23682750ca21a4c34e8881118209c417d82c70d56185c7da85f103161ffc3fc82170fda1ecc0f6863b0af614347f688be8aff0c24186848b091a10cc47e4227a0ce052442d82750fce12ec254860705c21b240a086ef0e661cfc11388c511020b1c7c48fd11171089e11388a11ad2245a113c80305c24ebc10282fd0cb20ad49b7906521fa08841138893157e1aac30b86791e721f642bf8f3090b70b8483381490d9a1f9e071885b0fcd2186350821690b709d49d688971176012c48747e7a75a244204ec86d015609c44108107004a005c049809d095212dc2b680890fce32ec671856110c2058445047e790b61f9c44e53b58ac221b29d9d0b911a11f9e044816119751df6818877d0fcd1bd606a85f50de94ec624084668cf30ad433c53af8b260c2418580b3075949de30f9276a75b0c24186843288cf03e42334efd81663bf29d5ced705f51cae25184af0a561caa9d4cee721594e9e01d9006a2970b044b7498d92de26348a553a597f642b46214da58026004408f810499f733ec1248d3e99f73694685823f19f5369611e824b1b494e8e01e900688c3118408253a18bba0f9a9cfc6bb09254e7688d9214a7370b3c7f45399824603dc8ce53978a0a18ac8b1407f81fe01fa4eac9d5009627b29cac24715994e4e282861f22c539ce2ab828d0399067e0cf8e72a5bf152c2a686a6a32f01b49364d478946465a69cc4d51a8d34166b28d05048634e22f1c6930bc546462529190a22f298c17c86a69b5f36bc6de83f71a0942662ea83e69b674b7c9658db3098636c26a3c039222e0c5a6a0d099272635042008d46a727100c2028e84a7230b1c575538f83ca488a9c6c1cf012d43b60ad8051061200ec876538b834644929c2c55127094e260f690c4a1e312d4878538788420f428a1c20300e207ea375c3f10dd506e613e914303714e168de81c700ea086a8e8c4d523a14e0e7a68e048ce719cc7c1859e9fe33fc406d4805900a364c0ee8ce2a70318ac132537f86da018a9bece0f048234ba739ce731b6946968d28a86a6f739b467281db1bed4de633182a0a1e306fc78a50ab8562088407890f1215539c62088e70a6ef01dc1cc8386a6eb12bc25385368aab11742aa46fb8df60e5c192800f002245ec1a0537389ca1832738c5d508ae0f9a698c243049209346984d3f9a7e09041238e709a7f351c11d8d3ea047408c05d52d38c2a10fc9695371858e17c433e536f81d20ad408c50a388e6428a9aac4a526a940f6008803b007a40f29b6c4150c11261e0939159024525be4b7898d055e261a9b5c4d70b5a15aa9b4c407241130ce0408c33021944be01b912ea6cf12bc253853ca6cb129c2b55363876a409a98ac41f23fa10728a8c5c5018e45425f8c415173713947fc413189a62e6a060c36317e102ee05d8131018132f635887490e961fb43e88cbd0c7d299635780eb08e62992865c0a726290aa6154902901d2432a9b0c2cb1f0d4c261228d94a55f128c257860c80970ac402552918166177492a5235838a47ce03a92909b7736ec4e7513591a223340154f698a36065273fce831cfe0d4473e4ec7897212ac2b94ccf998607446674a219d8e29241558a209d8f0afc1538af69d77056c76f886a9d571dfc94a4e7382be067c73982411aa13a9e26684c709a23b1a6e2c4c71b89358e84b8363086d353e26b856b127b12b4252853891ab12c42548538919312cc25585388eff12e4255856a8e8312dc254856a8e7712b425285368e6b0bac35d85890d4d1cc607a81228e573f542da4729872e486a360c02f021e02322e7c4cf1e7646ba291c4f30a4513b60f6906287a70f4c6b18eab07ee3aea1e9cd4f08060fc475342f385d21a9c132829523e50a062c0877e84ff151c2b24251a61232cc0898cd2849f011489a413d82a6019c36041358b5a15c2096c4e922bd03be2e283d281db13848aa404b8442185c32c86ab0be24abc395812d0e521fa43fc82f304a2093c91a863b0cee19d401a814f07fe130c237813d0e7643f4140827f026e04d409c80ed01de151c0ea8f690e821cc439a859909da24f428f819101b21b943738799088a232425086c10b9e108c02548c9a17223247d488d4927b00d40b187071f2a036209ec5f10cb21aac110872b0ff219d433b846f0c2e1fa431d92af025a0bcc36c872f1ed204ec09e87410b3242e42488493075e1aec05f893ca5631af42da412d844204b2395c72b0e6e4ac29afc6750d0e167a9aec0f90902049a9adc61f08614d663018601097d451e7ea85ba810b02148a3533d80764cf29abc2d120d14d5625a860ca6a703e409253518f4e11e2996c6c3065d02161d7849108fe021298fd05d05e902169968085246f1ae43044c878d2a10d259ec1030cca0a723f5d1b50c750e0e3f58638863f175421a4085875e12541d7914726a602142468b33091a30bc35c8b3d010b4d448a3808506760c7c190847f07aa106a18fd3510676451c18f847f246d0cee34a8f9a863f0ebc042914726a21a5493b833b0d76)))) (q (q (q (ReplayFast.packedGroup 6 0x227c155887e88e3053423848b585564b0243bc87702b2056c88a8f6f0d2e22dc24981570efe22d445cd2951d7522de43b815902b63dbc94d81570efe3aac75d48b582ae056c8c58212914f12e4255856f02ae056c1098ede9143055c0ad8ede913b3ea4031489782ae056c0fd81f90ab6020485148958ab64a52449c47f0925222e239885a87e705740ad82cf07e5220694d81f890f705646e748558efe07ea25bc103096d214e13a8608908b1acc995483f8d724404208864e8cfb1214092467b8cfa19fc33d4793865a1dec3c983950d16489241ec4ff03423f0a41bc4151fb520962d485af268d20866c683f11b15203e27984c9032214923f3c4d5098e36423dac15109e6472425046c7806e1b1a3d0c19122791e0e12687e1006a2a6a3a0c037018e1b1e36383168e671abc64f82f08df30aec4d44663802e197c331890a8d9b090c61d425184a2337a332c5872619182e1e0930e89770ad455444b782ba056c33282a08963052c0a4881a895312a415d82b9135512a656782c112f111b635a8f088793135c2b5430da3de4afa184c4d1062d02760cf92991a0d007e35b8fec802f005c13b801f061212c40c588531102005c04e830b86e24c3a04ec09d0e664bf2184c26f002d00a63d1904f0ff900962f990e4802f1be44748017097612a437c860511ea23e447785ef004a0f2442a4025813a0c3475e4017802e0c2c18690471169005e47a88f9097612a437c8605013a0c241868017276223a447785ef004a1ddc78d88ea802f005c41e402591ea23e4453804b1115005e0128017020e025404e80290e6612da233c4c723c613c47e644658d622892183ccf71a2a090c68b409da75a02748808465060e1d0403086cc860f0c1c3a08465087a027436688251f5242e4248890708da23441de8f1711f50c1e3a0830712111196232874112051196233883f013a12ec254830b061a0fac85c849311a2440435486930296243c23289110c0a243416084750bde4b9c92c4467813a440423388ea88e315ec9b14307897612a4183830d0c0a203a233c741013a119c25d84a9061a182c474843d1226245c44a84708e8302744224727820e0252366c6cd11c610f447046cd887e4c5a064cfad084603242e691e507a119e62268f21062510ae357932a85fb080c0fe82cb0399050635a85a4813b1ed442a809d1f5223e441088f30fce1ab433c88ef0cae0504245846f05fa23a4242883d029203ac393842a85fb215404e8fa911f2208447987e70d5a19e447786570916108423783eb087a121c47a87a104de0bf445382a30c323f747d146798282122c185830d208e11fc9d888b511d220f416f80e90cb210f40a488f504de42a44534141814e02943a0409d90aa237421f846f106e121423f883d11ea23bc47c826f261e229c1d7882101c60b8432b80eb0292027447393af0cf221ec479857d014a1ab40a0409d8292038c17080eb0916029c19687270d9a1d343c1904d10f6481c04e483791ba10ec47447b585ba0b8c41b42fd84ea234447487a127620bf444582bb1d291e862fa888a8df312ec2548892884b0b74393874d240d050624481410df21ed43d084249127181c7e8486d829603ac08b485b8cae1abc33b4841829235720b2c4d502c91cce01481cf0952005c77543f381ee0a62014c0290952005c77b81a3005102be744834d1d2d00a601483f310821ccc449818f10b60d340c78025060e005c184830d035221b40578eb91ac2463c56682471d2d216e184830d1d6e36dc42d8e89272a354a399c84100520d1c254830709620c24186873310da06a429e864b1b5e3f44474473380520d1c00f80171e3e210426a803300520d1c25d801f0952005c41887070eb648241f5806304ee182c3994893868e220600f801700c521b66db834d1b7d216e01280170612463c6774855a75a23aa1f9c3f310830c1c71543f39cba0c3442083f30812356a420c01700520d1c00f8063031e0c3442088491b7921061858e4310823972424c4d51f5521062288841108b0c34183841890830c2c186890508ca1a4c2494417a2962632014c0291082105c15184bb095218342f2883d11ba12ec2548307061a1064237847f11f2181c47784890cae03ac4108149104249dc47586b91f524a7c13788f311ce229c7d180a705c2038c9434841860e0c3420e8840882f0bf420b88418e6623a220bc307061a121420b42fd897612a41e540299b1a0bf41838e81240a1d74384802887971834881860680530c1c74081b5097600a425483cb1d32181c6a1824106ee39ba1e5c7e11a850dde137823485fb3634183830b06ee0bf475192050eba1c240da82471aad0dde183830d1d4a48143ae8709036a091c6ad42fd9b1a222c0a784bb00520bf4183830906160c341238d4b1ace354c26a9205046e08d43a9875b208e1ddc12f86c311de23ac68883cb09ee46a41bb86f6896f12a425b81cf0ae643a241bc09d10f520c626a81628fcf15f42bd874190f64ebc473473f9e6e0c5a399c307061a35247568d6507ee3af2212c42508a510ae3da842508563c1c229467986120c2c2c383c1074911b642a89070a36242204ec8d127660274055867908d91bbe16693aa8cf312ec254848526421834474874111e619e49da88f88cf30c1c1868ec08aff34c469f446d815609c413a88491062) (ReplayFast.packedGroup 6 0xb5c44181cf04f612dc357920711321d343a287470cae11cc61c876d0f023d843d987db0cee132c22a904d041213d42e0871c9187205443b8581091a20d40a4889f037a0a8c1718abf0d56230c16d82d71106073c13d84b7240e22643a687450e8e195c2398c390eda1e047b087b30fb619dc2658455209a082427a86130e39230e138889a842712f425582130c0e230c1e1930e9187084c25584bd0c0e22e613b89368427057400e8157095612cc00a8d0307864a6c1928341033e340410984b926d622e2109cd07069a236a04ec21311e2207c0de83cb05a2057400e8157095612e425980151186220c5b9929516fa0f0c9b58325068202744634b7d82ba055c6814b738d7641640de48c391ee21dc0de82a30d5e2286960874d0dc21e8a109c2131d8e228443540bd90ee02f482886e111861f544064acd89b21832396c4730e592a6e0a6846c94cb03d40924a259b5a09146cb4a03816200aa4ffc2a1028e08347fa489d8cb2227241dc483107526ae0758ffb24ae481a3b3c07123c114a6021809686671d9c199428f851e0b5a293c529092e149a280c50126451cae9549118802f005c395498d802e42c248bc01721e1244e00b93589223005c99e4661802e198227dc01709f51cc600b8730921f005c8a3490d802e280a07ac01701e9242e00b910a9213005c4854907802e2dca482c0172105162e00b858a89f3005c27c4903802e41c2480c0171f5d23fe00b8eca91fb005c7ea48fb802e3c52015c017005512fe00b84be91f3146488648f58582481c82e867a86770cec94f45cb99623312115c1ad0402055c0ac8d9525fa101467c41ad835a08a60ab85cb02b234320d6c15702b24bf4477820110ee05740d68175045605740ab8d911afe08a46ca422b806a06447058ee91cd506b643b815d02ae05640ad8d6b1bba37346e48de1006a171c06291710c6e1b343ee81ad045523be100815d02ae23bc683819110734c246bf45cb99f206446954201895612f430388390c1a0fac2f2887704de09d42e58175079608022e5c1bd054605740ab815902b637246e68d6b1bba343406280350992090406e8883113e1b9478586af0e4a1c1417885cb02ce1d1c0ea901c91e700d43664201914a06f415182d704f60802366c5c70d9923be0ae815702b223bc6b882411bc923be0ae815702b209346b648ed8a3632f20aac0c50b8e0552475c1450d4d23a65968d9490c7129c43148b58d5e22d2445c2c1111505062be8140882f0bb420b48e7854633ea471c03f26fd22e60ab88b891c31ac496948dd829a27fa423c0a7266d16362c6884691b3480c0de4831807220c2098c03102612356268936891a313546e246fb829a4afa1efc19b19fd03f607e83de864f0d8437d4045808a0c9a466c085175522f60428c149163021462d48af810a3242454c085191d228e0428c36912f02145f74881810a2f3a43fc08516f921ee0428c9290e7021463d4871810a322a437c08518dd21a60428c8c90cf005c10288771c39218e257927490ab4a7494748478aa64a1238ec1530e39210e17090c2855f0a941574839897a12ac325860690074b446c447fd829a1b642ba8f610e961ff434082f687e733240e88cba85370ebc98742078e960bda0dec1bd039e055c0ad8ec71bf5080645782011072200c3a79206840320e4451888b096e22a20decf8702ba056c103829b10e606f410082c1053203dc41941bd837a0a6c13b84bd0956218c30388431c450a6e10381bd097a12ac14d889f07e6211c15c88431c4609dc30343f3913e0fcc46182a510a90a6e7c3829b07e6219c15d887e90cf0a6c443885590860f2c711484382ba055c76a429b90ce210c443815702b607ec0ae8ed5240e1d1c3ed86af0ab60a6c33a484390ce09dc41a84bd0956181c42a884290cf0aec160883490af1aec7a7429b82ba056c3288659053622ca103c1bd040e09dc7c3888311b212f425588d70c0e21562f88e228e73021462542079f0e21a47c388d90e72081c45847398e720fcc94d42078562220a100c8bd10d106f60de889b040106f60de8f8710ee05740ac886910e6212c43386af055621ec0ba8865270221bc245881325821d1443b815d02b2056c6e78de902ea081c4328ae30c22099241dc0f9024d08060ab815b10a906f60de885f11a222bc0ae815b053203dc423887702ea3e1c46c81591b9e0ae444f41bd82ba056c14c80f71f0e06f4100883b057620d2417c033229108067c3815d02b60a6407b81bd02ae0b044408868837b3e1c43b8201037a05d4417884a840305740ad829901ee0a6c32888d1096e055c4528865115220e40a58473040106f60ac81571ade05746f181bd0482343a417c15d02b60a6407b84b7109a215c41786af0296225a100ca65040241820dec15d02b60a6407b883502b6057414d86511f0e06f443888cd02964182438c4b708e623b20dec15902ae3e1c13d84b702ba056c14d8651053203dc6e58de31ade453c4348871106611cc0a58a650e6630e4018824309a606f454348d182ba05640ad829b0d36099244ec0e90de908062ad80810401226e00e8015113921f643b8abf113621f428d81751eaa3f840ca489581022252462c56d1dbd23063579338917f029c99548bd8556219a186c14d061922ee0538844916f146c23643cb897a12ac1e5487f9106)) (q (ReplayFast.packedGroup 6 0x71a63dc61724f931be31486a685d70bac10b821900a6313a62dc0530315243600c890c90ef1624102887705d61adc48586a6989f3f040c54c4b8a9a311e32f84be921b003c4864c3ba0ee189c25f486b9a0a21ac6cf8dc0986f12d40e54c158082485a5f7c501068118a63148625097d2f3e32186490d4d2ece7a68432975700ec3b34b7d8aa212fa5b9c6a70542176c31642d385160b4a5a6c07923792ba603a80b4954f2a9c74183531cf92a9e1a583591d15289673f92f91d1e0d3474349ab9ed6037a49bc0611f01141e96f857281cb141c072416b99e205aa486c01b121924560a1812691cb2454472898e922b0afc15e899a920304740a348f788061b1a478c043242d23be0ce903891cb0b2458048d980da025a46bc4df0ae5229e07a81469073229c41c48d399ba0d4c66b48c99b2a3b7473648c7a5923942461c11111861c1a462c6950d4216e2461c02f1f2a1b5490948b9820a051a459c0c51c0d22b670d8cdd1cc639845478e54915707f41458202914f09349be48a589a600d462348a1853e08ca045c0310115227e8b3844291371e6c221437f8a8a0dfa0dcc1b919e922662ed8234912b35dc17b47fd8ffa211a447c2970399198e17386630d4d221e6c68d2704823822441cf4b2056321243ec247049234ba435cd05049a090473c486581fe217e07d802a90bb135c8aa4859a51a3b22428c57d1d7d1ff60ba87fc909f0ba40a3457f8afe289467e44fb89f610da426c2851e95212e23f90bf106b1a542494833885e116422d86a71cea39da40cc475103119ee2f784750cf519ae35586850cd618ea2f0c0cf0bc2297a36fc4c50dbd20b60e78d32905713548ee4829807e209e2729328904713447f947b1881a1ec47c78308903f029c2bd907e859b03dc16681229037206c518481d849a4c1240dd24116352066355926e902f177490f4815809e068481b4813807e13848bf48118c6e108c5a6480d895e129c29d47dd89ee128229cc4a70a711ede2688fe28efb079c7c9473d83c242d2392c415227512e626f84b88e43094c119471d8042072a2e4c3530b911bf60ed91aa8bfb1d7c3c48bb28beb03140d845f383aa09fa2e4c423097a45dc89c45c1893e3caa29bc0371fe114d617d8278897b108c7a344b98aa207b42b644b789a6090c96b44b18bfa127c7bd43cb898e00dc18c41b1a25e3c620b2c1b102c90bd601a92d885c71bf43db425780764634031422b8032018a114c00f231908862c982eb2521084e2fa84750ced082e5ed8c4f03222f1a104c90113190806553824d1a7906e665b824d198506b684991f881d3171c265866f0a8e17f43ee8ef50e4a06e205ec4d90c964762013c63706b20c443ac87550f921b14778401d9e9a411a00ac887003a446c00a402383b6371a00ec023004e20a400e882b017a20444648208817b009c414801d1056008c0ae815703520184574881c803b009c011887704de205c00e817504ee2042013c02701d202f4456826b10ba23244778228817b08040138023002a06f4151887702ba056405e826504d61a5446481ad109a21640a682ef0afa4a7c3a5884f0fa20edc75f41ad82ba06b411585f326f908260ae81570a36341a05ec201004e02f2100c0150d7e09c494f893681d303a40118877003a05d4138885081d3009c12980bd84f2018401384b3095614dc43b80a5004606f4151815d02ae341c05e814d05de1d3437080bf01720ebc04084950d263aac46c402784ee008c13a801d04de0a6c43b80a5037a0a8c0138175114a22ac0a6857d04263e142d1904103b62192013c877014a06f4151884d10b205342be82131f0a168c82081db109500760ae815702b20072011c02701d2008c00a85870a6a0efc45c40e984022142013c3cb095612f430381bd04ea009a05ec8d7118e1464469409d87160eb2049c4731355009e94d8eab05b5008e25e84ab0c0d00766e68d6b0486378200ac01d11e2207c00a88e507663ea446d401d802a207c1da88e4802b027401180bd0126207c013801d002a084c89a40bd813a21ac2cb88a68127027405e81bd01260b44166886b10ee23dc80b88b28127165c049929b1d55024e2cb81570956008c25c815b002a024c4628832817b21dc04e857d041202f44118819015220b435680e910ee205413388170442012c87e882b0e7a09cc3908f55102103a60748877015212340de82a302ba0564258881b05ea1d343a291731ec22b8c105861104ae099440b40bd841202740a482e3011202f2171c2e310d5084e43b80a50afa06f4151821285c7027410482e311ca052425b827104ea217c1138914896f09c425b44f59a5e34641218cf8896f22cc43b86ad029202942cb827510a223240de82a3035a2274133887c85c7009c00e8023002a44d40de809d054621dc052857d04274c6c44a9040841323dc04e84b710ee15f41048213014a3ee443542138d5a06f41518877104e204c32b84730ac23fac4064209813a1ab425b827b10ee15f40de82a305c6073c16584b10426208c413881b091a02a4075865708e630e417a877d0abe1d343a2876d0f023d843d98ffb209a082427a85c08427009c00e8023002a084c89a45c18b921c72109c8770d5a06f415188a0813b23c404e8213111e205446185c104e6226a2e0c8770b02123441a8149113e06f415182e305b6) (ReplayFast.packedGroup 6 0x361480ec049030122e617282cb1171405e6c28d8b23be35fa0c0c4f30301404676f82851a2d40261208dfe9ff725145a18b051feb2ccc35a88be9d5f360469c8e109ab3100c1f68d249a9b18247314d319a9a3564757460d8bae18321aac3551a613fce117826497e300fc5f84ff19a3e38fc1258e129e133c2401b803319653fae2ce8e609fcb46446d14fe393de27dc1da891e9fc309346c24fdd849636525b8c80f09922dc26f6cded1b213f6e9aa8da29faf389c6c48e53103a348a7eac1911bc1341e0dd82d68d9b1b346e6435586aa341c713435586aa3f461ac8e4e9a7f057494b919c859334fc6c042bd85920af45544fc187c63f227dbcdcb046d3ebe2ab8553179d3eae6e5905e9f3b064468682411b993cb612691409bdb34ac1268e6a91e70ba431092de907319246f645a79eee23cc27ac83909e910e62d384389d8b3cb47274cb5807232d21e4c53b079135666a68d5908123b12513c68720c1257e4af8a269f270e5c8bd92149f131ae43274c6f85d231ba7b5d3a921a13d867dd8fc89eab121c642841c8beb10342fa42398522467c11c4f51a01a3edc77e4ec180723bca29dc4ad094a14ea65ac031006a32d2479c8f314d20c646ca91951afd3af67f28d9294033af44d2483d907a3b9c1b949df9d823baa29cc4af0a7127664ec89df0556280279cc82119f13cc668683f11bad3cb66ea8e351c0a17247244ddb9bb639940c88d8e9e3f129c2b64ee19dc238ba78dc69505f53c562c583aa9e1333540178d1c9e0f33846c881dd1c3d3bce0198cba9de3278c58e851b16353abe759840b1d5d3bae4d2851b134d3ba66c090531c213b866e881911b051ec63d88d7e9dbb2d144f8851b16850eee25183ba9dab12d49b24ecb94d23642763c41f083a11fc1f44ec19d7a146c5ad8b0d01262d4a75ecb591616024c5a84ebb8a3625326b7c3eb1add3ae66958d910482382a75bc4c7236e0c5a6f6c64325be244a44ed149011a01a46f646638d6e198a2fac2450be903a611f80e885630ac444e4025887a0092109c2c704251d061fb8740931b3ea49ce4731837a1cc24aed28114250b0e161895c90a30edc42847b1806e1ec22f9c4cf0be523e635888f8922f44544c6442d894a245a1d8c3b108591bf601986fc90c712d443148fb802a23ea667c5df199d30560f38c149d5b00e48774eab86c64022752c3b5203d19761b4934881fb197407e4ea388ae103c252838b0042129c1f34e95850a129c0f284a5252e072a747c015005535ee0b98d7a8f6b130c3da442588e61092339c6ad0ce51bd616386f49d170b9488b43f987f24542744c6b120213a1e0ed91a49b331aac9b845cf83c2173a066c0cd1b3124162a5930a82bb05744824e4399f2344c0e98cb285eb13cc17a4e399c7237c47258e4300d63762741cb0d161e17bc5824e7f9b0638c40f08cd49cfb33e469681e1196539e670d8e611c12398c0748df09cdf36146c38d6b1b1201ac6b94e519bbe38f425e8e589c3b34746c182411c0138567158d271b1a20747314e078026404a6f7ce511bde3e6466c4de99c66360c1268d1c9bcb39847158df11f323372479ce331c02360c4798d1c840f1c44103422b802208aa6b0c5d71ac133c6678853c9bc707f40e68dcb83fa0a14101499396220b1c4c94dc783ca4a4a6e2c4e522bd2bb658685f1161d03fe01080ff23952b6e5558b1d15da2c7c0258ada9b831aac2f8863a9b7f0d6470544bb89762a52157c2af272136f603c81cc9b6f106487091da9a130d643db428195ae29ac5838afd05022c0a61dc97315420b045594a2f9a1207f24b1cc3b0d4d005e35b801692b728644ad8a0e92bb258c4ae8a2e9ac317540684d018b12061a0cfcd010696067a667c28904650e1e8fc8278869335846678e39069238aa03dc07b070d36be67c81911a1936ae6c08a691c2128f614491f08e4703e451e40a98c2e1aac05481750cb21c8a649c1751415256e160895a947b051447580f71925257e51e82c112bd258e15d82b912c5367e35982f09b2f133477085629af72f6c7e04d798cae1cca0d6c1ad270135c66f48e171b9e384c0358e1492ff0b0c4b882bf12fd35be1f28fc89adb02a43914d5b93c6356c537443988723f2c25f4d698b124bda6b3cd9503a637da6b2d2f31975358671a8e270696392a6aec2e7028d333e1aa834f1c4933360ea81e11999075e6d58ccf03ae07746bd406b8a9201ac1c88ef32385356e0ba8ada9aaf13941924cc19982076c6bc4d5396da30a40f08bc29a970ba43158147052e1a9a6a4d38100ae47e26a1d2bd1c61071e9a681c69443073c5108ae505662c3a69fcd1b049a388a69ed1fd1f91265e5f281d117850b0e15b82c3058a265a1f9d0cd07e607740eb8d729a63397c1ab8e2a9a2b073c8318d149a2f20146c08cd303c2388268acbe5219e2db2688c4c7098638c2687c03719f1341e1ad8e2e9a0b133c9714d038076018a67fc079244d33f60e1828519f718a413241b1881a06c267bc079039533d66258cb704c20a82678cfd721f533be358863e89ab134426a923f1b8d338e26c93470c0d337e9a385dd0839332626e8f9c998704348704cb785ce1a9c623cf51188d197e32f82a099633cb491a4c9f9216193a645c5571915324e96f86669923137c412860c991f137c8c8856c991b4d1c7c84c8b851a))) (q (q (ReplayFast.packedGroup 6 0xa2613082890d4d2b9e50183aa902f3f4476a8347039e2b9c7c8881705ca099c17c82cb05060d0a40bced5068e351c02d806115ce07b47c8807f06e6073c13c82e923f234fc10b88171daa3e446fe91fd1de134fe536834295cf3e1c76a8f9100be018402d807f1a8e0d1c0e7827923f20d0c5368d6f1cee2b9c20e8f4b190a05746204ae79eee0ba400a8ef11a7e37a403680950056041c061822d0d8e2b9c68d4e77a15a39dc7fd43439bfa0d0a40bc41f077a123c23f88169cef3b547c8841f0ab642b410b89170376121495b82af0afe46da4efc2e704610f5e34b8494868747bc70a433980a20d9c73b407f80fe4c3c028833913be3e4477f860907ae0d0a4efc9df1fa3138c8d649df80fe0ce40e789de9eab063c135917f22722cb24efc0511a8e0d0c21089df06ab0d547e849df9bfa3ddc70a8aab1bd211143cd87591d5a343c18b43399fca01fc7b9807f039e0d1c0308dfd18ae38548f78f7709220ce4901841d21ae11fc1e38f55084211143cd875913be0c447175203956e47f676e8dec8673073c1a38fd71bfa27c486b847f1fc60ce47aa51ef89ea468455f86371c6642146ca51a19c5e34ac73587b71c1534fe0fc8d3f0afd3bc66fe8ab6948738bc7198d832106347203fc36700fe09d49c982770456401c62b803b1485351616b82e71a893b2e7788d269487005435c864f23b646848ca407f86ce01440e78d471daa0d0c7c8807f18ae37f45218ec31bd9290e4e68ecb1c5d01fe1b383c5072e0e7400a8051031e068c135805d04e201fc040810d10bf051c03680f51e7d01fe00a8a4300fe0b5c532907121362b6a03fc2e700fe217c0a34a43802a073c0fc87311bfa47bc8fe841d07b200ac84d8079148547f625492651c4547be4358eaea3cb2ca428d8b2aa137301c60d835918493f467258fd11c4d3f060098fc09aa30d9c9874d45828e0a3c35348fba01a23ec02b84a32135007600e82329a1703546a890b51a15045608881151a8908564338214a3c323ec8494a9d8a362a728eecd6b210a37421f0c3e11f913d9e7b3821aa3b73b548ca8fdb1f220b9c88182d6a3973f248e4cf4d09e946de55a8abd126211c455151ab8d72327a8d2ce111c463abc2008e1a955f1dfc8ca49e99a8215fc55749bd93b627a448e8f851379467e048802aa33b08f48048d7ea32b3b546a384bb1fb5463e686810f198d46363148aa0874f0e9c1d280b125b945fe6ca90b51c6545ee768926c91f7403402b88fb25de08524b7c14302452186430896ea2734acc7a6841c9fe7363c85a8e2c92df23ec10a8ff310cd0a56130829511d6051a25dc8391f21105e17282e7055f12ec4b78417055d061e8498185030e014c1d644bb882e12ec4b74ab19e9a1062501c0ad14052a86132827894b747a489c45a394b62ac449785a3154103f607e8230978f301c69c8bc68b4705342d14295828e0a5478f4e8591a2134c2648eb29b5b36b485a8e84962308c4141823324be0e7c93c4af9803629b2573cae716220a9457c47d78fae4afa8bbcb47160a0aac57851739c063c4c13c49638d2a258a2d1c57d0b45459e28d85a092c71a6c3508962a2a34a8c6208f4aa29f4c3c13c47d78fae16828a5c41d1e9a15fa6aecd5d0469451e6be8ee71df92a764be8ad3056a2a72897d12f0ac536ee9358dbb157d226e55980190036226a4aac9551369450621f8ab8836303140d84a439cea051c03a802a804b284c5238927148628a40128a4092bf499c65848e591ca257a89cc399028d43be14990eea26b255c044891e987734b468981db196521ae4358c3a9863151c618512f9e520c52510ca212431446603680949e77133c79d8166a22f01047e351158b12245a662c01b1989295628e8a54a163139485890b8a21b0eb41e2510b933e02244a250f1923a276c4f2847113d1255648e808912a9205e20e8ec71a6e205a877c5570ccd433e2d68fa688730f0c2b8431f92c610e4350831f25d53f2e8fc8fcb031535f62c980b30439331600c81051da1008e66280231af943369228b0a9137041473a45ff8eb218dc44d45f98bfe12642fc472d8ac21ab439650c38e961f4483a50bf81861b1a858c415064141d62b085a0853f032c14f4f1fa4be08da6fcd23d13ed2c061d286a104c9266e2c583a488c7118c20d4993a5562c3a4c7c2a505762bda254c4a913262a92435c99b16020b1c4c74307860e21ac120824d1bf1239e324934711cd2bbe25a8f1e93370aec15c899a956741d41a14a97952e2bbc55950a9876a22fa851c93b076a2c0a65cc4a31f85075e65c81d6a10718dc17a50778df22a8c4ba82c11581239e3338bce8aff239c2bf46f98df22c3c16389908df30ae437c4ffb9ff62ccc4a283b5168541d67c68500a0e3047c0a350659c9e0d4c71a5041883e410420e506389ea2ada82ec59d1a59416612381b4a0a3046c0a34feb9c963fac72f4eff89463bfa827cd1b1c4609146ff4fdd9a7234726bacfdd19f127562c2850a93a327444ea89ea8c431884327486b9aea35f20cfc19f10d528ee7d78912947326d451d851b147115b626f92df0ad94136264907502c5341e0fe8d0704053f8668f8fe11c7d35760658d5d04653bc61268d8c939b2afc4e689c50a362ac24e6c51f13993b0e7788ec313ee14644fc504188b60fa2804c247201140de7ce901f9ad6) (ReplayFast.packedGroup 6 0x454a757c59924b93a1671891d11b25264e7198deb1c0203a4718498f931e264a740c03b22312bbe5778a0c9a6b389c69a8e4a9cef1f9c6c184c91c5d38e671d8f471bb9385e97f8d9087b30f6421a4bb3a3f22eca291caaf0a4637b24cbc997180108ee11d8d188f6313d43d84e15898e0c424bfd2b711310af615e897e9c0f17bc87249df9a3640246c0489993be22626aacde11a1a09146e647b18f62360c68e8d551c011ec68e887b11b2936d61dd8a6c98b7403c62d821694473ea46a94a1d943a29345278a170096288a21cc99b0871354e4cd85708f6347443d88cf89a6b100c69142198d42086268acd891c2e091c691499b9f52266c03f8fdb082a3f94324849295e7196432b8af28173053487f80b893373ea44cd4ae9841a2ba25bec0771e2908e603c8238943f0d9c7c9469d8d261a72074c1d901d10ab61568a1e882f014c20b44b39a2a354a00bc4b3002d10b600a842c8aa7154c69a415b82b62df26d8c6ab25412dce1738b7293ff0b9c4ff433386020cca67ec15b19f921661a38858947b100c7e94155848a0552233c30108cd10960a584248d3b1a7451e4c4b8aee15e42504aeb9896434a094c0f502510ab615b82ad058a2baa14fc235053e08ca6d6c12701e603e41f44027898a1004013499b933615c26b7cd951c4607746724aaf955e37826a7c089142534fe9308f1e9a6b08449334c8580be236259dcfcf27310aae55182ab15312c068718aa780be289602d802a933703b47b9836d00fd253692f823090c3428c5854813a5062642351c3b516750ea611982e904c24b7a18ecf1d00fd03b607683a9261d07ce02780e081db204c00a807f09c21a8c0f981ed1e3a00fc1b7917d1d56016c1a38ff904f203b46a38ed5063a266c0c48e3910c2290a351c81300fe05bc351486190c22cec4a683b516ad0f6e01080d107b60e2a430ca250c6e2a9a351c07f09c200fc7fc8f1d00b6204c755917d06de1a8c00a82790b2232140fc8861223201b441d80f5005645bc8cb8b01045e266a642c07f09c22ca62a8856a91ff043c67246a3902601fc35182791e3a45f46a3831d2071061e7738efd030d204e409807e875345f403f43a78752424c1d3431d863a13842b585511a8e4a9410b821904be050c47f80d1081e1242588ca431c952abe686824d1ad52a9e6fb8de11c7e01ac7234a439a46394c6c48e4f1baa09348414a259c8a37746f9806b1c7526f670f8e230c6e386a351d12900fd15fe7778ce0882f08340c2420b9c3e18dc711407f80fe06a4105830b0791082e03f81a91a9d01fe10582e5155e01fc96384170416099c2bf82cb18ae09d40e786a291a30a1c70382308d473b5411983428aff3e1c105c57f0d46234410548e9a31a09e2468c01523b51a8e03f92c68417105c105822b0afe315c35188d103f202040868aae91a3156c46890ad03762a5c97890f08d47105c2bf9121155d164617486a2815f2a9c0578e808aff105c105807f039e15fc0fb8590895f297c2578a6c8b23315c2a58ed5258e37f470a8f09155613d46f48ded062e1d643cd859113ce2ca4352c51b0899164620e92b71e9a47e4763457f882e082c1158c5700fe073c6a38ed50d4a1644963857f11a207e4040803b012a04340319013003603dc11b48d1835607bc2a881cd137a4e6c43592f08b23073c8568591078a06ec7648a971de11a960278fc314da09bc2d1d2c70685164685685908b2b37f42a58e1523ba290c8428d6e882f105c26f82772325105e20b820b00fe073c76481a304ee3d541a1441784e201fc96382770ab6105c10583af0b46068c0c781cf04d60d0c6f48dfd227234e44744417833a105c0f6821707ae082c0ce841703da48ac10b4417833a42b4105841703de164669a8216882f06740d1820b00fe073c0fc81bb0b221a9420b869721ea48740d1818f1d922a5c2ca46a584ee068c0c78271055e28942cacdad165a0fac7574591833a42b410583c48a973a144688db5098a36c2105c20b0a96368c10586970b2a1a941a3807f039e1644030827505f6099c1b98c5705962c441a1459184161a5c2ca86a1068e01fc0e7859120ce018402d805f04ea10dc17d826718ae07b40c58215190a0fac89c841d07b6342c8f792fc9a1727ec4fa89f313a6275c85589c6990b419c34b90f5039e3b541199265190a255c4e38d0b13e1321697e8dfd23dd2f1e00a802b23e608522cac59504161a5c24945958416152c6d1921d0416152c6a3807f06e60ef42ca807f04161a8421b806100b64a94271854b1b46351c1a381cf1a7e2f1c20e847f190a2a825e3c20b0a96368c2c98dfd1ff522860248d84902f131c7d9420b902e18bc76a8d47068e01fc0e78373041607cc0fb81ed1142041c1678bc704ee016c137818b04663ddc6fe8e151e1213d48d091dd14864b6c6b7c53719f1228676a8d47002a09dc02d805f04ea09bc16b818b05ce085c8ca931101fe00ac07d8147077a02d2105c8171daa351c00a8347039e082c5e393111cee315c02d805f04de1cc407a818b03de22842bf4bc79daa440c5064417842e086c0f7896e8417205c76a8d47002a0d1c03f81cf1cee315c02d932704ea09bc0c58d6f141a20e41f5841704162f1a6b7c57f1e9a35bc20e84a91de34bc48d2457f8afe37f470a91dd1486421467c8d7f0f6e365273bc277102d)) (q (ReplayFast.packedGroup 6 0x198c2c38589045602d2048c64b00eb1ae40488277074603dc0be931105424354215826f082e01d47c082e71f7e041c00a864f0c36333498788e309d6242c0e18fd1073a13d46fe92c70f62468477085371b5d186e07b82a121760a72215d21d0d6e193c30e861b261a441c065815a874702440be90d501ee0b9c00a86430c920e8c091858b0542197c9bc842b100e244c8c39312900f283498946e7882a4dca2c5c0750a4510ae07b817d0542194413a809104ee0b9c0978f8107463b7c092846f02460a8c2f28a490e6628a21d1c09105ce3c9a048c17d21aa09dc07b82e7059e4e6c7e7880701223b5c7e8929f202505f600a817d096a129c2eb91aa82fb09dc13782351fb609d47a6917302fa0b3c142922305360e8c1b68a231b660d9c1a380c321aa027c0838fa90b161b9c2158cf91e721b1c6c146e79caa349447b8e2888571b9c7158d430846294c494842b14591b9e3a08d271a2634b421183ed0dfa075452889291ec628b22c5ce371c490e8e13b8fdb068e030c083862f1c96393c6918e491b1200d41f884c901b21b1c3738e270f320d8c7d68e3486e70e8c2c584e506e505f6137823521aa09dc07b82e7024605f498890d3082e1df414d81231fb60d1c0098fbf020e2c4416488e30b2a073c46c417d81ee048c137823502fa03dc4c3938b04ee09bc11a8fdb1446008486a81fb05ce0a4c0dd8bcf1fa20e8c1cf837296e31544595d1f303950a562ed8294806300c40c88b70836f3f2420e8b2a800f001c02381b7040a062281fcfdb07cd408e34a8261113105b60b68e888ff740fc3fd4fc78d6648ea793c03b11b13b2690a8ec892c7258c2184f0d8a9a15ca411c40d1045323e1ff811301b504be26f812f0b1e2f3c6474d7586d2401a0d0c1a11a07013c68149c384f644c238ccd331336093a0d2c1a51f8d1b4622b850884ff100c82c8f0d01b5023603387190da21f0c543808d056a09fa4a9c03b1e4e404a4a8c951058e0b044e1495192a20aec4a9477784f21ddc7a5938090fb1a5435e8aa085930b2443e8d749ff312b42a88c5a9ec7408c37d4ec186c60e926aec99b040532d60a2812296e71acc31d43e1886e0f82507cfd11201248650a8abf124222ec5074b39996a0c623d3c7a70631154e01891691ff1148e53185530d4d04668a4907904fd01ee7b1807b024902de09b80b7023114461338d5c85e7032c2b841b18a223b0466a40cb8196135c26f84e309c2288c27a8aab258e0f0479a40cb89ae137c27184e10b5216bc51181b1033a129c25182f3046a3d344bf82330042006c0658fc905ce09c413b82950a46333c1428f6f16e602d41ce8bb28a4705f487182bd1482442c66942f389ae137c27184e10b5216bc511826b0363165c25382570a4606c457c8fdb046a08dc174826704c20bcc1448123057a4bc20d8c4f51556128c59c8e2f1cd6382c0d88d2a96734b1c28f916316722afa288cce119aa33741ac85108a47095c29184f5138d148e57c84a709823c246fe8523258e426c79a839d052b0a546ae4523938a148c8e08de895f3129c2518af914bd069e01e81a7200d42ce7a69105216530d68568c34a1c3293452050a986da44ea71bcd1f0e8238da69bcf1f1a6e08da851c5ad25f5424e24884930d760f12842c6270865215e42b83c4a10705cc8564cbd997a1bea6ecc1751bb126ae2e380c5135516ce1e085b2a0df1ad48545005a00a06523c9c0a71f2e1e4c36c4ba186ca2e82816c07f0ae11c7676f90110e3a08c2649ca05192626b2482c90525f53bce01991b920dd32d665a8ef282834ae40a0500f83fa450c0e082d6a01338cc4248d949e8b0ce49584219803200447a2418d9e2610d410c818c9ce343847384ffb8d4e09841414ff98062058a338c6710ac93f6e009801b00c53f4602680b49f87337c763448389063e323d0cdd90f42397a288cce51976338466a8cdd0c6e144475b4df99bf226da074c0e91c3d196e85685930cb53ece8428d908bc71a542f14a4da4ca2322525ca4b0a3229321eec3dd090d3e4e270807e9917322c2c686a69eef103c7fc4f6da1aa48d25adcb5b0ac22d5a7aac901083d204670c8e1b1c26387c4088e229e53176c87786a69b8f132c2618e6a8bb3371c16d442f885e14142ec862c8d0b1a1431d4c7b888231ea78cc4cf205a46ba2c8c2e52716164275ac3591c392d3668b8b4d07e53ace88880cd08653ac69c090fb06893a9e78485a696bb4b1c58a488f911e278a475c509030d223e4fc89f713e60ec44f7407980f223ac2ab888e81d337cc7358e0b1c5e39a4695840d01d10b0e2a382c293fb27f45ae91e489ab13547b64c378ac2256252ac079052230dc78f4a399d4e28e475984cb1d6128e626184c51d6926ee148894c8587132c2b28f291e310af616182bc92b7346c6c08e11105637fa049cac11546024c55d42bd857a256a4dcc9bb147226e452a4f158d2a2a82778d2c715b5117e22f807a988701fc0fe456d8d361a4c2b6462798864854313843483a743540e98127028a3c7a0e9c11b109e08ca0dcc1d303aa06e2777c4c51ddd33366828d9309863642644cdcb1912378a65ec519197926ee4dd89b91369332e37587069983332c6608ccd199511f6088847c9ddf18dc2fb4239828e497c11c4e09a2822b6a3d0cd8d1c121e846934ee78fc63e548eb4ed589ca) (ReplayFast.packedGroup 6 0x1674696899b1b69137631b8d2686af13742718d2b1a5a0d5c2ce85471b2d24be34f8bb6924b3a8c791490586c23c1425190570dd6458a45cc40f21b9095e126803501ba44dc785818f0e0a3d4c12b47b1818a171c7ba46eb86da103c21983b92109186e1a5861a8d7b07c4910469f8e0e00d412686ea8d3b093401a8ccb0fc10dfe267837e819715a406546918d42408a029c05315d1176e34f869c834f0da40d345bb8ad23e4a174c2e922f516e616888b88b070fac7e04505899a44ba1d4c4b5075113b6151919c867316ec86785b885d70b8435586170d210a568f981c8825306f409441b184060af2054c2e504ce41a435e827504e206c405492b11fda16dc2c38d01052a0ce41b6816f11c600fc7ed822b2026013414384ed1e9e492c8588f3f020a22e41458edf09ea0bac55f89ad0a3e2552276c339036202a486e85b6867306c405485b725620ce414a826704e2161c88386bd1fda09d483482e50bb6160c83481b101524ac435e8fed04ce09d413885b70b0e0a5428285db09da46b4253860906723ea47ed878716b9176e17285da8a0b4ac42c386bd1fda0b9428285db80da00ec7e89051012914162db92b10672161c88386bd1fda0b94282858399163e049638edf24f60bae51b8a0714660bac50d892524fe4a9c99a45058b060b9416584ed207a44948d68fa9094e3f6c820901289db0b2c51742eb936a0b2c4944295836202a48838437036202a47a285b681530bac9ab80a905ca3a02054c4ed05d641a41658275052a09c413380ab07822a6456089c7156a2a2c52e80a9157d13b67d4827103621af42dc85830b0a3d0c175827505ca14f426e81fd23e60bf2175d06904e23ea4172895320d23c3c0d8827504e23ea4175826905ca3b7c055895e877f1d745f487091afe38345db8cd085d73ea413a8295157e099c505861714321aac13881b126ce3fdc0558ef9192628146f08ddf0cd2446c6b68a14852b406417286bd1f4e16ac138906904ce13b41418ccf11320a542ed828501fe006c17580b5077e3f6a276c27505ca1af47d385ab19c613d20d8d0cf125e2414834827118a609d435e826705ca165c2dd8c8d144645f47ed889912722afc28289531bfa06c44ac8ee5130e13b488f89550a3e1ec450849878196261a4acc59722fa314c6fe81b101960b645b8810712b2261e7fc857292b337f488f87a112aa147c31b8d670b29255670b8c931bb91416133906904e224bc48286bd18a609d41728c8d14463f6c44c893905964d5c282493998a613d2497c90504e209d435e906904ce0b94646892f144627144f589ed125217c477282cb01322554672492f925e09d448282e50d7a3234834827118a6099c1a384f51fb62262497c271138d24a64e889c4920b16a47d348f7a26a26da282d06905b223dc4cd850491ef41a416c899b1e3a09c413a8abf03da15a40e7851f11ee47847708d2b1cd6493c6c848f7a0d20b644cd8f1d258d0e161c58b7d0709236e4a889e1139e0ae44ac44ed8aa207b4276895e8a0b1414834807f1f2647341278505165207e2282c505059609d41338ada8a0b0b9446d8a31163e474c8c3827113c62aac8198161097636542f88275163912ee25d8a0c868310d421985050681217e2708bea900f201c35a86af16b1201e58586ad161d1f0601d827700c51ec6497808912e51e1e1f58f608e6700bc18a875d0dda1ccc77946c1805e1b040878733801603622e7caf91e91154e8b28457096a4ddc92a43b9802a00fc028839d10bd0e462ce839115aa0ee43e0437f80d246bc1bf854503c2154c2398f18893713242ce849b0b9d197e133911e8c9b433c967461b88462c9207ec3971eb900767a6801d208e03f22e9c09919a5059612681648b4f04ac4b0458b886a3c6c8b943f5985a0fd460b442b80e6287a073c03301cd037e01b80df1f1e0c62185cbb307c90aae06d8fdf224d049e8f38cf7024503c65a38b4115e22b748558b3e80630aac09381cf061601841a3862f224a03c45ed8bc316da00c461240f1802a017c02d82ab14ca0184892812701e2266c0168649074610ac5e78a2f09d708440fe442b8ba612149aa92ad0ccd0e8e00a805f00b641c453242b384823342156ce5f07e2395a155c0f1024244020e1c1c30812100c72e41c39a4e0fec69440f184de09d403780f103850a9e00a8b0081e311bc01685e509020a9c4c780f115e61cca078c98f16b22bdc5708b55195e432407842a7931e2c3c56b8b0b0d5a2b945798b090f0e03c20e1c06f08de179413a802d03862a8c56087330cb22a620e1cac104ea00b41554127805a09bc8a6827500c20d1c847812707d60b5403784151442256a093c061211e09d4016826f229a0d1c0938a2b0386277c4ad8a17130e13947668b4c838709d40bec02d05a9049e030908f04ea00b4137812705aa453415689de824f09d4016817d054e070a037c015024e04ac03780f300762892153caa914320a9c54f41c3805a09d4030817d211e0c2c16a8aef1552286456989391c42387c6c081e10b3a3d8a0bec2d502fa346c70d840307e238444148e1882fb486415982bf152902467008d1d048a38ca016c62f05ce03dc1378075012243540d48fbf0c8a19340be830b203203dc1738fbf212a3f6c809880d005a00ec11a81232736162c4828edf1bfa169a0bec0150a66))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ff412082230c962afa111cb97178605ac616917917fa090406f84e5006a2f6c61284c90fa64b6c38083470d8a306c292835b1816304c193917d1e0a1c946078c2916da0dfc60f416b983604345e18b97049a00d45ed81910fa61c1434f87c9182e45c48ab8bfc821b309489680df81be14340a2810d09662f0c6038bdb032221241118b96821b020408641458346164206fc14501be2f9460082e705ca0abc6198cb4828b037c17384dd028a30946008c291e1e07d425841458356037c0a2810d132e020409181f902d513762ad81ab01be051426e81fb021a37ec040812302d725840b58b9687eb016402e802a81bf309480c84e301022e5c06f8bfd09e2301a06fcc0705ce0b948ab9179182e0fd461680c709a2148489880de8a43093480c8bc289e32f0c2598241044629a2271cb6d1992043226ed019184912c617282a3196a0aba255c41322b9112690880d8884316c42d58ce287df115c2a993771ea90f963378d5e872316749954307829646ca180c66f099612c2132ce471cda38fc73583911ca5098e8ef84231b421e2a111cbaf180d083e4c98e1084032d0c4a28b0513e23b7437d8cbf032d07464a58ebb123d06e6061802a831b387c7118dff1c22342470d416b821e30020b4cd3d1ccd053e028836300c504f618087dc81df25bc7b64023860e06e401185cb03b6080204dd39704c9010633f8684804f24340314011875e4c3c55f400180221c6467c84e1007e3c74896912906c620dc7bb8d27068e34ac1f58d1f1a5e349431b84c5084600040c781910a423432000c4f10a4a41343dc800124510046008882d19f1004627080111966010c9a187671a360744689401182be02040ee8e431716346a003cd27029e34741ac84c10802001c3f1875b0621001e0c684e31a5a349c31b814f1a3a10041ac8007002201040778e95004e07c48018d130cda063c694812105b2026c13d8d211cf61d4c3aa8ef50d8a3e7c2b0852681df06340088041000e03bc0a78d1d1a4e100426084e31a5a18dc2f28b971a3619bc2fb85c51a4a068c3be806322a201347aa9118802306342718d2d1a4e18dc0a78d1d08020d642608cb31e12004468d866f03c617042fb4011829e34740c684e31a5a349c2008cb31f421d7436b8f09000e087c74a80271a2630ec3368f990dfa21048c44007829e34746938401098206342718d2d0c6e0d6417f84a5094634642e391271dde471c11f8d291a36066c6598f091f421d4c3aa8ef50d8a1ed468681990022073c0f28d130a8e3e640038223027900460cc8b971fb205a40b58263002208148ff8d13041a083c67f8a6320e23a2c2ec419b83e2488a077c14f1a3a349c200818d09c634b431b83e501de34642e38eef238e34a40cd86bd1965066e0c684e31a5a349c31b814f1a3a10041ac82ff1f421d4c3aa86c50f6a066c68640ef9a4e053c68e8359080218dc1f7818d09c634b4693814f1a3a0d64200863707ca400c0c78e7b102e1d6427880ef1a3d009e0c68e951a26053c68e8d27080213042718d2d0c6e17dc2e28d251e9609ec7cc8cb32006063c01343e58982138c69684ab172e346c33785f90bee08fc2e28d191a4a3d2c7a680cf007a068c0b4805b005605741abc06d03fd03be3c680ef031a138c6968d270c6e053c68e840109820d5c6898e951a3619bc2fb85c51a4a3d2c028803d034605740b44357831a138c6968d27029e347420083e51a3607641ab83671a450f960c68d270c6e053c68e840106b20f940f883ef9e1219e21f2c18d094e0f9411b801302d209c416a43e58f3606342718d2d1a4e18dc0a78d1d080217941ac827b1f3232cc02083ef08420f9435e841e8843108422443ef9a4e18dc68e84010bca349420e85c5238e34a409084870136411a077c18d09c634b46938637029e347420085e5094e3d3411a82331a4a1074061827b0b8a03bc77791c7089e19bc6948d1b1d2a344c7cc8cb30242121a0c6cd270c6e053c68e840106b233e475687550d8a203c26e8d0c829f349c25184e909ca33e46978637029e063c0c88d0d15f2475427a826f157d053e2708d2d09d213946938d2f0c6e053c1b68d230b3a14342db831b16ae27dc5a1826d07de2af48e48d24829f13a467c814f031e06440f98d0c829f063469384e51a5e138469684e919f2128c5cb814f1a5219b458f83531a3e0c9c90a8d2106fe0ee4659418d89c234b42868d230b6e167458d835b1a4d053e84b84e11a5a1434693814f1a4616dc2ce835b1635053e2728d2f081e34942e28d270c6e0fac27484c10e2e17ec27a814f1a3e2ecc1a98423162d053e27284e9098234bc2078d250b8a0fac69386370e2e17ec16484f5060a33e40a784e11a5a129c5cb83271a4215140c68d0d09e6128437f91af120a32ca0c6c05717f6473c1ce828503191c5e2728d2f1a4e18dc2748cf909c234b42608b970fca1f7c38486c5235e32cc29289051a3d149627883530a4913760cd830f0bca37f469383590f39066e0cd803d009e0c3c26e85e507be3d240b48c57040a128c696818b0b9e09bc6fe8d19157e08fc68d938f03e232cc38b8d128f3b137467c8ead0eb21e6c2268d268a4314840b78cf88a43349c26e84c50bca057c2908d1909ea449c3f1879d089914860278eab03e6349c68f84f111c6348c26e84c5089a1e6c3de85210b2e) (ReplayFast.packedGroup 6 0x42c0178205031e4bf400a82791542094c9c090fb0d2a1a8431284bb1ece16d40ae891700be00fc7708e7708060c5c3a9870b04c2482c75c8fb284c3063c81b89cc82bb063c0848255015a2a843508279270243ec7b3862504a63594085802f040a4bf4061815d19fa13042728ee108060c5c7e987531d723e74385901e84ab175c1428233046e09bc133815d8186042c056860705ae182426084e5020e0fac3638ee0821302b40c792fd02123f6c0ae8691109a0a14118843504de4e945558ded155e06446ca8d851b1618dc597415d821202b427a8aaa8213063c056805b00be1e740618109050a13d40bb836d0a960982084c0df031e02b402f805b0f3a030c8f981090b1a4e145318ccd04aa13d40ae8261821602b47708dfd1fa5095606f8ffb05f20b52084c0df031e02b402f805b0f3a042c0e7899b021213ac90e925f068605761b68176821702b46d78d2a821302b40c7899b199a073c02d879d018604241b18d9b02ba3b846fe8fd702ee3f4c95b8ded19e63af2084c0ad1aca00bc0c7899b199a086c04f842d039e016c3ce80c3215a0814084810b1dc237f418b8fd30ea637b4557870b03020644450410b802a0db40bb810b04de08bc130850b097e0c6c2de8201a4ca09920bbcf73092a4c3c78a4109815a063c4cd8ccd0186094c084836d1ee6453a085c0df05060be48a74109805e02b47708dfd062e3f4c36387531bda2abc27a810902161b0c0c884f302ee087c6c28843066902b60c7803d015a08148568f81036e0d1c02d879d0402085c3be81bb271e4e2c8d680070186129c251931d0e32315c0c680cf0b160d14390825484034e2c90e8200800f001c69542559e1237f4456825501ba03647f88391062e1d4c3858511049623fa288ce1f203a373a1c8ccd5021e384212ac6e51e161b0c3ac8e51062e33547198e29151e3842100c18f007a02b40db805b0f3a030c1a38f81039e46b4253931d27161c6462b8dfd040a1a5c100826720ce0bec1199003271e4684784800704aa03747e986e51c6233545648dea840302b42c4818f007a06dc02d879d263a4e2c3508aa1256e37f40af8200836f46b42538f81271600f47ed8027042a1a8434b921d271e06ec945853482bb366c34c9006815b06dc7d480df031e06dc02d8347007a0054288815d031a400c056814707460d5e43282d684ab1f743de418da71646b498e91a1000e13046fe8f8118ae00f400a818d06ae00ac06185b91c6638c44c98e01049619bc3be8f090f6102b604f938b235a0d1c98e91a1000e016c7c081cf098237f462b803d002a400c9c780ad0056030c3de87dd1fa62a8c55e89311c621ad41c840ad868e02b43de87dd03a32a8c55e8ab520de24c20aec0df0a2206dc8d684a70946063c98e938b1f02315c0ae82a320064e3c91c81470fbe008405682350bb61a4411b8afb04de1a9c13d82cf0d52008404f818f1bfa07449388ec70ddd0746056809f031e057c12a86ef1e26427c1e38a0103a237bc71341d1831e218417887490e1e065c0e8851b0d451f7e06f91ad094e48e40a3809f00b64c749c58dfd007a005401592b70ddf057c5a18201128a2c1435a829b2655057606f818f036e016c7c08c57007a00541ab802b02ba497a1abc0df23e60d5a0aec18f0a2200f40db805b263a4e2c05a8f81235a129462b815d002a00f402d802b263a4e2c95b91ad094e37f40af8c67054e08cc1378200854f08b403a827882bb005401592b7068e37f41538f0903fe07340ae82790c5e12a470f8dcf1c2213cc75b83bd1da514460c791ad094e3e04133851126c208ca288c1b7068e4c749c591a10fbe063c9c591ad036e0d1c98e91a1000e3e0413a805b094a13046fe8c57007a00540c686ef0fca219428846ef807a3f3c377802b039a030c2dc89928fcb4e2c8d6800704ea0bec0c68693053a14423efc18f271646b4003827504ce3e040e784c1263a37f462b9003271e1ef43ee8abf0a3618dc5308dd915211f766aa824502a213cc7008de71c1a0bfc1888547245e0b0a3dece331bc239b47078ce51bee0bfc188815109e603142a38f990ea6422c7e94511a716144454e8abe800f001c69745b99fa61446125823d1c1d063698e938b031a346a0dbc0df235a129c0c7931d271637f47c08c57007a08ac8038fdb00c6404c963804d036e1ef413a8511234227f420f841d2082116c21b85b91e351ef606f818f007a404c7ed9007235a129c98e938b162a41048fc932704f106de9638dfd0152441c2db8437075e41044a08fbb14e62bfc052932b108a1aa432781b68f3b037c5e3473381be236238cc4c1235a152a38bc0c30dfb1a1488c46bd81be321234cc99b0b6d1a1608386c68ceb242c2fdc0a904f117de08887328b97078c7bd45c183322be477b459181be13648678da3254a15343208fe48a4f037c47386088a4313348cc87ee89e346fc37f44e38b5a217214ac0df0529137626e84e315120b0454944e3858e0ae456c44dd930225b415d89848967147c7e34041808219d214cc1bb0532050c3fd44b181be010c88c437fa2863cfc10142e7899e132473442e581be124c94f8a0e84471a7c452416b89d23b320a2c43d227904364cd8f1c81bf037c80c814481bf2f6c5e180df0322043206fc16b185a037c34c82230c5e4db42494223972e2f0c0b58c2d22f2)) (q (ReplayFast.packedGroup 6 0x42c0568d65005e026c03c92fd199a03340648e6b1cae482c3fb40c9832237840648dd6819b36446ca8d8b019318dc1fc409b81be01e40c780ad23e64bf46f682c9155e13d40c884f32016054442682851b2a362c26283050b8a026c6b28109271246140e68ebd1b0e150c25a86f71a6e1b2c5b0409b8076025e0f5809680f3037c0c780ad23e6042c00a809b25e2057403c80c909da175c06680d70076431c06e805b022600ac77080c3259605d606f80ad031e4bf408584030076091c6c8900b0df903be083911881bb037c7ed9013052208da06bd2b30405033606f91f30391032608580cd006a0322066c0df00f20574056809b25e2063c8f9810b25fa364406b80dd218a402c0668d6501de043c402896081bb037c05680791b22035c04d818f23e64bf406e8203007603341a38353200e3612066c03b015a4bc408592fd002a033402d802b0186044c51e8ee08227456407dc36d0921033606f803b015a063c8039013019a444c6c140cd821602b497e84030a6e4b940898d8b1bb6104406640dd815a057403c8d9101ae026c978810b25fa431c4cd8d65021e3c74770840306b214da06bc517157d032606f80c902ba02b404d92f123e6064406e80d71cee0b9c01f917d106e124206ec1cf03be431473440d781920644056809b25e2042c0c792fd02ce1bfc38386c31f2a1d6c6478ddb01ae00fc0a784e5082a0ca489d90a91c7639141a391c325d9035e08580ad25fa3b84201827f1d5a037408792c7018643b46b240c981be01e40ae80ad01364bc48f9810b25fa35ac6ee80350992091c06b81670e0e3e5464780c91bb6031c6eb84110c11035e0e781df218a377a064c10b015a35ac123803525fa323c06e80d71bb6100c8c791591ba101e606f815d015a026c978818f23e6042c97e826f04ea3ebc14a81cd039e09ec03a80791fa203ec27680c91ad637746e680350992059c062817b0e0e375c7ca882901ba100c77040fb81be00542eb823505263f6c5e7839f06e5032627684dd02ea074a03cc0df015a47cc0ae8faf039a01d413786430c92026c9788147047201e414b80fb0206037c056810b09da09d413786490c5e4bf400a84dd03020fac301860125d60c7c1f481d302ea03246ee41d392ca2962064cdd31b9a375c1a980c88303042c05692fd0952426441082ad03223cc20aec0df015a026c97890ad02ba09bc13a81d30b1208440a389bb030208b20e9c0df031e02b40ae827504de190c32490ad01364bc400a8bcf043624349a3814303a628ec2858d511fb61f040918235045b0abc14c82bc83a702b413a92f102164bf488086e7141a3b8498984030952060601890f882bb02b404d92f10216063c97e815d26da3b8473b84030302128c26f81d309da2afc7c3827915424e0434d86a1220e3d9c10d92c702863f4c29b829d018a041c4c5851b1c15074e0c084a7094602b40c792fd0216026c0ae936d1dc2100c73b92f103a6099c11a823301863f6c0dd83470d7a1b1c0878d6483a74db413c81d304361824208858b1ece4b1c12981bb045a4c6402f886684a7417c15780c30d09074e06f82111a7d06068ec809b031e00547c3919111d1057604d818f002a060401d826101360604056818f25fa042c6ed83ff25e2044c7708e7702ba030c7ed83470d8d057673b803b002a43b4433879d122e0574963805b0d2e129c29b82fb09da074c4354181815a4bf40858ddb07fe4bc408982051aca00bc1328ee11cee48243a9875d0e161bb436b80db01b21b0412384ed0012030c7838d6b0bae08d4129818084cb063c00a803f04c313940ae801b0413238c248415d922e082435086970bae0bec550409b815a063c00a831b066a07ac04d90ad037610b40ae83471fb6417c1308ddb04ca139485c88e884cb063c96380511d62099413c4261868e4db430484110c4e4b1a04dc0df021602b419a81eb1aca00bc0f681cf063609840c791f325fa00541a2936d0c1210447708e7723220bf40e68de304f222ac0a380d11fa2280c02f8b3901361d4c3ae87890e12405c0b38f9d1d710d1606f80ad066a07ac6b281ed039e0c6c130818f23e6042c00a8ddb23220bf46f1827911d213042728ee10bee0d1c04d92c6866b037c18d91f3066a07268c881c8866b0c6c8c880df0636063c8f981cb050a0cd41a2869505f22a8219ac0df063618248f981cb050a42b419a81430b1a105420880d1122e017c01d8627258e05721a2c0df031e02b42c691f314c61a9c9a383350636098408586090c0e13042728ee108320d1416d90c104ce057421792c6868b037c0a18107024a00ec4a98867068e42fa19ac0df0b1a086c658431b81be47cc32486431f5e0c6c14a858d0a46086a18dc0df04ea0c6c0a3828b05ae047c880431b81be47cc324831b1fa239cc5e7839f09290c6e06f86491f5e09d40dd8211268e2f3c33392ad05ad095601f814f2152104c80b415d821209540568d65021600bc856818f25fa057405484b904c20c6c75c8f9d1d7a35fc26180c5066a376c08886c701b2360c372803f029e13943c484ab202d0cd608580c5015a35ac13092fd26da18242088ee11dfe362c7d085c90b9a1d4c6c2878900a24e1c1a2431b84c202b4085860904ca376c9b684111dc239dc97288b31fa5099623790b884c30fac304415d81be042412a80ad1aca) (ReplayFast.packedGroup 6 0x8c4e641b9949628d20c8c0df23e607320c0cdfb136626c44d689af054a42ba0bec17d05b505ee11e823f1a5d05de34d8c4682eb09c417c82750152436c24a416780c20f120aec149029624ea0acc4851f9e41f48cf812a829f037c453412fa12e48c208dc9fb13a6275c02589c6823316f4620411387b20f7421a410b8d76224a077caed154503b668b82510b4d03762b485670d6e433c00a8c9e81af037c0ac8c6f0cea1a9a066c049031e07ca035c0df007e0db48af90dd0456404c25284e5071647a4231404981be01e404b80cd015a364417392c50216063c97e801500923b84201924f14d239ac75c82470bae4bc491c8fbf00d607f401d806d202600ac1a3871680d7037c0c780ad012e01e406692c500923b846c892fd0216100c5348eb9249e39ac2eb824725e248e40a38df31cd20b9c01a83190eae1f0c2f987530ebe0904618854700d60d1c02f80d71b364bb406e91811c8a0e8451f40dd876a249a06bc6ad0d8637740a88c23184e38e471d8423085204f48d486530af60b8a035c0df015a042c04b8d9100f2033496280491dc2063c97e840314d2091c9788eb9249e39ac7348df31fb6254c82f91c51ac9012603580790092025c05680cd258a454c2728ded142501ae06f818f015a00fc0249013019a01e40fe81fb023612c2024c097007e063c0a78e3b00f202b406692c51b2237cc6ee810b002a0d1c02d836d25da16dc0358e45009207f44888eed018603cc08387831cd613946b080310c0d01262db8049124e0ed452240498b6e0d1c27b80491cd2151c173803502a246a419987690ec616fc38487c30fc2059c8cd8e6b048e3b4c272860704ea00c416d40cd815a025c0668e2f22fa4bb40c792fd007e053c71d834f09c201e46f98ddd22a6266c035885f1c890336056818f144608ac06680d71bb6037406f81f712a5037605687e725fa042c20180971b2200d418c875d0dae01e46f98d651c2e408441740d781be063c056830f144608ac0668fdb25fa042c20180971b2201e400a93431c2e493c5348e6b1d72137c06e85db0bae4acc47e8bce819b02b497e810b012e364403c92f1259a091c13f8107021e3cfc6b24097821602b497e80cd1aca00bc06b80ed1dc239dc1ac83170eb21e6c04b83590899037606f807f025d025e0c780ad25fa042c03c80cd1aca035c0768ee11cee025c00a862f0c6e037426f91d9232223a4054902c812f0d6401783170eae1f0c3ac879b012e3b7c75e86a5233503b606b810b015a03346b2802f00f2025c0c792fd01de376c08881131dbe3af407684c31d0e0db408c914904f63f6c33686cf0da603743c48f0b20be036c7ce8254822703bc8be849081df03bc084c4e11446454a077c0df015a063c97e8bf101ba18dc01f814f019a01e476f81fd01da0db4471901322a60c8c02684a523d203bc8838f89148d03be1e289b91a760eb2076c0ad019a01e40fe8ebd1dbe4bb42db859d1489035e08580ad019a35940178079012e063c97e83eb080a100c1ff80dd1dc2376c272913b215200fc0a7883706520d1c9768edf1d7a167473785471e7618347ce40cd821602b497e80cd080a100c1ff80dd1dc245646ed40cd81be01b401d938d01be03bc03c803b031e03b47ed8215200e02b406680d71cee4bf47708359021600dc18b875d0e121d4c3618ef525e2025c0a990591ad636148d4838f1eba361c2a48f9f08ce09ec13e85bf1a6e35fa077c0df031e02b401d80ed2026033406b8e7725fa3b841ac810b006e0c5c3ab87c325e201b403c80971d7a37d40fd8547218219c408e8dda81db037c05692fd019a035c7708359021639dc978806d0076005402d802b018605d47e940d781be01b406b91cd133614a206bc0df007602b4036807918b9033606f803b2232037c0c780cd20a204840268208819b037c056806d0076042c97e80151dc239dc1ac809b020e4144363804d0371026e06f8e80812f37240c88d7280f3037c08580ad031e4bf48f980790136037420280cd012e131406b850303d6254c8608347020e14dc4788ee081af037c03c80dd015a4bf404b8637019a00ec085840501361d9c75e866f0bf21f8c7ca80ef01b5025e066803b015a025c97880d70ece39a204bc0df019a00ec8f9809681af042c0568d91006a4bf403c80dd080a026c0ef8f410e0a1c0c3e487c30601033606f810b015a359401792fd00f2037420291f3019a035c076938903da04248de834704f63c745f48dbf1dc103b605692fd021601e406e8405013633340768d911cd2270470540ed805e101475e8637157e09d40768d7f0556270c5f440ed8322078436640dd815a36547ea8e6a81af037c0568d6523e6042c978810f01ae080c68b896112de3fa48fd40d781ae063c066917d02ed035e0568d6502164bc4087809b00f24bf4770854b1bfa14dc06d83591e1639ac6c88f070e0a1f82066c0ad1aca026c03c810b031e4bf406b92f1021e037406680c881bb037c8f98015019e3d347a5826f04ce0a447f48abf12e2051c7df89190d66027c015932b00be00fc1d7835512e5033606f810f005e162c06e82911fd23efc4bd80ed133625840ee8f071ade131406640ed92e6038421d841d12f1037606f855123e646f40e6899b1fb608c4348823704ce177c39a80ec81af037c8f9884d050a03240f691bc8193))) (q (q (ReplayFast.packedGroup 6 0xb40378335090a01849ae8fa9264201fc0dd8211041a42b405a80a100920b244e340a1a6ba14341b8836922b64c3c24a85390d2a0f84164893480ff008c016935d0a12005c047805b00de04742428061039e0d1c083825505ca0ef434b923705920e9c76083a506d21652016c0231aba005a011c02300fe02c4050848501c200b413a8a2105aa02ba070c0a1090a02c403f8023002e3ea46a980e10d7e0bec7728267024229346fe8a1c81c3028424280b100fe008c00b8fa91aa637f48708121015e0b2415d8aa48143028400b40c9909e09e2058c0171f5200c428080a1a17201bc16a80f700be1ccc092407f802e3ea403f80310a0203ea03fc01701f6008c242807f005a09d451082d51a36388c70d82c9080a2ada03fc0a1095601fa050c485002e0db49978d6280ff005c24280231f52354c03f848521ba3dca03fca4d004901e60308016804724dc00bc07f00f2005c05084850162488c01180a914420b54064850126aa4abc13782770c96049c8ea914d00920602064d223015d02d69aa85268047005c911807f00f2028424280b1016a048418d82d51ee609d4916827110a6099c1e2822b06e602cc1ce81c50046168a05ac017244601fc03c80a1090212140588f87144202bc91b850126aa1254137864b21f2149c8a6929d073e0e6c96180e0815f35041648ab680ff01e400b80a109021214058802d01ee12ac09182cd2446182403f80af035237f455b84f51bda40440dc40af8a7e37f44fe920b1bda285a03fc4ab0d76446c7d3922300fe06a49b385ab243640fc13c8fc905122c540cf8ab680ff1aec2da88550b1a3b7c0124079802e028424280b1002a461c2b891d3131a3e9c35d85a90b5a032c05482e7211a15cc1428f0d02b601e407b82a119ea2ecc016862c80f3288416a83a9015e27a200bc0a1090212140588015039e098c7ed83012736047c007803d002e01fc2dd8fa70d7602a42d485670b5a094411f8527193e45cc19985a2802f047c01e80a104c60c047ed8481090a02c403c933f002e4d9c81f8fb71f92418a00bc0a10902047c242839900f24cfc18d826306024e6c058826f0c8a02d488d801724d2160c07840b58a7643e4059903c80f3028408f803d04c60c040fe839905a2028418d811f001e098c180939b0456120424280b1016a0324137930f21f2105c1ce80790a0e342a064c22b001e02d430480c8816b446c35d8fed0169032613c803d025e3f6c00a80c9016606fc10688e90c5201e49518435111d03260c89249095a0f8c2c188ef019227c21ccc11f007a02841318398836f2d045a38b0522ee35e208fc0a104c60c049cd8063045a013c08f83d3235a129462b9019036e36f40ff43d38142098c116811f00c60134027830101620f4c03f8f0316750f4e0508263045a047c1ccc203060300ec08e822c84c7073c05084850162063c13b81a30c1249946fe9008829f462c0fe412b8d7616d2070d2c710360f4c7308e3d1c1a098c72c40a1a126440424880b10142050c48a839d024a12a425581a904d60b3c77840a189220ebc8499101273e42e4058814701e603e405083971db2444425284b5060218143c380e081cf005402e8059029d038659f8b15160a2d145a18945087e32f2050c491075e124c34b86a9212644049cf90b90162041c1d6832b0a16017401d853f02560a8c0708719083e14fc7618d31162a2c145a28b43128a2d1c6cf8f6309e64cac3a480a10ed6039c1ae40e18922424c2498697075a142c01d812b054601740a380f321aa0ebc34a86a922024e7c85c905f154205cc76180e1073206544fc89dd123e27ec4fb8d9f029a11b43a4868b0fda37021ccc7110e1e1d2c3f887cf05e22c3457e8b0f16164cc46e040e1938e2a6455189311582065465f88b48163425c01f848521ae3d3c84986970a16038402c80b100d60eb2070d097090a454c272841b094e00fc86b90930a1644446d6910307d6093c896801514ca03840a784ab033a09ac1cc8883059e13d455f8e090f41142e00a839d00a2053a283c433086e188c81f4503960a2bf421d8b068a03121430444f785ce327a279d0c3118112ce0a684b286730e5c1cc8eb3028d0afe35d8338812f143404b42bb85760adc15f8ace8577293c15d8a1681e303c455b44eb85260a92183c6b30fd60c1a0a5c9610296052449144e19db6272226ec91b133a0ed44d240df81be154a25dc0df0dd512e606f8b2a8843037c21043ef81be0fba1dcc0df07710e8e06f83a28957037c79344a981be4052233c0df22f5118e06f8962885f037c4a9442d81be39c2214c0df1f850f7606f865a87b3037c52a43a181be3ca21c8c0df12990a2606f828886e7037c468434f81be296a1a2c0df11350cd606f89008667037c559432981be3c7a18fc0df19890c6e06f9070860b037c2b6430181be36da17ec0df10710b9e06f8c9085c7037c66f42ad81be3232155c0df17dd0a9606f8c4e853b037c5e7429981be20ca149c0df1da10a1606f85068507037c73a427f81be140213ec0df23e5099606f882484c3037c141425581be465a129c0df25bd094606f93a0847f037c8f8406d81be01b211ec0df0bb908e606f9346845b037c809421b81be429a10ac0df23ed082606f8ba683bf037c7b841dd81be19020e6c0df0d4d051e06f81468393266c8e640239982) (ReplayFast.packedGroup 6 0x1a3434484890d06329c2d2807f0f9a09cc3ed8b531f6a2aea070c03309960c643ae8709176e1d643d483030ea61b0c24480e103d2115c5aa41e997aa32840938ca901f3069c5dd8c75038a2f82070c4cb024231fc01984cb06321d743848bb702422f3409390191905022e0f58c09019206dc0ac8c2f049e07a40458b91176a19b418187ad0f521eac38487c50fc604c489f84b71a362e544268b9c811730bc0db80c9011630240ac824f03d607a407080f919420c9c63a81b9225a32a207cc0c9036e30bc245866d06061eb43d487090f8a2edc89f8bc101f21422070cbcd19022ea418180e1176d07ae604808b019206dc0ac8c2f03d631f49a587910e12093c5d48bb7179907ae604815903d6425c193820121be1a54449420182b203240db8c2f091a122c59a824f09160f0458b89470d1a04cc09f868309162d3c59f8b4b0cda11fc83f8c9917aa1e3c8d741eb96920c9c21941b3891a122c59f8339166503e65a383d5169d022e0648c2f036e0564604848d06fa1dd43c6934b0ebe1efc3cd87790e121b5c2a284cb0d1a04cc09f8683091603e40f581e1176e022c79791af0366158c5d885f120fe110a0f5c24f17a207a6207909681f312341be87750f520c0c61040c9985e4d3c0db8159185e03e41f580c903d2101484b8ba283d312346308045124a2f4c5d88c7f09e22eda0e8c40d176103e685b80f9006610049298c96838b1234245925a838701a424684891ef204ba0dcc48b06a618dc44f90a4836f0004615419f8e5231e20c6cc2f0802122c1a58f2506110566000815906da31a40198ca5000230bc0a7819e82b30db41b8815882b7122c2224159985e056c6328159209206320adc347185e06dc019815b1efe053c6288752836f30bc1a3848b06ce315463090a50c6e112a0dac0fd1efd067e1b88cac831b0ef40c0c48d0912122c59a8b3707aa2cca0adc159068e30bc268851500660004246848906ca063418481810eb232b464187a906060e5c0ad8ca8831b30bc2468489080211dc63f8457072e2cda0c0cc2f09a214540198001091a122418480fb0eb2329463f87a906060e5c650815b88ae2cda0acc347185e00cc79e8001193a3dfc3a986c302b231c41b28c9b029e325a0acc347214a0dc464d414f880203ea09ccbed07023162000ca230001049e245863706b2110c7908e14824715442b940b5a2660cc2000cc2f016a3c7409180011746049c5b141358b52163a093c4d1024203262008c1c800303244398c2f000202d45bd8f1d18b200cc63f840101f604d2091cf1d0192000405a8c2f024e2dbc017812318b2103463f80fb891603ea091cc2f016a00040648f1d16de049c2628123181104be2449000824f049c2458139025e2dec5c484d70b5a428c5c2873b16d618bc1c08b830eea1e6c223412f827204bc09ac135190504e6206840518c104be09784d1024104be09a8c64824f21fc43988b109a2048e20681208193032445e411f8912235420392f48193153c00090a3185e0bcc2b78c27183a16bc31b8015193e047c1ac80c88243183c3b79208823f12341e08b2281f3498c62f4001816a30bc4cd800116de03e460e411d869a0c2407ecf37214903e60f48be7117a122c1278c0909a200cc20080f91822138c61380fb86b217fc18440f9971e4822000c0b5000230ba078c70701cb1eac23d40e18e121eb2000c99b16de00045e240c99e3a3022000c1cf019230840008c09249e2e62000d3410002307434e8c1881930324604903507d62e643f0824d1185032645e88d5080e1d4c4248a690f12090c9a58bff183208242f08048816b03840fa8bc5185e07dc6018249117a2eac5f381cf0192072405a8c09184e06d426b86ff0ebe0e048aa8c1081c315c4064cbab185e22f42d68be7184e12ac05ac1f5039207dc5e28c09180600e437486ff0d861d7c1c08c1101fa3034058c34d214902be2aa848f055502b60198f7e81431dec3cf83950d0e114a047c435086e1ae48808299261d01fe3418b0f09122c242458b070d1204e409980171322212c58286f5154501ee68b90891bf501e689680488063257455e402d8cda0ff425b4017802e3ea401892ad0d7201e4349846b173e0ef403d8077071224f4011802d2322129416780f9090211a47a581cf068e3d241b6834280f700c407c92ad0d7201e4011802d05a20322018c02d002e01ec018831b0926124434a9270806301ec03c8023005a0b3c16880170062016c050930f0922435c237807e80630fac04f801700f601e4011802d059e0b447d4803100b602840478490814349c41b380e50c3e1dda047c3eb05a2354c05080ac80f7005c7d48d53004600b403c80af092244042498697077a0b440e78347020e005403d805b00be0db41b881d101ea299404781eb03e239dc0158255018609e41028217030629b470e81c30d8e34846968d1319f200e429040af802e3ea40168023090a00c42378079059e0b446a9831b013e028405780ad890a073c0a78dfd0a1202b2057c07f04de03c2056c34721ba44b41b1930f040102867e28dfd0ddd00b600b80611f0e005c02f805b005a008c1a38107002a3f3c3988159005602047e281a5224646b406187191bfa063400385c1054e1b1c05689d91ef900b601180171f52354c01681fa806300c4304407fa4ca06da016c0170046)) (q (ReplayFast.packedGroup 6 0x47607c8bb081fb01f42638b6f00660d3407e831481f3047403e402380fa008c60e80f9023b100c1fd8bb481f32dbc01181210c1e1d7c3a987710ec21dd43d48c1d00fa00cc08e8313035e0d1c1a580f9023e2e4207cc1c301f204c2090cc1d004601f45b7848919022ea40db811108f21ea43ac8751079606bc1a58c83179a069c636411d80fa2dbc09084c7195204bc5dc4023983a008c23f846f00fa2dbc08e860f0ebe1d4c8dd81e908062e620f4cb6f00fa22f401980010bca1a34344848d008a2ccc5a3867307822d0a08ec02308fe04e42378b6f000217940428689026604fc3418ba9036e267c5a3810f0cee3c444a24023804604740eac8bd00fa0214346848d091204cc09f868316822cdc1e083bd025a2d444a483591ffd04760118b6f00fa00cc0008c7f008a048465284c70b22328a011cb6f00fa00cc24481d5036e04740e78023134506de03e81b71751075608383eb090d053e5b780850d1a04440878c75029e329a0e8cb6f177a044465541b9869630720dbc40318fd023e30f808e836b1234244818d072e212c59b418d906a10c20acc54f0926137c2d7856a829f2dbc03e8033069a06d2098cbd503862f3203ecc09000213943c2807c81e313642d881dd042a14f2057c39700a202ba03ecb6f00fa04c40a780f1091a122419d8139166d03c65d1848d09120cec4ce8b370222318c23f8b3301aa03c20a7c131117a123424583bd166904e62409352826301f45d18b6f002e04c46318111133104c600b807d025a2c545d1899901aa2aaa096c48908fe2c6203ec07d1179049e231935b21210476307864722c103ee8fa8c7081e3123455a40e5892e4cb43cb40e186b2131c18b40b586b2131c7fe8f8a80fb37140004073898e0d64792831680df0d3407e91e2805b15340ee4001805a2dbc03788bd00020fac86e4001917a01bc86e88bd00de0004617848900e6103c05a8bb1194a32845af866d18fe04b485e934500fa2f4a05acc2f00de01cc20780b5037218dc07280e11749039603788bd06c23c141dc8f3481c322f40378001185e122463a8c79025a19b45af8bcb18da09349a285f9020e03943f140b5917a01bc1b58001185e12246568bb9195219b45af8c83025a42f49a28bd700fb073c08380f10fc101ce20d88bd00de0dac61780731936325c0dc836d22be31c425184bb22c501ce45e806f06d630bc9a5878b0f320db4096915f098202d40398bb900fa2f5a05acbb117a601f6063825680e7122c31b844680df01f445e802d000230bc24480b516ee31a4631866d01c22d7c62c8073217a287c9a281cf18aa041c23d8ba30f4a1eb43618709038a1f845ee8bc9177607c403740e1816a01f407d40b580fa30bc23b80e100fa02d45da800100fa32ac45e8c2f006e01146408073143e31d408e8ca906e206845f081c50d861d4c411834b194102d60708001185e2e6401b80b50076049c6568ca5031a31e40d38d7517b2063c0b24127985e00dc05a8001029e329208fc1a71749038661784d100fa22f40168001171a2e1c203830301c21e943d480390d861d7c3ac8b6506f20c445bd834717762d9c0e28b8316f2049c3948b8881f70dec61740b589a202d2070cc2f09a200b40008b8d170e02d63d3830280e301cc038813880fb01f4604408b891a122c1a584450f2e1e6c3618759016901f6617807d01160324070840106b20d2c608800101f62ef45dc8ba5008a069c01c8b9081f7000401b8045185503860008c2f194a2ec463f8037081a0112064c0172689022e61780c903a200040648ca5117a01f46178bb1006e3cf40228c97011631fa064c0c9185e10040008bbd01c22ea41bc876f1cf503866178401117a01f40399345143e0fbc5d2841d175a10cc0dc861b06e22ee2064cc2f0802122c792882281170fbc9a2407d917a00b40008c2f171a2ddc5b18037081a01145bd8b8301f62e2403e86d116d61ca480c8b7916ca0d2c0ea881c80fb00b46178b7716c600dc2068001171a01145bd88bd083a06ca022c3790ede1fd2016c08b185e000443d80451152233401688810cda047c458840b08fa1ea43e2913f112e01f41258d3303ca1ce203ec40b038621cc336847d0f521f1489f889700fa15643d587e3022200bc265880b1356127c45188090b96073c5c98738805b21a4064887107fa0c0c3d687a90f561c243e287e3026244fc0168739112e21344514045811630bc000887b10d2132c02288b10066100418c81270eb222bc3cd80e102b22202070c0451162100401984cb063203843ae41598802122c222834b034e21ba022c0c910e212342458925081e21cc1be87750f3605644408045068e2334202844482b312341be877901c31c245db88cc819303244588869119a24bc440824f068e47d2064c03324a5022e61781b7011600cc9298c190192022c61781b7099604840ac80e103d22ea4244845703022c641cb8ba506962ec20f4c03309960c643ac87a906061d7438487530d863bd40f48f2f0262090c6268c3f1e96213413d8a8717ed038661781b70192022c01984cb06321d643d483030eba1c243a986c302b22edc0f48c2f036e0564064808b01c219bc01984cb06321d643d48303024230443468489026604fc341845703022d0458c8397090a0f044d18b51129241fc4fa81eb029e047463941eb810a) (ReplayFast.packedGroup 6 0x1ae44d085930166053c0e68ced1306038c12e414f829e05661378982829f02cc2c9891b0df61d2439787950d724a7c88089a121e605cc6be814f075a1174284414f8ca22664880846f0d72268448d814d05da0cac821843b133e224c4d49077068a41840dd856112c104fe0a680a7027e22fc7cb88450d021b644d3877b20f64c9a09fc38f09ba0ecc09ccfa9133104d631b8035049a22948ba8705093a1f245df413386ca14fa098cdc325a904be7b58184825b40647a48cb90091049e00b809a80df08ac0374121838e072a026c04d0759047e8129206823b0b5c6e582da820b22ac08240df8cae037a07ec01505aa05dc90040fb8bfa1b3c8b040f1918e3b7c53180f081f335ec0c440e79c1a364c1208d2c8003000417540e580023aba06fc0011f7903760008db0816b000477d40b180024282057c00115c5022e00086c8810b00043ec407f80021eca01cc0391a1e360a01cc039006a347203ec9df09da08ec67c4073922a039a038cd231c4e05946c4404584be13d2016c2930315008e1a0833e800b00b401184df0d6e005432580450392266c0f781f7261a243c33285850baa3d74764833d00e23e1c2c28015000a35a46b8407184e609b400291d51ae1011601186b70c86094c46b402d84ee16a401182650d6e288c321809b0e4612a2011c0dd0452288c3e04005952e2bac435400389b208e425f4001983a01c4000802d115d000600280710046000c000842b005a2f5c0228170805b2e640168403006e122c0394045800a01c45cc802d080600dc0118bd7190607d40228cac800b01c45cc802d080600141ac8c2680e3000c011803b035235d2001c003181900b65cc8003004600040168c5509ca010c7828b9b068e104c07d402d805a3022037c0171e7d00b65cc802300021394021800900fa0d1c8fa932910e100261b08f04800b122c7928eac80072e64004802d000a008c0388c9710d2328c1a680b100de1d8c1f584090ee602140018381194a2eac5fa407180121234245834b08061114072808a801300b400480050046000462f88b118ca31841a990a50ed21d8c384877300e201fc20880df174631641c08bed210e1c6c5d58c15039e31245e48db31fcd01fe0048c6300122e8c0048c61005a31941a990a50eca1e6c24583ff088900b6000807f015e175405a887b219e354c3bf802c816b000405785d500460dc405a90cf01f207dc0de802d9a8e13e426c9333005a12fa07cc4d9026a0eec18281dd266502d61b8807f194a0024634834b0046122c0d08be3038a1d943cd8bbd08061112057c005183101fe0048005004601fc62f8c970696000c0648c7c80ff002401180010baa01fc45888690696000c439934521ae0004987914480ff01fc0008371015e468c0d48fda815f005400084d9065610dc27d861f212101fe0118371034202bc1b8850d037201fa057c00108220fac011800909122f7463181c50eca1d8c3d4877300e23cfc0838478810b008c65080df18fd01fe0118081010a1a342468133027e1a0c58983c1163624fc82585a48007123424584cd06f2000c3af83310ea64932004c00900fb00042728f05004500260118043000200141b6882710e100160008009000a13948af8868800b00240028c608013001400483eb07e201f2004c005091600243c587610f3207140578bdd00fe1112057c00109ca457c00084e500121e2c3b080231e0a44b41a390a5115d01fe011834706a606846324009800a1234244848b1f160f3c1e68009093a0cdc3b2879b02b60d4c0118ba3119a0dac5dc407d8046000482a8ba2800b1234244848b00fa0fb41a5807f079e0f3400280fc80ff1234245878b0f1a1d843ac832f0662125c899407d80fa0fdc5d8407d80fa3e2c5d8407d8f161d840e280b1004621a45ef8ca306e20682011cb6f00fa22f401180b5015e01fc07c8bb107ee3e2c037878d19461d647d084e3194903e603f80b5015e2dbc03e8033091a122424583ed069603e41e783cd01fb002424c873f066103e603e80b5015e0d2c03f83ed16de00cc246848b0f161e343b08759187a0cba03fc0b5015e000445e802300fe03f403e8bad192e100c037834b19360dc426c80f8816b22f4011807f091e0e5c22f855505060d9c15540af800222f4011807f01fa2dbc03e8033174a31cc0578c71080602d463b40fd88ae4ddc21640af80fa2e9420180af117a000426c80f9077a47d40c08c7081f301fc24480f9025a2c9a07cc07f00460004245847f08ae237c0938b24815f008c45e807f00fa0d1c0578ba5080603e423f81b281f301f401188bd068e01fc0578ba50806075203fc023117a01f403f8bb101f20d641a58bb90e522e9207cc0f9023e122458c40f980fe2ec407c8023117a01f407e8bb909c62ef4266811d01162e9208ec023117a0e5c08e40fd80fa01fc5d8811f01f2008c45e848d09160d6407e8b15174a212c1cb8b2080ff22f408e83c100fd047607c807d061e12345998181083101fe08f8023117a0f141cb9111023a42e403f848b16922d2c09c814f1341047e07c8023117a123424583bd166606040da8b34823b047408f8001117a0564011411f81f22dbc03e8033091232ac6528cad03a24d44070411d81f2008c45e807d0912138c6558ca503a211e43d487590ea20d2c0cf40f980fa03e408e84091941)))) (q (q (q (ReplayFast.packedGroup 6 0x1c20d7c1ad1b12134c691824d006a392c20285e5225a393c31b81af1d5641941fc8a431c92178470280c51dce45c20d7cd23035a36241268abf09a6392c202818f04da2294382869f0f9239248939382835b4c746918e4b080a389c01b803d2032393c1aa863701c204fc3aa8e050d8a17046ea80490dbd069e6c48e27118e414a058c4ef0161061e05e8e04808713f4021415980b6017c43241418c26194c2f386ab00fe483a098c4ad094a010a076c20301d9048655e8aa30282297207cd12d19c24c7465d836d024207cc02480f88243063c8968ce1263a32ec07cccdd11a6371467281351965008e1ce802281e703e402440f1a2a6128c8b140d18d7616ca04ad1af20e6126a021c1a90a7900ee0218099012a07248a140278daa3e5408884488007433c0018027203203442c4890d120600ec00281a900be4d9c7db81fd03760a8c054912d0a1a09e467884d901e205cc106814709ea37f455f80f32082427c6d2841e81e72a944e586b31aee0bc2078d0cf000640640688589121a240c01d80050352017c9b38fb710fa02a413c8cf109b244b49c0878709ea10a455b40d183523ea47ed4013802603449068356804f000c0d480a90b12243489690cf000a0054078802712060dc4298852d1e8646b40fd8203037e020425f813102423584079809a826308bc13c4121a35a178c474820d198503c601d803d0405000e7d381210cba06a478080050152162448690cf002a0ebc2d8821906e21ebc134815901e2072c57a8f511dbe13fc4908003008903c60ac83af000a02a40c380f107822482078c0f102b206a42c4890d0f5e08642d88f01219e345c76f8a6307ba16f2078c005035202a41b88159030e162448687af04320ebc090865d1e0244b48678efd1242345c73f80f1026213540bb4187835216c47808589084213d414482c882b300140d485fa824306a400280a902420dc41348159070d05de13d8039202239fc73e88c9077e0c620acc3710b6206a42c4890d17421ca447d8c350166061c6a584b8824306a47808005015244b486788c5086e35d490d83690076416c85680b31ed64d9c12f90d505b63fdc15e904f1a2e032e6a08daa800b0014093852f0a5606a435b862f0b120054322864b03be198c330826f18b6155c1d08909024208f40e7912d20323f247534075863e062a002c6b70b123fb40d380050b124c3435b8fed002a032c17e862104ee05da00fce1b06b23842002c0050d6e124a002c6b71fda005425682770152128c64f85e5000a156c31788d717e6105400f9173274a11bc05492c702b22bf447a8b1e800b1adc7f680050b12005498681ad035e032c64f8877121608e4489872300ea120c09241af835a162498686b71fda12b42a888f3201a316c0308856835b1adc7f68589034f0684256855111e609dc62d41a1802a4c3435b80cb09ed06268fc8f1305324a8c0d682211a9103ee017811101f506068af84a321ba0db48b184bb083505de35b85b518b615444898c9e82e30b6c47281659f4a174a0adcccf050e13aa09fc5c7048a3ec200fc99b0a66007a09cc15b02b204e409f895702e2268430a891b1f52266425981ae8273056c0b889a102b210fc09c415b827e255c0b889a102b218bc4d28eeb02b610fc21e8999133e246c4d481a113223c5c4ce83bd092211bc23f81a70cae268a0adc1590c5e04fc4ab8eeb134a05c44d0861519de1fcc3f8874f0fa2056c4c881890d7e4a7c4ce84dd1d11056e37d891a827f056413889910d6605c44d086151236053417b87490e9a1e543f686e102ca3ea44cc843f0c7e09ac4c180e3208a410c09f899d06560d44868815a82cb09c44c881590d66246c0a682f70e921fb40b889a1134a23840b2417182ee06bc0b8815882ef05dc0ac818902e226420bbc18102ed0596030899882b302ac4d3414f87661e4a09fc91b075e0f043c9899c8157246c05589a5027e26440d089a8827f02ac0b2813f029e267209fc0ab134a1ad448d930f075e22fa055d30f075e246c7d4911b133226740ac89670156264442386d90aea1dec3a5891b029a029c17b813f0d02406c4d04159a23626747d4899904ee255c0ac81af815226420acc91b0ffa05620b3c167261d069e48d814d05da4afc3a387db20ee3ed44ba40418d5a069c3f680410c76200434592ba834f1ab43e787ff26bd068613a89a70d7e165c0c4929f133a13742bd827112ae3bac74487cf0fa206843f6866b04ce00044c141a18b2e1afc13a89a703124a7c26e849308de26742bd89750be206844b087d50f9a1e043ed91eb1d4a3e8c19583750cb2195c4c489a3059611fc59e830b208d06868f682c51f06439a0c4c999134a099c138922d130625d44ab861703121fcc38a819f9ed205cc02441898a3237044d4417782ee26420c0c0610302099c754418180c2255c7b98371009105de48d813f067626720b8c91b02e2446c09f899c82e32694359891b0df604fc3a4874b133a1fb43e8833b13320edc75f85190d1618ec4d485f112e9059630f930f02e205940bb41718c3e0bb4987817102ef49c41e24171a2021ae4701861f253e164c059808f044209bc41f840f082225d46a290192295059635c929f1332269448d896711ba09dc4ab414fa61e0ebc4d2891b0df61d34370814f02b71e8c4b3414f9236269437d87490e5e) (ReplayFast.packedGroup 6 0x14340108ae703b2057c02181391fc621840cb815d040d0766021827d18863b7c5228927076a28fa0ebc061022b049c0d481150a7d047e0d48a23079102f60528149023d01ee00b8f0f219e01ec7d383af12c2000c50489270292029405f85750e963e1c514906b149101ee0e7807a80e7192c7fb85d1017a02a40d4807315410756084902c82af04247d3902c80a3055c91181a3177600f4031826700a205bc13a901900923e1c0bdc2cb258e24a20abd223007a055c1a3817b03e2079c69780611e9205bc02d82fb0982129c133806d0d260a7c0158e0f018638cc6fe81b91fa505ee1a392231cda099c0308f4904ea05bc09684a713f233947198dfd015a1d74376817b1c460b2c08d417b9a5e00bc08780db01b205ec06182351c1d074629f880d06ed06b60d681388393491c52041c78a3622dc17b868b0fd50716903925708a9070e04f81371eb208720dfc07d017a0b220dec24b1a3106e60bd904e82a30ae415b896081e30dc407840ab802e02aa09ec1510279032e29980ca836f050c1ec41b5839e1c72046c1d9011906ce1db8cbc816f052405b41af8112252c2b0894e835b353c49841a796b6291a0c3d00d11d642b20a0ca27204d03962f286ad0a1a05040724181a10622520a0c6110c9d04be2bf8cdc82532c2c1db893a822b03c498740fd854606c2078c6b9019620347ed912d203203f4566826f01e208d483140fd8c963f6c065880d04de08d4449853b079243e41f58017203244b4317864504ea3b1c9938855073a077c6a281470cce0a5c0eb8ea681e31e1c7e48e67264e0a641f340cb835209d429791ad04de433c1158fdb225a0054002829b019616ac02140cb8c961914297852b0d6e077c65b889920da3b7c0fe80fd1442413c06540ed8c3a14ac4ea40c9857a0b6c00c409d829a0132039c003102901c60a084a0809b1abc98f885a80774dd47fb4019830e006420a803b263a01ca01dc01909ca00fc192803b030e0db486b80988077061c98e810900760db486b837e80773b5400cd31d225a04240c3801906da16dc76990d700760dfc68b8a448033042400c912d263a013403885b7059224ca026c109030e4c7400c912d007e386c70f832510ae3cd41bf8e1306a6059200cc01906da0d8c02683d7075501360de8187003200fc501814300b601841b6836321a20dbc026804911de0e9c09784ad04be0f6a026c10900320dbc1b68ed30b6e01844fb4019849e00640268073821203b2026c01922a6139425281ad030e06f420d806d096203c448a883b01390066039915309ca093c01f8d1b034e22e400c84a5098206b4084834f009a018c0c782771a2e03246c092510dfe1c0c3af87c31e5a3a846758b691d1903266d38e990fee3a42039d15309ca44b40c381a7117206b40648181009a12ec3e08810803344b48a984e51d3e042474e84a5035a069c0c38073003201341c5883b268a339c0948e9b0cda04544d44129a2a61394896824f021222e40d78d1a80e744b48a984e51d3e093c6d4803f00c6063c03988b91a363a5c1118e9280e704a4039803a825344b474d803f19ce04a408a8138835b069c8af8587034e0e6c34b86a10212061c01f84a709ca13a426d81ad00c6006c21b8493090a224c69d83e922d6346c76181af9d2e3a746738da91d2624bc74f41ad831e136c27484e51a36386c70f8e231b02384c1a9813481e300fc028924301e1069e8a984e5030e124426d840f094612549878695086a458c4084187830e425c1b6930e830f4c748ad8609059226f455f414584ee3aaa062c2771fb50136028804c8087010c0a2816f00e303140a2818700e2394c02184e5035a34548ec8649034e012412f815a834f01c4729804309ca03148ec862f034e104c72483eb030e393c6c484c9028a392c75590651c6a3eb45fc8524835b348c0388e530086069c2098e49018e0fac0c38e4f1b12132489b80711ca6010c0d384151c9a104c72480c50bae05140c38e4b00923aac12f8a5f009e3f2c5368e35025e42cc01084ad08460e3456884511c81069e0d780c59c0a03140388e532256010a062cd231b1209040628145008601c47298e4b07d6104c7248eab1c6a295c8ef4145830e393c0388e53008613946918e4b031e069c0ce8dd5035a362401a832122da0d1c71a81b31c0a09043e982f50dfe1b0c0a28f468367069c0d7c04300e2394c272860c835b069c7e28042834f010c0c781a7068e0d8c00a819d1c9601c472980430826392471a84231a46031c20a8e4d07d6061c72784e51baa3b1425e85d70eca1b0c3c687b907a20f3c24c844f08a21494720862f23220e120d3c0711ca63b540214187a25a010e0d68d89034e01c472984d91a6a389c691864b008620ac0c34043868e010c1a441ada032069e0388e5327160d5469a8e271a4636240d3882b1c09069e6c48e271a6a392c69180371c9e03843aa86c50eba1c241aa80711ca6175c0d38dd50092203c3e98d390c5e34540e78f911006231c8c89232834f067412f8a5f107a3f6a038c071035e389c0d68d8909a6348c12681a706aa01243db92e51c0a178472441a7835e389c0d68d8909a6348c1268e4b080a17940d98fd70a6e073c083809919b2069c5118fa4836701c40c781af1c4e06b46c48d23068e0d2427e93a7249e19344634071835e348c0d68e4b080a)) (q (ReplayFast.packedGroup 6 0x9a0fbc4090bed015612287b080470154011412d831e04b20c0c1fd03ee06020fdceb51d7107e6030817a82fb09d40be41f383e634aa00ec01d1679006e118823300362e020fbc391042209820c8c27d03223f44145814683e7417402141ef9fba33e20f6c4031cc107ae054922c802b005455341db802a0fd2009c0150025056600a815881eb005407a412b800a04aa0c4c03701b23c2c3ac83cb0fea39a20bdcbbb203201240bd803d000a068c9c591ad263a06249d18fdb094e08b40ed82fb00a21a546dd84372081076e02481db04f105ee0bd901903132eec024803d03464e2c8d6931d018a4e8c253822d264e06220bdc03d1776488c0d1938b235a406498e93a31fb6129c024822d03b605ec13c41dba3f206263c39041258e279a019ce33234e39aa012cfa10ea600cc26382ff02a6076c61882c30a1e0092068c0d11635051617f8fcd015903ce002931301e5013602680a915f9013649f801705da21ac021826f163a2c7c55585f1009a1aec068939f031207b2026c14d0d76124c085846f009a2c62068c27703d6051459889430d6603420a2c1eb0d5e24fc068c005035203448839313038e1cd41d781eb028a4caa0f6cb1f163a24fc58b8b15087a381a0f5c27115f907a6718866f1c6503de00291068103099c7ed899480e303dc33e40258b321574038401f861e020470f804f033a346c70d801f080602b43ac879b03ba0094774895b059217847b28a6d1c32384c77f81df8c5e3eb2012ce1b0342144c012904f04162afa0eec1cf2446345a0ecc3f10081075e0a382910651072e6c283531b2105de0e78edf1cfe39f446481cb081a05da0eacd69009227e44f289db11762472014c93f16262bf45378d5b0b0200a20e9ca3f1452249c45d8a46839313948ec41c7800a16da0d0c1990b9d065e32c8818830706a47f64145814a029c5384143a20201ae0c1806b0d6e001489685b480d709dc987806b04ee4c3c0c1814306da0514886414382860db401f822c830744b45f8921c830332240fe81c1192905c62f790d882cb25ac0e94157a572168209ad0050b49047e6c98e6d1cd204d4696410d9a0e0b6a03dc005040601ea07dc61701f101ce039802081f32dcc8da91b2819315ec06440ed814e035e2bd8f5f2061032635885a48127031c07d40538cfe1a1c2d24005802e055c02982770009014e02980c90b76024c944810d00a5024e029810d000a09ac13881d50b5e014c2d482ad0192073c00a81a905c625fc20e8907078e068c1a184f5258e09fc22c809302710326029815700820754173899b206a37f2029c00504e207540298a23000a06a416d82bd22fa3d5c8c392151c22387c981816480a7075400282bf021206a47ab885914463dcc0b84005800a06042b88005815200140298057802e0b6a002c057002a16ec02990cf1f4e16a435d8567023e1a6c7ab8a23002e0a3c16b822b196e119c00281830bf5015e00a85bb00a6433c7d385a90d76159c08f8f5703da288c7b78017051e08ac7e8814680a7433c7d380530192288c1e0801700ae026401592c71f4a2394669405381921aec2dd85671f4e16a41e0801701ae288c62b8d0304563f6c0fc849300a6051c14b846081933e9c07c8a23002e012446d806f0782159c62b85a903f203b40d080c881db288c01585670b761aec00a810b05c6065c48385fb01da4e4c41f862681f3288c7d382f30092005c04c88f719ba334c67080f925d1065e31483a119f506064cd831c820b007c70f40f986b2454c66a40c9a4ca1824711404181922c5403080408193032407c8105002e04e45a18b450a3225141db8b0515361a2c9328306820b09dc02040f984e20102064c041128a06a45a38017019204e40208271160a481c3a686e1128a01041388b05029a06a47ab8f97166503261d98f57166502ae1da8f96808301040558275160a251498783af00860f0c1de8ff5168502ae58a804113e24c3c13a80ab128a2c140a480c916860f1428e88dd0d6a03e2064c04104ea2c144a289f1000a182c53b8b330ffa09bc56e4041968a01044a280c900860f0459980a7015221145824041808203261d780c9092901060828b0500822d1a082c945002e04e40a48b4516861ac476e89f1116e3c5c2be8b3301f3060453b40c98d761afc5a38b43160a251476e8f1716661a545a286b3029a0bdc3a587d10e921fb43a782dd13e2005c09c82c101920ebc1db8491162a11bc7cd8b3f0c2a18ec0428a270b3d02162cd8669010903263598043038e459c24783bd0cda14fc7324041928a27c45a18275168a010453b871f04ce2b72020cedd168a2d0c7c382670546499455b804115ba012c0e4906715e100ae12780a9002a3c748a9803f212e16dc88393130946129442b873511de12c435d8493009222e407c80590192403c1018de3002600aa07cd09710ae12c48a98f35049e041447b80f8820b005c1158fdb1e3a01bc01f90dd045a042c082411f98de19d40e6411589ce3112012d1ad04de128c8ea4021824e075c08a901906e24c3c00b8f73068e047c8968fef01fa008468382db1a2e0b24774402183ae04541b8930f1fde017c02d8015004200ac80c893d092a1a541b4910f002e3dcc08f912d102a2a846f1811d256e345c0124021822a0dc40eb84950d2e1aa402f80171ee60da408f8015225a) (ReplayFast.packedGroup 6 0x1347188d2d0042100c0c78fdb02f6364c734804906b2013c41584af1c1900ae0bd8d93009a38c46968e610806003c7348c6b06b2091c073811f1a72388401581cf085e020480882d4809b0134696817b1b2644b473481431cc2018c03d912d02f6364c734913b07d644f40e48e0c80f744b4066404da25a39a4696836d263a39846c98143009a018e7968e6c809b4db4248402b9b2634b4718802b1d5a3a1469c8755048e039c0e786c51c4206a40ce8e691bbe203c3178609232209c41358ab11b7206d2015cd2d03da38c2007c02100073ea4001800e8053028c05f400f8166446c35d8029007e003c09581830b0a03cc05789e2800702cc7d383af223602a4014803f02f608ac0938005019604c4039807b000613540c8817701a100a60598063009e401c06b80f713aa00a40e383af01ee02cc05483c102563e2401580af03a900a606b81c7075e02cc031804f1fb6445405490071aae0f04963804d0051035e0398fa7225a0014059817b09aa08ac09380cb026205dc03d8063009e3f6c88a80a9075e0f040c880d183fa074a05ac34702f502ce03081a90b2e03440958f570b0a00ac057d215258d02860309124810b18cc042407185b601c416a401d936e046c4fa82cb0039022e4e38931156a2afc2bd86b11d1203b43e787d50a8a1c3c39787ed0f0247ac0458a8b0142184430a843715bd02866e08ae081171ac41708617016a18ec33485c30aca1efc3e3813d0e1209640c982431e5d01d655e893104e2099c7b989c715160f1438f818714b901ae21e89f2800324ec0008b07002e04e40ae806b15fa028457280b3015e09bc5878ad701c601d423f80410a06053c581911b100e066203ac0af261e0ebc137806b15fa24ec35c80b308de028400b813902ba00bc4ee800116120d140458b0322362c2c403932514d63bf42848d7d063e01d47c682a4815f02cc23780af08fe2c2406b8fa707820ebc0458b0281af01ac57e8b0d005e277428f801701420abc29f82d71c3d02ce01789dd00d62bf40008b0722022c3428f843f273e14fc72f40af80820004583806b15fa2c3421f8615005e277428f80a115ca005c09c8b0f1d061aac1c1819681432a8c0578b0b127601ac57e8017027205740008b07273e446c7d3846f16060ebc053832d1f2e1b6436d877b0fb60e54340868701162c24085804104262c3a045c06b15fa0004583832d1276029c01789dd002e04e40ae8f970db21dec1ca868f0dba1dac07580a10116038c2138ad706be09bc28f8b0c815f02bc584806b15fa00bc4ee851d0b2e24ec00b813902ba000458380b304de4c3c587880715ae0f14396932501c628a453590ad037605cc078870d032902ce0358afd005e277428e859700022c1c586853f087e397a057c10300d62bf401789dd0b2e005c09c815d1276201c40f9325160629ac059814680d70004583806b161a02bc0208e83087a3532057c02f13ba3ea4585806b161a146c0008b070c2a201c587893b01be11fc24883af077a2c0c053857b01ae3a241ba87cb205602bc57240df961e2c2432b8017102600bc4ee8fa9161601ac586851b00022c1c30a8aa320ee2dfc6e0406b9f52201c5878b0b002e04e40ae8001160e24ec35c826f253e2b5c58182e101c61864053857b00d6224c58480eb01bd01ae00b806a805f00045838277161a24ec07786bb005e06a47ab8b0302022bf421f83b304d60a02080cfa901df03bc00b813881df2c2c587827700c22bf409480ef04ee2c340008b0707622c0c28c88f908ca1fa43f88a6b0e6e1f4483a8a29213a40348408ae4811f1aac32b84730cee1ffc3fc87ed00fe166431d406b80d60102000c08f04d60002047c9dd011e2bf400b80010c5609bc8fc8b0d0a3e215408086bb22364e7c0e68d49022641dc2ed921b1c3d0406000808f15462bf44ee826f161a147c8fc832b1276005c09c815d1196233c58581290d62089c9928b0314d642b40b98f69026a1c4c388870f0d1615dc2bc87430dc21fc43e7863b1b820d7405d930109a217a40448f32811f000449d833b23f22c0c195808f161a3ea40308b0b10c227740b691ea811f09bc000c01700022c2c04781a924e604aa000c597000221840948208800304e40008277011d00060808a6b1276165c403808f15ae2c3430b80011612212c0208e8300c22bf428c885108824b82000cad70c2e165c4038b0f020229ac2be82e10cae02d400085190aea059c1088afc82cf24ec0ae80aa8203023c0b38215002e04e449d810102ba2c0c0558b0a842b023c0ce90ac83330ac455141678d7600ba080c01716161b843ea808f03322c2408080b3160621840b3857b161a3afc0308afc8203051c10d810103b506660cc86d90f3e113c09c8b0f090e4ad424983c7190d066658586db0de21b643cf877b011e24ec4258b09002e04e40758127161e204c99d92b514520f1c219832b23d62c0c00290ad0332341a108c33b160503c60758ad705c224ec3cf808b08aa029c1ba91471605023e047812704f24c3c701861f01e220fa104c33b15f9023e020801704f24404035808f090d01ae35c929f1f52059c4ee8aa304de4404035813901aa08241f58dfd1a3a01cc6ac8487255e012422d802c841304e406a8d26840f1a2c2364197856a065a100c0051d9d060e0028fec805f00140c14027805e))) (q (q (ReplayFast.packedGroup 6 0x69438c83eb0056073c511834700ae008400380651e1200d403a82d702b2176203ac03d034a46b40d18057000e4c7438c869b26222a8455f809101020c5a01acf0907d60d1c08383a3006a227436986d71e161d7406d83150121015e0d1827504ce04b44fc40478056288c0ff403580ee4c52016c127039e00d4002817d01e6015c02380891cfe00b4464802104e2099c0f580d1068e06d403a87b71cf9011e079802d119243a401090eb0c6e011a044c02d01e62324874802100ae44b4875863704e22afc4fc80450091015e01a81cf00ad00d607980051a2d00b607981cf005a345c1f984df024500b60e7817d01e6073c00280731cfa00848758edf0c1246441f58cff005a078401a81470092083414a402d9dbe073c8c88cff0c123bfc73e802119760224016812526da104407b8e7e805b01cc0e782db04e2099c0168049186e03ba044ceff00e6073c083808905b609c4133802d129e01242b080ee81ef40bc6c540f3839e488a03acd7f03c23342037cb1f261e02bc0a1800f258e003c13b806f02f609d40028143261e1ae400b839b27260e746a280fd0209000e001807481e3000c58d40ef800627da076c003034d03ae0018a448077000c01d40e980060482073c003026500c6001803081cb000c62140e3800637e2070c0031fc5037e0018ec281af000c4e640d580063fba068c0031279033e001853e819b000c4be40cb800629fa060c003150502fe001892c816b000c56940b3800625a2058c00314cd02be00183c4815b000c53c40a380062af2046c003150901c60018a8080cb019498e8cbb19ba339467081431e59019666e8ce5080a04bc6708cd51e120bfc07083590ea61d643aa813f0f921b14668807119b6178467080490dbe331a01accdd271632ec01a913d19a2019466a80e10eba1c24418938b000a073c0ee9011002e0b62032c06519b6104c060830a80e333742f285c50c6e45c47778bbf19a20014034802119761ed40d08cc680cb01c476a800319ba0f1c896836d06c633840218cd700ca108c0c68b4a80e310540ec8cdc80d309340054067812a32ca032c1090b3a0082023c00316b500de0018005006e008402390cd056e01940d3910301320b6c66981af027101960018037000a008402390cd056e049c0388d171c363c3c10540478006001401b802104ea2d6c09386bf1e9e011c2f88139035e3392023c0030d7e3d3c0028037004209d45ad812704e237e40b08003129e04e40d785411e1e04ba01bc003000a008401b8a29008e069c88182bd05b6052c711800305de1d1435c82dd000a00845228a4901ca387c78781be808f29242f8800a806f29240018005004209d40d38f87148a17c40ba8e6b0a3609c46fc4033868e00cc001901909ea06a47ed81d08067002c05a8de91bda0d64765400b806602d40198047001e019c7118005014600847358d2f1c6600dc2638ce5015a078c08787571de60234005806500d237dc723855902d20622033c0670153001401040678162087c05482a30066011c719800f1cd6131c697819b1bee151c2ad8e33006e33949bd80af00ce3cac2828ef30cb2044487e8ee31f4502c60548df702a600cc0238e33001e39ac2638d2f006e383c00280210a8e02cc0e7802b19ca02bc0338f2b0a0a089477986ad0b32051408880b0816702a46fb8d2f000a00840238e33001e39ac263812719ca4dec057806704f63bcc08382d8815f38cc01b8ce51f32035474340a9a71e00ca040c7531dea0202019c0471c66003c0198005004236540548049015d02a60598d2f008e38cc01b800f1cd637f473180e10eb21e6c01984f50bc23d940548044816736540078e6b008e38cc8d3818f000a0084057c73d024e3392054ce3f03be396a023d12d1cd64c7427a8d95000a008473181271192339403d804306da011a03dc00506b602a2023d31d000a00841648e6b1cc6049c67280471b2a341427a807b235e1c0436285251fc23aac1358f4d050e008c0a34047a63a000c7358e63000a13d409388c9008e14641ad8353148a010c7f081fd22be3cd41ce84a703ad011e0018ce5119234bc6ca803509ea39ac0108dc70152010c1b68b1b078a146c1c781630dfe1b0c3af837d1c8e0c9c71f87bb2352011c557819d11c502a6001859d012a29140c780490037372c00d40a38056488a040c1a107be4e3c10291ff1bee17d46f34045808a13d4164827905f2056a031cdfd0081006e12f801a805707e408a802b00c605bc0bd806d256e0052031c1f50042045401583eb03ce07c40e7816f188a445c10784a501d2013420e841f000e39e48b2803706b203843a98ef500c6388c105813f1bfd018e0318df71c1e46c4723406386b20f92026d04f037206f4707402ba71601040b58dfc8043398400180211a5a0134718840300c600ac1a38e691a2202046c98e851a72091c07381cf1c42028c72c8741020e026480882d88147033c7a5801500da4042040c063005601841a3804d1c6234b49c58037080639a407087550d8a39b431b87b7235a1b7c7068af91bbd018e015805b00c20d1c0268e311a5a003c02480631b264e2c0d08e6d0f6e3832031ce31006e39842018e6901c21d643cd8347105638347b28a6d1c7a128c0318e6d0bc239647d6862f23b1018e01b840301c21d643cd8637089900ae73080030056) (ReplayFast.packedGroup 6 0xc400b810c8063063c084812702be006403c8017036200be02788e31ee500ae13a826700064754014ceff008900460148011001a00ac4cd800101de016c003805f01ea051c04f891f0d6a3e1481d80b8805700444fc8001001a00c448f89fb01de00bc0a680ef007a00ac09c403d875e12444fa80e108fe0cec03580408063004446d891f01de003400880010d6a4b043a686e10052266c01883af0f4500c6077800f1fd500be05286b5265500a60308a230061004635f849509264a7c1d7846f002e04e413a827113f227ec008891e801b00344df82710052003401789be805329f401e8003008e00344df892b005201845374047808e29ea014c14d076e00a201ec08d001a26fc01e826b016100f600689bf00c202fc0a680f1008e030430b803d002e29dc05992070e8e1f6c00185f10e56222c21f80711096032a023c00d04ee26fa01ecc7b002e02ca014c5190be200f2006c18f1256005c09c8149015a00344df82750d7e29ec0148a6f253e089c53a4029801a09d44df8347019e197c024400d802e02b44df892b008e00040a686b5076e147443a8a7d10f204e490382c10e921d343a38157194e1c3c37986e10fb6157c2ae86870af202ec0148083010e00344df8047068e033c0cf8a7a801b4404001846f001a19da023ca6f002e02b400089bf14fa04e490387490e1e003c02d804902e606147b4826f14f500f610380f88063038c010400d81a617ac0064025801e012200ec0ed0a36038a008c27101de099c00189d313de029c2bd8fb9009626dc1338271000603bc4e9861705c217c416381cf0022275c16589bf004a023c4fa8119003900963588d991f064472008d06713ad000e0518011154609d455f80251262000c1de803102922ad401e8227138d00c6018801115461afc7a78138806300c40204003806201040088aa3249600941d78011154609d40018abe807b00441388aa28063009401883bd0872028c0088aa304ea0fac30483af157e00b4010812704e2099c4e3851b158243dc2af8e6b19ca039c045403180222a8c1388011154609d455f80310882028c28c80cf1cbd00c60088aa304ea0fac3048b2d04e207ac06b8e6a804b00f4008c0a300622afc35a802500221ae4498929f117e2ad2018c0a31582011c01880170272009400889310582481c3a687470e961e043ed87d100822ae4442888908ea20640b8867b06763d6c55a86870ca61954029855f0106029c1c940478062028c56080250d66005c00882dd05da24c455c907702720cec4259029156a2aec3a2857b0cae11cc04e8ca70c6201fa018cac1002e04e400880a3004a185435982dd12620b04903874d0e8a1d2c44288890f021f440188491077a2ad4053857b08e2432c064807f0abe157404186530cae0e4a018c9310062028c903874d0eda1bcc44488850e8a0b0401283eb0c2a1acc0a682dd08de11fc0a08f5b1576157c0438657013a4ad4436807f0bce031c62591088063185400b8031016a0104066843d24f900d603080ee806324c437d87490fda00c40208615087a18f2018c9310df600940088acf087a23b401a40118022011c0378abe8023011c55f82ed1262004452e82ed000a005c01880a3004a010c0578139213a403454c81ab0cb20aa2018c2bd05b600c40d6809919d1011e49880a3029a01340288047155a005c4b992070e9a1b84055404780a20134051804705da24c400b805504d62544270405592620c3402b80550a3224c4012814d151a2244446897718f603ec16092070fae11b456185e70bda19b43a6855d0af2212c37b8f5b158e1b2c1be81c480af24c421f81b280ab24c4562897b05823b6a028c04d1262028c58f830d1595013656080a3009a2aac28c80171262028c0a6802502ae011c17689c7006203a484e90ad05ae026c100404d8582013400b8972809b24c405182ed0a32005c15e82af213a1b8c0b24047814624c40c7814d008e2afc06791b30e921c3c0cf404792621bec3a686e1004a1d143a587d10f461d1c3ed87370de61d24397870f0d6a05341768017261e4404137806f015e11bc52e888920ee2aac54581390b26050428e855f0aba4cac0ca846d00a604dc09d817302f21a2c33b81170386055412d402592620ebc012803d9ee62a8a01ac061139d00ae903874f05821ad416e84731872021404e402585362afc00b86b505da0ed41db83af15822aac55a813920ee0cec9038ab90e921d343a387ed0de61f6c012804100561244237847f016e109455d402b876e2aac14d8abf1582005c09c83b5156a0cec55c92070e921fb430a8745000a0b74010859d0b360372012c6150cf643dc21e859d0c710046551862f0022005c03780bd0271001e003817a802b1d643cd844c800f028449b8007263a018a003c025007a016c003827d1d1d001e01281e5002a40640308f49263a288c51c83eb00560d1c0618f09009a001c7e98e111c6638040f48054802b4c7443192b7004a00540e08236804b0fac015931d1446011c01292b7203246b40d181a10bb6129c6ce8015009203fc13d826f0042001c4fc806500ea38bc7cc8df2804b011c1f5802b039e4c7401e8a23068e46b40d28719094a015c010800700ca468401a807505be09ec16b80510c6e38ac0128df080eb00846f286371bee3e647194057808e4c748d684a5007a)) (q (ReplayFast.packedGroup 5 0xc2008c007002218bc0188143005e00d401c84030cf100460078277000e00dc018800106b23aac01a400d801e001c093899b001a080c17c82cb0006099c138827500b6060427a8eff0316012408d89f8801b001c0068347133600843178037005e00c42618143007200d42018015062d0036003801700c2000c093800d092a1a5c34a899b03fa357408e8029154100361de809b04f2266c6ae800d201e0b5c00888ab007a0122008c2050021000600081ca801b341c006403d840a0ba201dc0011e7100de0008d90806b00046c1403180023632017c00119f100ae0008d8e804b00046c04023800232ea00dc0011b0d00666c58001804a006c011912d00060064123810906da07cc00080348047009476a8022804b008c039802f004a006c00181050056091c695402f8036000c68e82471c2100ae00d8003020a091c68e83591a4d008e00d800302be0b2200dc1270036008c015802f068e0db4084912d000600040af80211d72010c04a82b3196500be00d8ed5004500ae0a181c88047000c0af84f50036008c093836d068e042489680030002057c0108ded00d2019c0214023824e006c01f81090006057c1919153006e129c6e58237004608ca00fc1091b9609c400b82d68037006c00f8347005a000c000815f216a387200dc01f068e00b400090b5024e057c001801f14460084267802d000200e40b187070eb600ac0398e2f1c561c0436286ff0e160d1c66a809500860d9c71285250c5e4764030801115f2081400d40138c121044009401f803e000c0af84f51c3a221c03981fb0049009e0028dcb1f564534011c26b1fb5007e00282a3005a000c000815f004200e426781630e0e1d6c00f802b0bae00ec3049239028e049c1f5815f0006001401084cf005a000401c81630e0e1d6c01585e50e021b147ca86ff0f1221246028e2b1a3a3354717807b004e010c71684111c52008c06392c71c4a03640788b1f0a4a108c31a808f079d00ae01c80331bd237f418b401f805a000c000815f04de03144ca801e804b00b400090b4803f01a401991cb03dd006e712817f1ba10006012812702be007c000802b0006063c983801b002e00a200dc005003500a6002820309ea0b5c455828d13fe0a7477f401f809e063c000827d0056057c5ba8017000608340a382d3036e01f2000c02b000200b4014812702be03940758003002e054465787490e1e00940b981950a1a0b6c00280211c22007c669402b831e057c017802b012d00be00782750006057c02482671bda3bfc8ea40298052063c01780788053063c896815f0062012481c8003031e44b40248143005100c60af81270212) (q (ReplayFast.packedGroup 3 0x14000800a800f09c4003400b8be2002c89280d5006d0036016800e800f001c00b8003001a1be4012400180020072007c00101d5003600082da801300045244005948e0006003800d0022000406780df006d0006003800f001a007c76a8037000a000400f8021098600bc01a803108060174004806d03b6030c3938188801301641388035001a0014017818f0022073c011820303fa009c0fb827d1fe6004c0ed4001803e00dc017800d039e005441484e50e4a0064018803b00560d6c0008043064e002400d80930045007e01b800d0006007c0058011230600c200fc0030066049c27a801f0591005601a803706b2) (ReplayFast.packedGroup 0 0x1005a0022000c02d0152003400880070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29430 : (runProg 6 (evenMask 217) (s29430,get4 s29430 0) p29430).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h68 h72 h76 h88 h90 h92 h102 h108 h112 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u75 := (R u92 (R u76 (R u68 Z599 68) 76) 92)
  have u74 := (R u92 (R u76 (R u68 Z605 68) 76) 92)
  have u80 := (R u92 (R u76 (R u68 Z608 68) 76) 92)
  have u15 := Z724
  have u79 := Z725
  have u28 := (R u92 Z1394 92)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s29430 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3877,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1127,(R Z5297 u126 126),Z1127,Z1127⟩,⟨Z2150,(R (R Z6358 u24 24) u88 88),Z2150,Z2150⟩,⟨Z2994,(R (R Z7491 u24 24) u88 88),Z2994,Z2994⟩⟩,⟨⟨Z247,(R Z4376 u90 90),Z247,Z247⟩,⟨Z1470,Z5500,Z1470,Z1470⟩,⟨(R u112 Z2378 112),Z6615,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u63 Z3234 63),(R Z7692 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4648 u126 126),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5716 u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2632 113),(R Z7044 u74 74),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3489⟩,⟨⟨Z943,Z5116,Z943,Z943⟩,⟨Z1897,(R Z6082 u108 108),Z1897,Z1897⟩,⟨(R u63 Z2826 63),(R (R Z7204 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4016 u38 38) u72 72) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1236,(R (R Z5354 u38 38) u102 102),Z1236,Z1236⟩,⟨Z2189,(R (R Z6387 u24 24) u88 88),Z2189,Z2189⟩,⟨(R u127 Z3051 127),(R (R Z7520 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4420 u90 90) u126 126),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1499,(R Z5532 u90 90),Z1499,Z1499⟩,⟨(R u49 Z2524 49),(R Z6675 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3257 127),Z7732,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z717,(R (R Z4785 u72 72) u90 90),Z717,Z717⟩,⟨(R Z1759 u102 102),Z5762,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2668,(R (R (R Z7087 u24 24) u74 74) u88 88),Z2668,Z2668⟩,Z3540⟩,⟨⟨(R u68 Z1006 68),(R (R Z5159 u38 38) u102 102),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2016,(R Z6130 u74 74),Z2016,Z2016⟩,⟨(R Z2882 u24 24),Z7224,(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4180,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1296,(R (R Z5383 u38 38) u102 102),Z1296,Z1296⟩,⟨Z2256,Z6438,Z2256,Z2256⟩,⟨Z3099,(R (R Z7539 u24 24) u88 88),Z3099,Z3099⟩⟩,⟨⟨(R (R Z379 u4 4) u24 24),Z4508,(R (R Z379 u4 4) u24 24),(R (R Z379 u4 4) u24 24)⟩,⟨Z1516,(R (R (R (R Z5558 u38 38) u90 90) u102 102) u126 126),Z1516,Z1516⟩,⟨Z2541,Z6914,Z2541,Z2541⟩,⟨Z3317,Z7842,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z741 15),(R Z4861 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1814,(R (R Z5797 u38 38) u102 102),Z1814,Z1814⟩,⟨Z2699,(R Z7118 u74 74),Z2699,Z2699⟩,Z3596⟩,⟨⟨Z1057,(R Z5223 u90 90),Z1057,Z1057⟩,⟨(R u112 Z2064 112),Z6175,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u49 Z2914 49),(R Z7286 u108 108),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3811⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),(R Z4252 u126 126),(R u76 (R u68 Z187 68) 76),(R u76 (R u68 Z187 68) 76)⟩,⟨(R u92 Z1371 92),(R Z5428 u90 90),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨Z2331,(R Z6551 u108 108),Z2331,Z2331⟩,⟨(R u127 Z3164 127),(R (R (R Z7559 u24 24) u88 88) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z485 u12 12),Z4564,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5624 u38 38) u102 102) u126 126),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2573 113),(R (R Z6956 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3397⟩,⟨⟨Z875,(R (R Z5079 u38 38) u102 102),Z875,Z875⟩,⟨Z1845,(R Z6030 u74 74),Z1845,Z1845⟩,⟨Z2768,(R (R Z7164 u74 74) u108 108),Z2768,Z2768⟩,Z3644⟩,⟨⟨Z1095,(R Z5267 u126 126),Z1095,Z1095⟩,⟨Z2130,Z6279,Z2130,Z2130⟩,⟨(R u113 Z2958 113),(R (R Z7319 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3882,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1153 u24 24),(R (R Z5318 u38 38) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2154,(R (R Z6363 u24 24) u88 88),Z2154,Z2154⟩,⟨(R (R Z3014 u90 90) u126 126),(R (R (R Z7496 u24 24) u88 88) u108 108),(R (R Z3014 u90 90) u126 126),(R (R Z3014 u90 90) u126 126)⟩⟩,⟨⟨Z261,(R (R (R Z4387 u38 38) u90 90) u102 102),Z261,Z261⟩,⟨Z1480,(R Z5510 u90 90),Z1480,Z1480⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6626,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3239 63),(R Z7700 u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z676,Z4668,Z676,Z676⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5720 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2636 113),(R Z7051 u74 74),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3496⟩,⟨⟨Z966,(R (R Z5129 u38 38) u102 102),Z966,Z966⟩,⟨(R Z1920 u102 102),Z6091,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2841 127),(R (R Z7208 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4038 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1259,(R (R Z5364 u38 38) u102 102),Z1259,Z1259⟩,⟨Z2197,(R (R Z6394 u24 24) u88 88),Z2197,Z2197⟩,⟨(R u127 Z3062 127),(R (R Z7525 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4450,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1503,(R (R Z5541 u90 90) u126 126),Z1503,Z1503⟩,⟨(R u113 Z2528 113),Z6691,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3264,Z7758,Z3264,Z3264⟩⟩,⟨⟨(R Z721 u80 80),(R Z4793 u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1763 u102 102),Z5771,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2673,(R (R (R Z7091 u24 24) u74 74) u88 88),Z2673,Z2673⟩,Z3563⟩,⟨⟨(R u92 (R u68 Z1016 68) 92),(R (R (R Z5164 u38 38) u102 102) u126 126),(R u92 (R u68 Z1016 68) 92),(R u92 (R u68 Z1016 68) 92)⟩,⟨(R Z2027 u111 111),(R Z6139 u74 74),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2888,Z7245,Z2888,Z2888⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4188 u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1306,(R (R (R Z5389 u38 38) u102 102) u126 126),Z1306,Z1306⟩,⟨(R Z2266 u12 12),Z6495,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u92 Z3110 92),(R (R Z7546 u24 24) u88 88),(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u1 Z426 1),Z4515,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1520,(R Z5563 u90 90),Z1520,Z1520⟩,⟨(R u49 Z2545 49),(R (R Z6932 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3325⟩,⟨⟨(R u15 Z760 15),(R (R (R Z4871 u38 38) u72 72) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1819,(R (R Z5802 u38 38) u102 102),Z1819,Z1819⟩,⟨(R u49 Z2719 49),(R Z7131 u74 74),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3616⟩,⟨⟨Z1072,(R Z5227 u90 90),Z1072,Z1072⟩,⟨Z2084,Z6195,Z2084,Z2084⟩,⟨(R u49 Z2926 49),(R (R Z7293 u24 24) u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4270,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u92 Z1427 92),Z5447,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R Z2344 u111 111),Z6563,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3182,(R (R Z7564 u24 24) u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4596 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5660,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2577 113),Z6990,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3417⟩,⟨⟨(R Z911 u90 90),Z5099,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u68 Z1854 68),Z6042,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2792,(R Z7171 u74 74),Z2792,Z2792⟩,Z3651⟩,⟨⟨Z1109,Z5274,Z1109,Z1109⟩,⟨Z2135,Z6298,Z2135,Z2135⟩,⟨Z2969,(R (R Z7400 u24 24) u88 88),Z2969,Z2969⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3982 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1171,(R Z5330 u90 90),Z1171,Z1171⟩,⟨Z2168,(R (R Z6371 u24 24) u88 88),Z2168,Z2168⟩,⟨Z3018,(R (R Z7512 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z290,(R Z4391 u90 90),Z290,Z290⟩,⟨Z1490,(R Z5518 u90 90),Z1490,Z1490⟩,⟨(R u112 (R (R (R Z2502 u80 80) u108 108) u111 111) 112),Z6643,(R u112 (R (R (R Z2502 u80 80) u108 108) u111 111) 112),(R u112 (R (R (R Z2502 u80 80) u108 108) u111 111) 112)⟩,⟨(R u63 Z3247 63),(R Z7718 u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z689,(R Z4692 u126 126),Z689,Z689⟩,⟨(R Z1733 u38 38),(R Z5737 u126 126),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2655,(R (R Z7063 u74 74) u108 108),Z2655,Z2655⟩,Z3512⟩,⟨⟨Z974,(R (R Z5139 u38 38) u102 102),Z974,Z974⟩,⟨Z1978,(R Z6103 u74 74),Z1978,Z1978⟩,⟨(R u127 Z2850 127),(R (R Z7212 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4124,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1282 u90 90),(R (R Z5373 u38 38) u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2236 u108 108) u111 111),Z6406,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3073,(R (R Z7529 u24 24) u88 88),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z344 79),Z4470,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1507,(R Z5548 u90 90),Z1507,Z1507⟩,⟨(R u113 Z2532 113),(R Z6884 u74 74),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3269 63),Z7766,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R (R Z4817 u38 38) u72 72) u90 90) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1787,(R Z5788 u126 126),Z1787,Z1787⟩,⟨Z2685,(R Z7096 u74 74),Z2685,Z2685⟩,Z3577⟩,⟨⟨Z1032,Z5196,Z1032,Z1032⟩,⟨Z2036,(R (R Z6151 u74 74) u108 108),Z2036,Z2036⟩,⟨Z2902,Z7254,Z2902,Z2902⟩,Z3763⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4218 u38 38) u102 102),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1311 u28 28),Z5405,(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2300,Z6527,Z2300,Z2300⟩,⟨Z3124,(R (R Z7550 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R (R Z4520 u38 38) u102 102),(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨Z1540,(R Z5572 u90 90),Z1540,Z1540⟩,⟨(R u49 Z2549 49),(R (R Z6946 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3375⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5059 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1824,(R (R Z5808 u38 38) u102 102),Z1824,Z1824⟩,⟨(R u113 Z2733 113),(R Z7136 u74 74),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3620⟩,⟨⟨Z1081,Z5237,Z1081,Z1081⟩,⟨Z2107,Z6211,Z2107,Z2107⟩,⟨(R u113 Z2940 113),(R (R Z7310 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4294,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u92 (R u76 Z1437 76) 92),Z5465,(R u92 (R u76 Z1437 76) 92),(R u92 (R u76 Z1437 76) 92)⟩,⟨Z2354,Z6579,Z2354,Z2354⟩,⟨Z3197,Z7587,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4610 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1628 u24 24) u28 28),(R (R Z5673 u38 38) u102 102),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u49 Z2597 49),(R Z7028 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3452⟩,⟨⟨(R Z915 u90 90),(R Z5104 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u68 Z1863 68),Z6050,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R Z2803 u102 102) u126 126),Z7187,(R (R Z2803 u102 102) u126 126),(R (R Z2803 u102 102) u126 126)⟩,Z3663⟩,⟨⟨Z1119,(R (R Z5278 u38 38) u102 102),Z1119,Z1119⟩,⟨Z2140,Z6326,Z2140,Z2140⟩,⟨Z2978,(R (R (R Z7406 u24 24) u88 88) u108 108),Z2978,Z2978⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4002 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1179 u88 88),(R (R Z5339 u90 90) u126 126),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2184 u74 74) u108 108),(R (R Z6379 u24 24) u88 88),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨(R u63 Z3037 63),(R (R Z7516 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z4402 u90 90),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1494,(R (R (R Z5523 u38 38) u90 90) u102 102),Z1494,Z1494⟩,⟨(R u49 Z2511 49),Z6659,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3252 127),(R Z7726 u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z695,(R (R Z4754 u72 72) u90 90),Z695,Z695⟩,⟨(R Z1737 u38 38),(R (R Z5756 u38 38) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2664,(R (R (R Z7082 u24 24) u74 74) u88 88),Z2664,Z2664⟩,Z3521⟩,⟨⟨(R u92 Z998 92),(R (R Z5148 u38 38) u102 102),(R u92 Z998 92),(R u92 Z998 92)⟩,⟨Z2007,(R (R (R Z6115 u24 24) u74 74) u88 88),Z2007,Z2007⟩,⟨Z2860,Z7217,Z2860,Z2860⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4138,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1287,Z5379,Z1287,Z1287⟩,⟨(R (R Z2241 u75 75) u111 111),Z6426,(R (R Z2241 u75 75) u111 111),(R (R Z2241 u75 75) u111 111)⟩,⟨Z3092,(R (R (R Z7534 u24 24) u88 88) u108 108),Z3092,Z3092⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),Z4488,(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨Z1512,(R (R (R Z5553 u38 38) u90 90) u102 102),Z1512,Z1512⟩,⟨(R u113 Z2536 113),Z6902,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z7834 u108 108),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z4825 u72 72) u90 90) u126 126),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1796,(R (R Z5793 u38 38) u102 102),Z1796,Z1796⟩,⟨Z2695,(R (R Z7102 u74 74) u108 108),Z2695,Z2695⟩,Z3591⟩,⟨⟨Z1048,Z5205,Z1048,Z1048⟩,⟨(R (R Z2051 u38 38) u48 48),(R Z6159 u74 74),(R (R Z2051 u38 38) u48 48),(R (R Z2051 u38 38) u48 48)⟩,⟨(R Z2909 u88 88),Z7264,(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3793⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z4242,(R u76 (R u68 Z175 68) 76),(R u76 (R u68 Z175 68) 76)⟩,⟨(R Z1363 u28 28),(R Z5420 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2327,Z6539,Z2327,Z2327⟩,⟨(R u63 Z3128 63),(R (R Z7555 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4550 u126 126),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R (R Z1551 u90 90) u126 126),(R Z5607 u126 126),(R (R Z1551 u90 90) u126 126),(R (R Z1551 u90 90) u126 126)⟩,⟨(R u113 Z2569 113),(R (R Z6952 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3392⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5072 u126 126),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1832,(R (R (R Z5815 u38 38) u102 102) u126 126),Z1832,Z1832⟩,⟨(R u113 Z2745 113),(R Z7157 u74 74),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3637⟩,⟨⟨Z1085,Z5251,Z1085,Z1085⟩,⟨Z2113,Z6227,Z2113,Z2113⟩,⟨(R u113 Z2952 113),(R (R (R Z7315 u24 24) u88 88) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4335 u38 38) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u92 (R Z1442 u90 90) 92),(R (R Z5478 u38 38) u102 102),(R u92 (R Z1442 u90 90) 92),(R u92 (R Z1442 u90 90) 92)⟩,⟨(R (R Z2370 u38 38) u48 48),Z6595,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3201,(R Z7626 u108 108),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4620 u38 38) u102 102) u126 126),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u92 Z1645 92),(R Z5692 u126 126),(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u113 Z2621 113),(R (R (R Z7039 u24 24) u74 74) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3462⟩,⟨⟨Z926,(R Z5108 u90 90),Z926,Z926⟩,⟨(R Z1892 u38 38),Z6067,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2811 63),Z7199,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3670⟩,⟨⟨(R Z1123 u88 88),(R (R Z5283 u38 38) u102 102),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2146,Z6343,Z2146,Z2146⟩,⟨Z2988,Z7422,Z2988,Z2988⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3879,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1128 u88 88),(R Z5312 u126 126),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2151,(R (R Z6359 u24 24) u88 88),Z2151,Z2151⟩,⟨Z3005,(R (R Z7492 u24 24) u88 88),Z3005,Z3005⟩⟩,⟨⟨Z249,(R Z4378 u90 90),Z249,Z249⟩,⟨Z1471,Z5506,Z1471,Z1471⟩,⟨Z2381,Z6619,Z2381,Z2381⟩,⟨(R u63 Z3235 63),Z7694,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4652,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5717 u38 38) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2633 113),(R Z7046 u74 74),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3491⟩,⟨⟨Z961,(R (R Z5118 u38 38) u102 102),Z961,Z961⟩,⟨Z1911,(R Z6083 u108 108),Z1911,Z1911⟩,⟨(R u127 Z2834 127),(R (R Z7205 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4018 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1241,Z5356,Z1241,Z1241⟩,⟨Z2191,(R (R Z6389 u24 24) u88 88),Z2191,Z2191⟩,⟨(R u127 Z3056 127),(R (R Z7521 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4422,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1500,(R (R (R Z5533 u38 38) u90 90) u102 102),Z1500,Z1500⟩,⟨(R u113 Z2525 113),(R Z6679 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3259 127),(R Z7743 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R Z4788 u72 72),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R Z1760 u102 102),Z5766,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2670,(R (R (R Z7088 u24 24) u74 74) u88 88),Z2670,Z2670⟩,Z3543⟩,⟨⟨(R u92 (R u68 Z1010 68) 92),(R (R Z5160 u38 38) u102 102),(R u92 (R u68 Z1010 68) 92),(R u92 (R u68 Z1010 68) 92)⟩,⟨Z2022,(R Z6131 u74 74),Z2022,Z2022⟩,⟨(R Z2883 u24 24),Z7225,(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4182,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1297,(R (R Z5384 u38 38) u102 102),Z1297,Z1297⟩,⟨(R Z2263 u48 48),Z6442,(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨(R u92 Z3101 92),(R (R (R Z7541 u24 24) u88 88) u108 108),(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨Z406,(R Z4510 u126 126),Z406,Z406⟩,⟨Z1517,(R Z5559 u90 90),Z1517,Z1517⟩,⟨(R u49 Z2542 49),Z6915,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3318,(R Z7848 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4867 u72 72) u126 126),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1815,(R (R Z5799 u38 38) u102 102),Z1815,Z1815⟩,⟨Z2700,(R (R Z7123 u74 74) u108 108),Z2700,Z2700⟩,Z3613⟩,⟨⟨Z1064,(R Z5224 u90 90),Z1064,Z1064⟩,⟨(R u112 Z2073 112),(R (R Z6178 u24 24) u88 88),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u49 Z2917 49),Z7290,(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3813⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),(R Z4258 u90 90),(R (R u68 Z190 68) u72 72),(R (R u68 Z190 68) u72 72)⟩,⟨(R u92 Z1376 92),(R (R Z5430 u90 90) u126 126),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2339,Z6555,Z2339,Z2339⟩,⟨(R u127 Z3165 127),(R (R (R Z7560 u24 24) u88 88) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4584,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5653,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2574 113),(R (R Z6957 u24 24) u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3399⟩,⟨⟨Z887,(R Z5087 u126 126),Z887,Z887⟩,⟨(R u68 Z1848 68),(R Z6031 u74 74),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2776 u38 38),(R (R Z7165 u74 74) u108 108),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3645⟩,⟨⟨Z1096,(R (R Z5268 u38 38) u102 102),Z1096,Z1096⟩,⟨Z2131,Z6287,Z2131,Z2131⟩,⟨Z2961,Z7321,Z2961,Z2961⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3884,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1154 u24 24),(R Z5327 u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2155,(R (R Z6366 u24 24) u88 88),Z2155,Z2155⟩,⟨(R Z3015 u90 90),(R (R Z7498 u24 24) u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R Z270 u38 38),(R (R (R Z4388 u38 38) u90 90) u102 102),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1481,(R (R (R Z5512 u38 38) u90 90) u102 102),Z1481,Z1481⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6631,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3241 63),Z7702,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z682,(R Z4672 u126 126),Z682,Z682⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5722 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2645,(R Z7052 u74 74),Z2645,Z2645⟩,Z3498⟩,⟨⟨Z967,Z5135,Z967,Z967⟩,⟨(R Z1922 u102 102),Z6094,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2846 127),(R (R Z7209 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4042 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1260,Z5366,Z1260,Z1260⟩,⟨Z2199,(R (R Z6395 u24 24) u88 88),Z2199,Z2199⟩,⟨(R u127 Z3063 127),(R (R (R Z7526 u24 24) u88 88) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4458,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1504,(R (R (R Z5542 u38 38) u90 90) u102 102),Z1504,Z1504⟩,⟨(R u113 Z2529 113),Z6695,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3265 63),(R Z7761 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R (R (R Z4804 u38 38) u72 72) u102 102),(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1765,Z5772,Z1765,Z1765⟩,⟨Z2678,(R (R (R Z7092 u24 24) u74 74) u88 88),Z2678,Z2678⟩,Z3572⟩,⟨⟨Z1023,(R Z5177 u126 126),Z1023,Z1023⟩,⟨(R Z2028 u111 111),(R Z6143 u74 74),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2891,Z7246,Z2891,Z2891⟩,Z3747⟩⟩,⟨⟨⟨(R Z113 u4 4),Z4190,(R Z113 u4 4),(R Z113 u4 4)⟩,⟨Z1307,Z5400,Z1307,Z1307⟩,⟨(R (R Z2267 u12 12) u48 48),Z6507,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨(R u92 Z3112 92),(R (R (R Z7547 u24 24) u88 88) u108 108),(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4517 u38 38) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1528,(R (R Z5565 u90 90) u126 126),Z1528,Z1528⟩,⟨(R u49 Z2546 49),Z6935,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3326⟩,⟨⟨(R u15 Z761 15),(R (R (R Z4873 u38 38) u72 72) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1820,(R (R Z5804 u38 38) u102 102),Z1820,Z1820⟩,⟨(R u113 Z2727 113),(R (R Z7132 u74 74) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3617⟩,⟨⟨Z1074,(R Z5228 u90 90),Z1074,Z1074⟩,⟨Z2095,Z6199,Z2095,Z2095⟩,⟨(R u49 Z2930 49),Z7296,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4278 u38 38) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u92 (R u76 Z1428 76) 92),(R (R Z5455 u38 38) u102 102),(R u92 (R u76 Z1428 76) 92),(R u92 (R u76 Z1428 76) 92)⟩,⟨(R Z2345 u111 111),Z6566,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3184,(R (R Z7565 u24 24) u88 88),Z3184,Z3184⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4600 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5662 u126 126),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2593,Z6991,Z2593,Z2593⟩,Z3418⟩,⟨⟨(R Z912 u90 90),(R Z5101 u126 126),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z1856,Z6043,Z1856,Z1856⟩,⟨(R (R Z2800 u102 102) u126 126),(R (R Z7174 u24 24) u88 88),(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,Z3654⟩,⟨⟨Z1110,Z5275,Z1110,Z1110⟩,⟨Z2136,Z6310,Z2136,Z2136⟩,⟨Z2972,(R (R Z7401 u24 24) u88 88),Z2972,Z2972⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3986 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1174,(R (R (R Z5331 u38 38) u90 90) u102 102),Z1174,Z1174⟩,⟨Z2170,(R (R Z6374 u24 24) u88 88),Z2170,Z2170⟩,⟨(R u63 Z3019 63),(R (R Z7513 u24 24) u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4392 u90 90),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1491,(R (R Z5520 u90 90) u126 126),Z1491,Z1491⟩,⟨(R u112 (R (R (R Z2503 u80 80) u108 108) u111 111) 112),Z6647,(R u112 (R (R (R Z2503 u80 80) u108 108) u111 111) 112),(R u112 (R (R (R Z2503 u80 80) u108 108) u111 111) 112)⟩,⟨(R u127 Z3248 127),Z7720,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z690,Z4704,Z690,Z690⟩,⟨(R Z1734 u38 38),(R (R Z5753 u38 38) u102 102),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2656,(R (R (R Z7068 u24 24) u74 74) u88 88),Z2656,Z2656⟩,Z3514⟩,⟨⟨(R (R Z992 u24 24) u28 28),Z5141,(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨Z2001,(R Z6110 u74 74),Z2001,Z2001⟩,⟨(R u127 Z2852 127),(R (R Z7213 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4126,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1283 u90 90),Z5374,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R (R Z2237 u75 75) u108 108) u111 111),Z6410,(R (R (R Z2237 u75 75) u108 108) u111 111),(R (R (R Z2237 u75 75) u108 108) u111 111)⟩,⟨Z3074,(R (R Z7530 u24 24) u88 88),Z3074,Z3074⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4478 u38 38) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1509,(R (R Z5550 u90 90) u126 126),Z1509,Z1509⟩,⟨(R u113 Z2533 113),(R (R (R Z6887 u24 24) u74 74) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3271 63),Z7767,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4818 u72 72) u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1788,(R (R Z5789 u38 38) u102 102),Z1788,Z1788⟩,⟨Z2690,(R Z7097 u74 74),Z2690,Z2690⟩,Z3578⟩,⟨⟨Z1037,Z5197,Z1037,Z1037⟩,⟨Z2037,(R Z6154 u74 74),Z2037,Z2037⟩,⟨Z2906,Z7255,Z2906,Z2906⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4220 u38 38) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1341,(R Z5407 u126 126),Z1341,Z1341⟩,⟨Z2318,Z6530,Z2318,Z2318⟩,⟨(R u63 Z3125 63),(R (R Z7551 u24 24) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z465,Z4542,Z465,Z465⟩,⟨(R Z1547 u90 90),(R (R Z5585 u90 90) u126 126),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2550 49),(R (R Z6948 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3376⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5062,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1826,(R (R Z5809 u38 38) u102 102),Z1826,Z1826⟩,⟨(R u113 Z2739 113),(R (R Z7140 u74 74) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3632⟩,⟨⟨Z1082,(R (R Z5238 u38 38) u102 102),Z1082,Z1082⟩,⟨Z2108,(R Z6215 u108 108),Z2108,Z2108⟩,⟨(R u113 Z2943 113),(R (R Z7311 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4310 u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u92 Z1438 92),Z5466,(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨Z2358,(R Z6583 u108 108),Z2358,Z2358⟩,⟨Z3198,Z7596,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4612 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1629 u28 28),(R (R Z5675 u38 38) u102 102),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u49 Z2598 49),Z7034,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3456⟩,⟨⟨Z917,(R Z5105 u90 90),Z917,Z917⟩,⟨(R Z1865 u108 108),Z6058,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2804 u102 102) u126 126),(R (R Z7188 u24 24) u88 88),(R (R Z2804 u102 102) u126 126),(R (R Z2804 u102 102) u126 126)⟩,Z3665⟩,⟨⟨Z1120,(R (R Z5279 u38 38) u102 102),Z1120,Z1120⟩,⟨Z2141,(R Z6330 u108 108),Z2141,Z2141⟩,⟨Z2981,(R (R Z7408 u24 24) u88 88),Z2981,Z2981⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4006 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1180 u88 88),Z5342,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z2185 u74 74) u108 108),(R (R (R Z6382 u24 24) u88 88) u108 108),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨(R u127 Z3045 127),(R (R (R Z7517 u24 24) u88 88) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4410 u90 90),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1495,(R Z5525 u90 90),Z1495,Z1495⟩,⟨(R u49 Z2514 49),Z6663,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3253 127),Z7727,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z705,(R (R (R Z4759 u38 38) u72 72) u102 102),Z705,Z705⟩,⟨Z1752,(R (R Z5758 u38 38) u102 102),Z1752,Z1752⟩,⟨Z2665,(R (R (R Z7084 u24 24) u74 74) u88 88),Z2665,Z2665⟩,Z3524⟩,⟨⟨(R u68 Z999 68),(R Z5156 u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2009,(R Z6118 u74 74),Z2009,Z2009⟩,⟨Z2862,Z7218,Z2862,Z2862⟩,Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4146,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1293,Z5380,Z1293,Z1293⟩,⟨Z2244,(R Z6430 u108 108),Z2244,Z2244⟩,⟨(R Z3093 u28 28),(R (R Z7536 u24 24) u88 88),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R (R Z376 u4 4) u24 24),Z4492,(R (R Z376 u4 4) u24 24),(R (R Z376 u4 4) u24 24)⟩,⟨Z1513,(R (R (R Z5554 u38 38) u90 90) u102 102),Z1513,Z1513⟩,⟨(R u113 Z2537 113),(R (R Z6903 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z7835 u108 108),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4850 u38 38) u72 72) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1808,(R (R Z5794 u38 38) u102 102),Z1808,Z1808⟩,⟨Z2696,(R Z7104 u74 74),Z2696,Z2696⟩,Z3593⟩,⟨⟨Z1051,Z5206,Z1051,Z1051⟩,⟨(R (R Z2052 u38 38) u48 48),(R Z6162 u74 74),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R Z2910 u88 88),Z7277,(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3794⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),Z4244,(R u76 (R u68 Z176 68) 76),(R u76 (R u68 Z176 68) 76)⟩,⟨(R Z1364 u28 28),(R Z5421 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2328,Z6543,Z2328,Z2328⟩,⟨(R u63 Z3140 63),(R (R Z7556 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z4554 u38 38) u102 102),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R (R Z1552 u90 90) u126 126),(R (R Z5608 u38 38) u102 102),(R (R Z1552 u90 90) u126 126),(R (R Z1552 u90 90) u126 126)⟩,⟨(R u113 Z2570 113),(R (R Z6953 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3393⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5074 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1835,(R (R (R Z5816 u38 38) u102 102) u126 126),Z1835,Z1835⟩,⟨Z2753,(R (R Z7158 u74 74) u108 108),Z2753,Z2753⟩,Z3639⟩,⟨⟨Z1086,Z5258,Z1086,Z1086⟩,⟨Z2116,(R (R Z6238 u24 24) u88 88),Z2116,Z2116⟩,⟨(R u113 Z2953 113),(R (R Z7316 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4336 u38 38) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1447,(R (R Z5479 u38 38) u102 102),Z1447,Z1447⟩,⟨(R Z2371 u48 48),Z6603,(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨Z3202,Z7631,Z3202,Z3202⟩⟩,⟨⟨(R u79 Z656 79),Z4624,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5700,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2622 113),(R Z7040 u74 74),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3465⟩,⟨⟨Z934,(R Z5109 u90 90),Z934,Z934⟩,⟨(R Z1893 u38 38),Z6071,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2814 63),Z7200,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3680⟩,⟨⟨(R Z1124 u88 88),(R (R (R Z5284 u38 38) u102 102) u126 126),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2147,Z6346,Z2147,Z2147⟩,⟨Z2989,Z7442,Z2989,Z2989⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1129,(R Z5313 u90 90),Z1129,Z1129⟩,⟨Z2152,(R (R Z6361 u24 24) u88 88),Z2152,Z2152⟩,⟨(R Z3012 u126 126),(R (R Z7494 u24 24) u88 88),(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨Z250,(R (R (R Z4385 u38 38) u90 90) u102 102),Z250,Z250⟩,⟨Z1478,(R Z5507 u126 126),Z1478,Z1478⟩,⟨(R u112 Z2387 112),Z6622,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u63 Z3237 63),Z7696,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z669,Z4656,Z669,Z669⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5718 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2634 113),(R (R Z7048 u74 74) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3493⟩,⟨⟨Z964,(R Z5126 u126 126),Z964,Z964⟩,⟨(R Z1918 u102 102),Z6086,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2837 127),(R (R Z7206 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4024 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1242,(R Z5362 u126 126),Z1242,Z1242⟩,⟨Z2192,(R (R Z6390 u24 24) u88 88),Z2192,Z2192⟩,⟨(R u127 Z3057 127),(R (R Z7522 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4426,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1501,(R Z5535 u90 90),Z1501,Z1501⟩,⟨(R u113 Z2526 113),(R Z6683 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3261 127),(R Z7754 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R Z4789 u72 72),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R Z1761 u102 102),Z5768,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2671,(R (R (R Z7089 u24 24) u74 74) u88 88),Z2671,Z2671⟩,Z3553⟩,⟨⟨(R u92 Z1011 92),(R (R Z5162 u38 38) u102 102),(R u92 Z1011 92),(R u92 Z1011 92)⟩,⟨(R Z2024 u111 111),(R Z6135 u74 74),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R Z2884 u24 24),Z7226,(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4184,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1298,(R (R Z5387 u38 38) u102 102),Z1298,Z1298⟩,⟨(R (R Z2264 u12 12) u48 48),Z6443,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨(R u92 Z3106 92),(R (R Z7543 u24 24) u88 88),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4512 u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1518,(R Z5560 u90 90),Z1518,Z1518⟩,⟨(R u49 Z2543 49),Z6916,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3320,Z7850,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4869 u38 38) u72 72) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1817,(R (R Z5800 u38 38) u102 102),Z1817,Z1817⟩,⟨(R u49 Z2706 49),(R Z7125 u74 74),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3614⟩,⟨⟨Z1070,(R Z5225 u90 90),Z1070,Z1070⟩,⟨(R (R Z2079 u72 72) u102 102),(R (R Z6179 u24 24) u88 88),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R u49 Z2920 49),Z7291,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3814⟩⟩,⟨⟨⟨Z194,Z4262,Z194,Z194⟩,⟨(R Z1393 u75 75),Z5436,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R Z2342 u111 111),Z6559,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 Z3166 127),(R (R Z7561 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z618,(R (R Z4590 u38 38) u102 102),Z618,Z618⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5654 u38 38) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2575 113),(R (R Z6958 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3412⟩,⟨⟨Z888,(R Z5088 u90 90),Z888,Z888⟩,⟨Z1850,Z6035,Z1850,Z1850⟩,⟨(R Z2778 u38 38),(R (R Z7166 u74 74) u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3647⟩,⟨⟨Z1107,Z5269,Z1107,Z1107⟩,⟨Z2133,(R (R Z6294 u24 24) u88 88),Z2133,Z2133⟩,⟨Z2965,Z7331,Z2965,Z2965⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3885,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1167,(R Z5328 u90 90),Z1167,Z1167⟩,⟨Z2156,(R (R Z6367 u24 24) u88 88),Z2156,Z2156⟩,⟨(R (R Z3016 u90 90) u126 126),(R (R Z7499 u24 24) u88 88),(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4389 u90 90),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1482,(R Z5513 u90 90),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6635 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3244 63),Z7711,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z683,Z4676,Z683,Z683⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5723 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2647,(R (R (R Z7054 u24 24) u74 74) u88 88),Z2647,Z2647⟩,Z3508⟩,⟨⟨Z969,(R Z5137 u126 126),Z969,Z969⟩,⟨Z1923,Z6095,Z1923,Z1923⟩,⟨(R u127 Z2847 127),(R (R (R Z7210 u24 24) u88 88) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3703⟩⟩,⟨⟨⟨Z35,(R (R Z4046 u72 72) u126 126),Z35,Z35⟩,⟨Z1273,Z5367,Z1273,Z1273⟩,⟨Z2214,(R (R Z6398 u24 24) u88 88),Z2214,Z2214⟩,⟨Z3068,(R (R Z7527 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z341 79),Z4462,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1505,(R Z5543 u90 90),Z1505,Z1505⟩,⟨(R u113 Z2530 113),Z6703,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3266 63),(R Z7762 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4810 u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1770,(R Z5773 u126 126),Z1770,Z1770⟩,⟨Z2679,(R (R (R Z7093 u24 24) u74 74) u88 88),Z2679,Z2679⟩,Z3574⟩,⟨⟨Z1025,(R Z5194 u90 90),Z1025,Z1025⟩,⟨(R Z2029 u111 111),(R Z6147 u74 74),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2897,Z7247,Z2897,Z2897⟩,Z3749⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4210,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1308,Z5401,Z1308,Z1308⟩,⟨(R (R Z2268 u12 12) u48 48),Z6519,(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,⟨(R u92 Z3115 92),(R (R Z7548 u24 24) u88 88),(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4518 u38 38) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1529,(R Z5569 u90 90),Z1529,Z1529⟩,⟨(R u49 Z2547 49),Z6943,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3345⟩,⟨⟨(R u15 Z766 15),(R (R (R Z4874 u38 38) u72 72) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1821,(R (R Z5805 u38 38) u102 102),Z1821,Z1821⟩,⟨(R u113 Z2731 113),(R Z7134 u74 74),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3618⟩,⟨⟨Z1075,(R Z5232 u90 90),Z1075,Z1075⟩,⟨Z2104,Z6203,Z2104,Z2104⟩,⟨(R u49 Z2932 49),(R (R Z7307 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4280 u38 38) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u92 Z1429 92),(R Z5463 u126 126),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R Z2347 u111 111),Z6571,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3194,(R (R Z7566 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4602 u38 38) u102 102),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1606,(R (R Z5663 u38 38) u102 102),Z1606,Z1606⟩,⟨(R u49 Z2595 49),(R Z6996 u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3420⟩,⟨⟨Z913,(R Z5102 u90 90),Z913,Z913⟩,⟨(R u68 Z1857 68),(R (R Z6046 u24 24) u88 88),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2801 u126 126),Z7175,(R Z2801 u126 126),(R Z2801 u126 126)⟩,Z3658⟩,⟨⟨Z1111,(R Z5276 u126 126),Z1111,Z1111⟩,⟨Z2138,Z6311,Z2138,Z2138⟩,⟨Z2976,(R (R Z7403 u24 24) u88 88),Z2976,Z2976⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3994 u72 72) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1176 u88 88),(R Z5332 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2179,(R (R Z6375 u24 24) u88 88),Z2179,Z2179⟩,⟨(R u63 Z3024 63),(R (R Z7514 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4396 u90 90),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1492,(R Z5521 u90 90),Z1492,Z1492⟩,⟨(R u112 (R (R (R Z2505 u80 80) u108 108) u111 111) 112),(R Z6654 u108 108),(R u112 (R (R (R Z2505 u80 80) u108 108) u111 111) 112),(R u112 (R (R (R Z2505 u80 80) u108 108) u111 111) 112)⟩,⟨(R u127 Z3249 127),Z7722,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z691,(R Z4730 u126 126),Z691,Z691⟩,⟨(R Z1735 u38 38),(R (R Z5754 u38 38) u102 102),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2657,(R Z7069 u74 74),Z2657,Z2657⟩,Z3515⟩,⟨⟨(R (R (R Z995 u4 4) u24 24) u28 28),Z5145,(R (R (R Z995 u4 4) u24 24) u28 28),(R (R (R Z995 u4 4) u24 24) u28 28)⟩,⟨Z2002,(R Z6111 u74 74),Z2002,Z2002⟩,⟨Z2855,(R (R Z7214 u24 24) u88 88),Z2855,Z2855⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4134 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1285 u90 90),Z5375,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R (R Z2238 u75 75) u108 108) u111 111),Z6418,(R (R (R Z2238 u75 75) u108 108) u111 111),(R (R (R Z2238 u75 75) u108 108) u111 111)⟩,⟨Z3079,(R (R Z7532 u24 24) u88 88),Z3079,Z3079⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z4480 u38 38) u102 102),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1510,(R (R (R Z5551 u38 38) u90 90) u102 102),Z1510,Z1510⟩,⟨(R u113 Z2534 113),(R Z6891 u74 74),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3273 63),Z7768,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4819 u72 72) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1789,(R (R Z5790 u38 38) u102 102),Z1789,Z1789⟩,⟨Z2691,(R Z7098 u74 74),Z2691,Z2691⟩,Z3579⟩,⟨⟨Z1038,Z5198,Z1038,Z1038⟩,⟨Z2040,(R Z6155 u74 74),Z2040,Z2040⟩,⟨(R Z2907 u88 88),Z7256,(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4228,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1356,Z5415,Z1356,Z1356⟩,⟨Z2319,Z6535,Z2319,Z2319⟩,⟨(R u63 Z3126 63),(R (R (R Z7552 u24 24) u88 88) u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z478,Z4543,Z478,Z478⟩,⟨(R (R Z1548 u90 90) u126 126),Z5591,(R (R Z1548 u90 90) u126 126),(R (R Z1548 u90 90) u126 126)⟩,⟨(R u49 Z2551 49),(R (R Z6949 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3378⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5063,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1829,(R (R (R Z5810 u38 38) u102 102) u126 126),Z1829,Z1829⟩,⟨(R u113 Z2743 113),(R Z7144 u74 74),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3633⟩,⟨⟨Z1083,Z5248,Z1083,Z1083⟩,⟨Z2110,Z6219,Z2110,Z2110⟩,⟨(R u113 Z2946 113),(R (R Z7313 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4333 u38 38) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u92 (R u76 Z1439 76) 92),(R (R Z5473 u38 38) u102 102),(R u92 (R u76 Z1439 76) 92),(R u92 (R u76 Z1439 76) 92)⟩,⟨Z2367,Z6587,Z2367,Z2367⟩,⟨Z3199,Z7604,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4616 u38 38) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1630 u24 24),(R (R Z5678 u38 38) u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2608 49),Z7036,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3458⟩,⟨⟨Z922,(R (R (R Z5106 u38 38) u90 90) u102 102),Z922,Z922⟩,⟨Z1871,Z6062,Z1871,Z1871⟩,⟨(R (R Z2805 u102 102) u126 126),Z7189,(R (R Z2805 u102 102) u126 126),(R (R Z2805 u102 102) u126 126)⟩,Z3666⟩,⟨⟨Z1121,(R (R Z5280 u38 38) u102 102),Z1121,Z1121⟩,⟨Z2144,(R Z6331 u108 108),Z2144,Z2144⟩,⟨Z2984,(R (R Z7409 u24 24) u88 88),Z2984,Z2984⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4010 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1181,Z5345,Z1181,Z1181⟩,⟨(R (R Z2186 u74 74) u108 108),(R (R (R Z6383 u24 24) u88 88) u108 108),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨(R u127 Z3049 127),(R (R Z7518 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z4412 u90 90),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1496,(R Z5529 u90 90),Z1496,Z1496⟩,⟨(R u49 Z2515 49),Z6667,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3254 127),Z7730,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z706,(R Z4774 u72 72),Z706,Z706⟩,⟨Z1753,(R (R Z5759 u38 38) u102 102),Z1753,Z1753⟩,⟨Z2666,(R (R (R Z7085 u24 24) u74 74) u88 88),Z2666,Z2666⟩,Z3525⟩,⟨⟨(R u92 (R u68 Z1004 68) 92),(R (R Z5157 u38 38) u102 102),(R u92 (R u68 Z1004 68) 92),(R u92 (R u68 Z1004 68) 92)⟩,⟨Z2010,(R Z6119 u74 74),Z2010,Z2010⟩,⟨Z2871,Z7220,Z2871,Z2871⟩,Z3730⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4156 u38 38) u102 102),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1294,(R Z5381 u126 126),Z1294,Z1294⟩,⟨Z2245,Z6434,Z2245,Z2245⟩,⟨(R Z3094 u28 28),(R (R Z7537 u24 24) u88 88),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R Z377 u24 24),Z4496,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1514,(R (R (R Z5556 u38 38) u90 90) u102 102),Z1514,Z1514⟩,⟨(R u113 Z2538 113),Z6904,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3299 127),(R Z7836 u108 108),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4856 u72 72),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1812,(R (R (R Z5795 u38 38) u102 102) u126 126),Z1812,Z1812⟩,⟨Z2697,(R Z7105 u74 74),Z2697,Z2697⟩,Z3594⟩,⟨⟨Z1052,Z5212,Z1052,Z1052⟩,⟨(R u112 Z2061 112),(R Z6163 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2911 u88 88),(R Z7278 u108 108),(R Z2911 u88 88),(R Z2911 u88 88)⟩,Z3797⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z4246,(R u76 (R u68 Z181 68) 76),(R u76 (R u68 Z181 68) 76)⟩,⟨(R Z1366 u28 28),(R (R (R Z5422 u38 38) u90 90) u102 102),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2329,Z6546,Z2329,Z2329⟩,⟨(R u127 Z3162 127),(R (R (R Z7557 u24 24) u88 88) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4556 u38 38) u102 102),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5618 u38 38) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2571 113),(R (R (R Z6954 u24 24) u88 88) u108 108),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3394⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5077,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1841 u4 4),Z5850,(R Z1841 u4 4),(R Z1841 u4 4)⟩,⟨Z2755,(R Z7161 u74 74),Z2755,Z2755⟩,Z3641⟩,⟨⟨Z1093,(R (R Z5259 u38 38) u102 102),Z1093,Z1093⟩,⟨Z2122,Z6255,Z2122,Z2122⟩,⟨(R u113 Z2955 113),(R (R Z7317 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4370 u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1452,(R (R (R Z5480 u38 38) u102 102) u126 126),Z1452,Z1452⟩,⟨(R (R Z2374 u38 38) u48 48),Z6607,(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨Z3203,Z7688,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z657 79),Z4628,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1659,(R (R Z5708 u38 38) u102 102),Z1659,Z1659⟩,⟨(R u113 Z2623 113),(R Z7042 u74 74),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3467⟩,⟨⟨Z935,(R Z5112 u90 90),Z935,Z935⟩,⟨(R Z1894 u38 38),Z6075,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2815 63),Z7201,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3682⟩,⟨⟨(R Z1125 u88 88),Z5295,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2148,(R (R Z6350 u24 24) u88 88),Z2148,Z2148⟩,⟨Z2990,Z7486,Z2990,Z2990⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3881,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1142,Z5317,Z1142,Z1142⟩,⟨Z2153,(R (R Z6362 u24 24) u88 88),Z2153,Z2153⟩,⟨(R (R Z3013 u90 90) u126 126),(R (R Z7495 u24 24) u88 88),(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨Z258,(R (R (R Z4386 u38 38) u90 90) u102 102),Z258,Z258⟩,⟨Z1479,(R Z5509 u90 90),Z1479,Z1479⟩,⟨(R (R Z2399 u102 102) u126 126),Z6623,(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,⟨(R u63 Z3238 63),Z7698,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z671,Z4664,Z671,Z671⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5719 u38 38) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2635 113),(R Z7050 u74 74),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3495⟩,⟨⟨Z965,Z5127,Z965,Z965⟩,⟨(R Z1919 u102 102),Z6087,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2840 127),(R (R Z7207 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4030 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1248,Z5363,Z1248,Z1248⟩,⟨Z2193,(R (R Z6391 u24 24) u88 88),Z2193,Z2193⟩,⟨(R u127 Z3061 127),(R (R Z7524 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4436 u38 38) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1502,(R Z5539 u90 90),Z1502,Z1502⟩,⟨(R u113 Z2527 113),(R Z6686 u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7757,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R (R (R Z4790 u38 38) u72 72) u102 102),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1762,Z5769,Z1762,Z1762⟩,⟨Z2672,(R (R (R (R Z7090 u24 24) u74 74) u88 88) u108 108),Z2672,Z2672⟩,Z3561⟩,⟨⟨(R u68 Z1012 68),(R (R Z5163 u38 38) u102 102),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2025 u111 111),(R Z6138 u74 74),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R Z2885 u24 24),(R Z7243 u108 108),(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3745⟩⟩,⟨⟨⟨Z88,(R Z4186 u126 126),Z88,Z88⟩,⟨Z1305,(R (R Z5388 u38 38) u102 102),Z1305,Z1305⟩,⟨(R (R Z2265 u12 12) u48 48),Z6446,(R (R Z2265 u12 12) u48 48),(R (R Z2265 u12 12) u48 48)⟩,⟨Z3108,(R (R Z7545 u24 24) u88 88),Z3108,Z3108⟩⟩,⟨⟨(R u1 Z415 1),Z4514,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1519,(R Z5561 u90 90),Z1519,Z1519⟩,⟨(R u49 Z2544 49),(R (R Z6918 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3324,Z7852,Z3324,Z3324⟩⟩,⟨⟨(R (R (R u79 (R Z757 u75 75) 79) u80 80) u111 111),(R (R (R Z4870 u38 38) u72 72) u102 102),(R (R (R u79 (R Z757 u75 75) 79) u80 80) u111 111),(R (R (R u79 (R Z757 u75 75) 79) u80 80) u111 111)⟩,⟨Z1818,(R (R (R Z5801 u38 38) u102 102) u126 126),Z1818,Z1818⟩,⟨(R u49 Z2707 49),(R Z7127 u74 74),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3615⟩,⟨⟨Z1071,(R (R (R Z5226 u38 38) u90 90) u102 102),Z1071,Z1071⟩,⟨Z2083,Z6190,Z2083,Z2083⟩,⟨(R u49 Z2921 49),Z7292,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4266,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u92 (R u76 Z1426 76) 92),Z5440,(R u92 (R u76 Z1426 76) 92),(R u92 (R u76 Z1426 76) 92)⟩,⟨(R Z2343 u111 111),Z6562,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R Z3175 u126 126),(R (R Z7563 u24 24) u88 88),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4592 u38 38) u102 102),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5656,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2576 113),Z6989,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3413⟩,⟨⟨Z889,(R (R Z5093 u38 38) u102 102),Z889,Z889⟩,⟨(R u68 Z1851 68),Z6039,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2783,(R Z7167 u74 74),Z2783,Z2783⟩,Z3649⟩,⟨⟨Z1108,Z5270,Z1108,Z1108⟩,⟨Z2134,(R (R Z6295 u24 24) u88 88),Z2134,Z2134⟩,⟨Z2966,(R (R Z7398 u24 24) u88 88),Z2966,Z2966⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3886,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1168,(R Z5329 u90 90),Z1168,Z1168⟩,⟨Z2167,(R (R Z6370 u24 24) u88 88),Z2167,Z2167⟩,⟨(R (R Z3017 u90 90) u126 126),(R (R Z7500 u24 24) u88 88),(R (R Z3017 u90 90) u126 126),(R (R Z3017 u90 90) u126 126)⟩⟩,⟨⟨Z281,(R Z4390 u90 90),Z281,Z281⟩,⟨Z1483,(R Z5514 u90 90),Z1483,Z1483⟩,⟨(R u112 Z2494 112),Z6639,(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨(R u63 Z3245 63),Z7715,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z688,Z4688,Z688,Z688⟩,⟨Z1712,(R (R (R Z5724 u38 38) u102 102) u126 126),Z1712,Z1712⟩,⟨Z2652,(R Z7057 u74 74),Z2652,Z2652⟩,Z3510⟩,⟨⟨Z970,Z5138,Z970,Z970⟩,⟨Z1977,Z6098,Z1977,Z1977⟩,⟨(R u127 Z2849 127),(R (R Z7211 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4122,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1277,(R Z5372 u126 126),Z1277,Z1277⟩,⟨Z2229,(R (R Z6399 u24 24) u88 88),Z2229,Z2229⟩,⟨Z3071,(R (R Z7528 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z343 79),(R Z4466 u126 126),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1506,(R Z5544 u90 90),Z1506,Z1506⟩,⟨(R u113 Z2531 113),Z6710,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3268 63),Z7763,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4816 u72 72) u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1786,Z5777,Z1786,Z1786⟩,⟨Z2684,(R (R (R Z7094 u24 24) u74 74) u88 88),Z2684,Z2684⟩,Z3575⟩,⟨⟨Z1031,Z5195,Z1031,Z1031⟩,⟨Z2030,(R (R Z6150 u74 74) u108 108),Z2030,Z2030⟩,⟨Z2899,(R Z7252 u108 108),Z2899,Z2899⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4214,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1310 u28 28),(R Z5402 u126 126),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨Z2295,Z6522,Z2295,Z2295⟩,⟨(R Z3118 u108 108),(R (R Z7549 u24 24) u88 88),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4519 u38 38) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1534,(R (R Z5571 u90 90) u126 126),Z1534,Z1534⟩,⟨(R u49 Z2548 49),Z6944,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3372⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R (R Z4875 u38 38) u72 72) u102 102) u126 126),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1823,(R (R (R Z5806 u38 38) u102 102) u126 126),Z1823,Z1823⟩,⟨(R u113 Z2732 113),(R Z7135 u74 74),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3619⟩,⟨⟨Z1076,(R (R Z5234 u90 90) u126 126),Z1076,Z1076⟩,⟨Z2105,Z6207,Z2105,Z2105⟩,⟨Z2935,(R (R Z7309 u24 24) u88 88),Z2935,Z2935⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4290,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u92 (R u76 Z1430 76) 92),(R (R Z5464 u38 38) u102 102),(R u92 (R u76 Z1430 76) 92),(R u92 (R u76 Z1430 76) 92)⟩,⟨Z2348,Z6575,Z2348,Z2348⟩,⟨Z3195,(R Z7583 u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4604 u38 38) u102 102),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R Z1627 u24 24) u28 28),(R Z5671 u126 126),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u49 Z2596 49),(R Z7004 u108 108),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3451⟩,⟨⟨(R Z914 u90 90),(R Z5103 u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u68 Z1860 68),(R (R Z6047 u24 24) u88 88),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2802 u102 102),Z7177,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3661⟩,⟨⟨Z1112,(R (R Z5277 u38 38) u102 102),Z1112,Z1112⟩,⟨Z2139,Z6323,Z2139,Z2139⟩,⟨Z2977,(R (R Z7404 u24 24) u88 88),Z2977,Z2977⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3998 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1177 u88 88),(R Z5333 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2183 u108 108),(R (R Z6378 u24 24) u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3025 63),(R (R Z7515 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4400 u90 90),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1493,(R Z5522 u90 90),Z1493,Z1493⟩,⟨(R u49 Z2509 49),(R Z6655 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3250 127),(R Z7724 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z694,(R Z4732 u126 126),Z694,Z694⟩,⟨Z1736,(R (R Z5755 u38 38) u102 102),Z1736,Z1736⟩,⟨Z2662,(R Z7081 u74 74),Z2662,Z2662⟩,Z3517⟩,⟨⟨(R (R (R Z996 u4 4) u24 24) u28 28),(R Z5147 u126 126),(R (R (R Z996 u4 4) u24 24) u28 28),(R (R (R Z996 u4 4) u24 24) u28 28)⟩,⟨Z2004,(R (R (R Z6114 u24 24) u74 74) u88 88),Z2004,Z2004⟩,⟨Z2859,Z7216,Z2859,Z2859⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4136 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1286 u90 90),Z5376,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R (R Z2240 u75 75) u108 108) u111 111),Z6423,(R (R (R Z2240 u75 75) u108 108) u111 111),(R (R (R Z2240 u75 75) u108 108) u111 111)⟩,⟨Z3085,(R (R Z7533 u24 24) u88 88),Z3085,Z3085⟩⟩,⟨⟨Z357,Z4484,Z357,Z357⟩,⟨Z1511,(R (R (R Z5552 u38 38) u90 90) u102 102),Z1511,Z1511⟩,⟨(R u113 Z2535 113),(R Z6899 u74 74),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3295 127),(R Z7782 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4823 u72 72) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1791,(R (R Z5791 u38 38) u102 102),Z1791,Z1791⟩,⟨Z2694,(R Z7100 u74 74),Z2694,Z2694⟩,Z3589⟩,⟨⟨Z1046,(R (R Z5199 u38 38) u102 102),Z1046,Z1046⟩,⟨Z2049,(R Z6158 u74 74),Z2049,Z2049⟩,⟨(R Z2908 u88 88),(R Z7260 u108 108),(R Z2908 u88 88),(R Z2908 u88 88)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4234,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1361,(R Z5419 u90 90),Z1361,Z1361⟩,⟨Z2326,Z6538,Z2326,Z2326⟩,⟨(R u63 Z3127 63),(R (R Z7554 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z480 u12 12),Z4546,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R (R Z1549 u90 90) u126 126),(R (R Z5599 u38 38) u102 102),(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨(R u113 Z2568 113),(R (R Z6950 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3380⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5064 u38 38) u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1830,(R (R Z5814 u38 38) u102 102),Z1830,Z1830⟩,⟨(R u113 Z2744 113),(R (R Z7147 u74 74) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3635⟩,⟨⟨Z1084,(R (R Z5249 u38 38) u102 102),Z1084,Z1084⟩,⟨Z2112,Z6223,Z2112,Z2112⟩,⟨(R u113 Z2947 113),(R (R Z7314 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4334 u38 38) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u92 (R u76 Z1440 76) 92),(R (R Z5474 u38 38) u102 102),(R u92 (R u76 Z1440 76) 92),(R u92 (R u76 Z1440 76) 92)⟩,⟨(R (R Z2369 u38 38) u48 48),Z6591,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3200,Z7617,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4618 u38 38) u102 102) u126 126),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1631 u24 24) u28 28),(R (R (R Z5679 u38 38) u102 102) u126 126),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u49 Z2610 49),(R Z7038 u74 74),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3460⟩,⟨⟨Z925,(R Z5107 u90 90),Z925,Z925⟩,⟨Z1885,Z6063,Z1885,Z1885⟩,⟨(R u63 Z2808 63),Z7191,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3668⟩,⟨⟨Z1122,(R (R Z5282 u38 38) u102 102),Z1122,Z1122⟩,⟨Z2145,Z6335,Z2145,Z2145⟩,⟨Z2986,(R (R Z7410 u24 24) u88 88),Z2986,Z2986⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4014 u38 38) u72 72) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1235,Z5352,Z1235,Z1235⟩,⟨(R (R Z2188 u74 74) u108 108),(R (R Z6386 u24 24) u88 88),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨(R u127 Z3050 127),(R (R Z7519 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z300,(R (R Z4418 u90 90) u126 126),Z300,Z300⟩,⟨Z1497,(R (R Z5531 u90 90) u126 126),Z1497,Z1497⟩,⟨(R u49 Z2518 49),Z6670,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3256 127),Z7731,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z707,(R (R (R Z4775 u38 38) u72 72) u102 102),Z707,Z707⟩,⟨Z1758,(R (R (R Z5760 u38 38) u102 102) u126 126),Z1758,Z1758⟩,⟨Z2667,(R (R (R Z7086 u24 24) u74 74) u88 88),Z2667,Z2667⟩,Z3536⟩,⟨⟨(R u92 Z1005 92),(R (R Z5158 u38 38) u102 102),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2013,(R Z6126 u74 74),Z2013,Z2013⟩,⟨(R Z2881 u24 24),(R Z7222 u108 108),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4168,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1295,(R (R Z5382 u38 38) u102 102),Z1295,Z1295⟩,⟨Z2250,Z6435,Z2250,Z2250⟩,⟨(R Z3096 u28 28),(R (R Z7538 u24 24) u88 88),(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R (R Z378 u4 4) u24 24),Z4504,(R (R Z378 u4 4) u24 24),(R (R Z378 u4 4) u24 24)⟩,⟨Z1515,(R (R (R Z5557 u38 38) u90 90) u102 102),Z1515,Z1515⟩,⟨(R u113 Z2540 113),Z6906,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 (R u112 Z3300 112) 127),Z7839,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R u15 Z739 15),(R (R (R Z4859 u38 38) u72 72) u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1813,(R (R Z5796 u38 38) u102 102),Z1813,Z1813⟩,⟨Z2698,(R Z7106 u74 74),Z2698,Z2698⟩,Z3595⟩,⟨⟨Z1053,(R (R Z5213 u38 38) u102 102),Z1053,Z1053⟩,⟨Z2062,(R Z6166 u74 74),Z2062,Z2062⟩,⟨Z2912,(R Z7284 u108 108),Z2912,Z2912⟩,Z3810⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),(R Z4250 u126 126),(R u76 (R u68 Z182 68) 76),(R u76 (R u68 Z182 68) 76)⟩,⟨(R u92 Z1369 92),(R Z5424 u90 90),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2330,Z6547,Z2330,Z2330⟩,⟨(R u127 Z3163 127),(R (R (R Z7558 u24 24) u88 88) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z484,Z4562,Z484,Z484⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5619 u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2572 113),(R (R Z6955 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3395⟩,⟨⟨Z864,Z5078,Z864,Z864⟩,⟨(R Z1843 u4 4),(R Z5935 u108 108),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2764,(R Z7162 u74 74),Z2764,Z2764⟩,Z3642⟩,⟨⟨Z1094,Z5261,Z1094,Z1094⟩,⟨Z2128,(R Z6275 u108 108),Z2128,Z2128⟩,⟨(R u113 Z2956 113),(R (R Z7318 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3843⟩⟩,⟨⟨⟨Z244,(R Z4374 u90 90),Z244,Z244⟩,⟨Z1469,Z5496,Z1469,Z1469⟩,⟨(R u112 Z2375 112),(R Z6611 u108 108),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u63 Z3232 63),Z7690,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4644,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5710,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2624 113),(R Z7043 u74 74),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3488⟩,⟨⟨Z940,(R (R Z5114 u90 90) u126 126),Z940,Z940⟩,⟨(R Z1896 u38 38),Z6078,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2823 63),(R (R Z7202 u24 24) u88 88),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3683⟩,⟨⟨(R Z1126 u88 88),Z5296,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2149,(R (R Z6351 u24 24) u88 88),Z2149,Z2149⟩,⟨Z2991,(R (R Z7490 u24 24) u88 88),Z2991,Z2991⟩,Z3876⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29430 ok29430)
