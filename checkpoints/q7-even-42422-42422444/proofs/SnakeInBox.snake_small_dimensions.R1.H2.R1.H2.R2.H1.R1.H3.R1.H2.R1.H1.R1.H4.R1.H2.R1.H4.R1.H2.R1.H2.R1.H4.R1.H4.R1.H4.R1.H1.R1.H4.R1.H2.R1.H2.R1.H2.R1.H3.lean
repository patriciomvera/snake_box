import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s39431 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244321) (lf 882786896731209748) (lf 90117)) (node (lf 4228112407) (lf 1053947874981527616) (lf 4228112407) (lf 4228112407)) (node (lf 12953526453) (lf 9150404814656219037748) (lf 12953526453) (lf 12953526453)) (node (lf 52232909938767) (lf 1103489670777962516) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 221195) (lf 3244363) (lf 7453250305681208459296) (lf 221195)) (node (lf 127005875364007) (lf 8633850929201975492632) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362592305) (lf 954863182198407222) (lf 4362592305) (lf 4362592305)) (node (lf 9076870068535266394310) (lf 5682263782215928414216) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 117110136283283) (lf 3375481) (lf 7305739412282139934768) (lf 117110136283283)) (node (lf 130304007577765) (lf 774704902915325980) (lf 130304007577765) (lf 130304007577765)) (node (lf 48933166964805) (lf 1116998268757803072) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040960177) (lf 8560172030501967134728) (lf 16040960177) (lf 16040960177))) (node (node (lf 101715631349911) (lf 963864887317676076) (lf 101715631349911) (lf 101715631349911)) (node (lf 1482805) (lf 8634112140179386712092) (lf 1482805) (lf 1482805)) (node (lf 1098999269653364884) (lf 1053959967663112268) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577847487) (lf 6789167508031340363788) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 1204359) (lf 3457325) (lf 8560009908611962896406) (lf 1204359)) (node (lf 1335331) (lf 126450682920971) (lf 1335331) (lf 1335331)) (node (lf 1414162721943142426) (lf 98961147363380) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 7181475939) (lf 1103478676735262756) (lf 7181475939) (lf 7181475939))) (node (node (lf 94568470126724) (lf 3473751) (lf 1071944679627096096) (lf 94568470126724)) (node (lf 15637880997) (lf 7822239225953552613400) (lf 15637880997) (lf 15637880997)) (node (lf 4765294659) (lf 8634031089679745056822) (lf 4765294659) (lf 4765294659)) (node (lf 16712016103) (lf 7305586267904576503816) (lf 16712016103) (lf 16712016103))) (node (node (lf 1237015) (lf 702645106632753163) (lf 891813887195267128) (lf 1237015)) (node (lf 4228243499) (lf 8633886960198017777692) (lf 4228243499) (lf 4228243499)) (node (lf 58829979639883) (lf 8486466149786613104704) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007219) (lf 6051198665889813790732) (lf 2007219) (lf 2007219))) (node (node (lf 85231410240267290920763402) (lf 963869285364187188) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1499191) (lf 7896026213243641315372) (lf 1499191) (lf 1499191)) (node (lf 122609976631447) (lf 9150611997831264501844) (lf 122609976631447) (lf 122609976631447)) (node (lf 3318163) (lf 7305766414088694906892) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 3424567) (lf 8781478923887937257494) (lf 4630683653)) (node (lf 55528357404707) (lf 1035945571099918422) (lf 55528357404707) (lf 55528357404707)) (node (lf 12685107373) (lf 8412670159695316156468) (lf 12685107373) (lf 12685107373)) (node (lf 1603338648727339076) (lf 1103490772705525816) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 3288473609) (lf 3342687) (lf 1044925280483475492) (lf 3288473609)) (node (lf 58827831861283) (lf 8633941001194523066392) (lf 58827831861283) (lf 58827831861283)) (node (lf 46734412161093) (lf 7896071256936496496698) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407411962027) (lf 6493992579054663139336) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 7896026202252887867526) (lf 1026904286984699928) (lf 891820484265033796) (lf 7896026202252887867526)) (node (lf 1450033) (lf 864776895194464284) (lf 1450033) (lf 1450033)) (node (lf 6375989323) (lf 125351037075528) (lf 6375989323) (lf 6375989323)) (node (lf 7986798679) (lf 6124994649384040972300) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143888187405) (lf 963870384875814966) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015642841239) (lf 954857684640268332) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426882073) (lf 9150621013826612281444) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326221) (lf 7305586274501646270484) (lf 3326221) (lf 3326221)))) (node (node (node (lf 319495) (lf 3178821) (lf 6789149501329412243482) (lf 319495)) (node (lf 15369281669) (lf 1117021359509012586) (lf 15369281669) (lf 15369281669)) (node (lf 106115691405495) (lf 7084387493895012302902) (lf 106115691405495) (lf 106115691405495)) (node (lf 57731273252903) (lf 134705073340504) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7748434236364146507923) (lf 3441003) (lf 8560181054193896308774) (lf 7748434236364146507923)) (node (lf 1053944579064422562) (lf 8412670144302153367576) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1630279) (lf 1116994970222952506) (lf 1630279) (lf 1630279)) (node (lf 1648378493627318318) (lf 792708307113869320) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 48930482233365) (lf 963856091224653852) (lf 1044957166320730200) (lf 48930482233365)) (node (lf 3691421747) (lf 1116978477548503068) (lf 3691421747) (lf 3691421747)) (node (lf 14698602707) (lf 1035947767908483144) (lf 14698602707) (lf 14698602707)) (node (lf 8120901689) (lf 693631314334793740) (lf 8120901689) (lf 8120901689))) (node (node (lf 103914654638221) (lf 1035930175722176523) (lf 103914654638221) (lf 103914654638221)) (node (lf 35737953542169) (lf 8634058105779951190060) (lf 35737953542169) (lf 35737953542169)) (node (lf 122610379350171) (lf 1103509461182251016) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326231) (lf 738671708655091732) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 155655) (lf 3162407) (lf 8560181044298291658772) (lf 155655)) (node (lf 35736342732825) (lf 116557292929096) (lf 35736342732825) (lf 35736342732825)) (node (lf 136901614280857) (lf 8486340042399976734772) (lf 136901614280857) (lf 136901614280857)) (node (lf 12913148743045081579550) (lf 1103483073842315286) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 42333143965709) (lf 3457357) (lf 7305739403486046912544) (lf 42333143965709)) (node (lf 11208532105) (lf 810731500642664472) (lf 11208532105) (lf 11208532105)) (node (lf 4362477601) (lf 1035927976699035702) (lf 4362477601) (lf 4362477601)) (node (lf 9076870068535266164902) (lf 7231790284410349322248) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117108257235077) (lf 3473785) (lf 7305793455477668479024) (lf 117108257235077)) (node (lf 6936768500368374268044) (lf 8633850931400998748188) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933166964745) (lf 1026926274868248640) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941681) (lf 8560181037701221892104) (lf 1941681) (lf 1941681))) (node (node (lf 101715094446217) (lf 1116987274648551468) (lf 101715094446217) (lf 101715094446217)) (node (lf 1387139475112755220) (lf 7084360466799689891884) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1761367) (lf 1117012562409111628) (lf 1761367) (lf 1761367)) (node (lf 16510730430) (lf 765688908372852748) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 1597587) (lf 3211569) (lf 738672808166719510) (lf 1597587)) (node (lf 11208532131) (lf 136347495530507) (lf 11208532131) (lf 11208532131)) (node (lf 103916399583387) (lf 1026919677798449204) (lf 103916399583387) (lf 103916399583387)) (node (lf 15772459235) (lf 1103483074916057126) (lf 15772459235) (lf 15772459235))) (node (node (lf 647185) (lf 3277145) (lf 765702102512386084) (lf 647185)) (node (lf 15637815433) (lf 9150404799263056248856) (lf 15637815433) (lf 15637815433)) (node (lf 13624713411) (lf 8634040096878999814198) (lf 13624713411) (lf 13624713411)) (node (lf 1908965) (lf 8559964864919107715080) (lf 1908965) (lf 1908965))) (node (node (lf 47832447000599) (lf 819738704125280280) (lf 909828285704781880) (lf 47832447000599)) (node (lf 7449600047) (lf 819740898920677404) (lf 7449600047) (lf 7449600047)) (node (lf 129207314768067) (lf 8486484164185122619456) (lf 129207314768067) (lf 129207314768067)) (node (lf 1859795) (lf 6789068428839538032652) (lf 1859795) (lf 1859795))) (node (node (lf 120407060603027) (lf 1035926879402246196) (lf 120407060603027) (lf 120407060603027)) (node (lf 31339772698647) (lf 837764093523214380) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116066455) (lf 8412697199984778100822) (lf 135804116066455) (lf 135804116066455)) (node (lf 3383707) (lf 882782498684698636) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074084997) (lf 3359035) (lf 882787996242837526) (lf 11074084997)) (node (lf 10773348923200854310916) (lf 1026940568519524363) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953559197) (lf 8043744285419708792884) (lf 12953559197) (lf 12953559197)) (node (lf 1603338648727093284) (lf 134702925807678) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1812111379) (lf 3424613) (lf 7010591501604692099110) (lf 1812111379)) (node (lf 90068884532267569981440010) (lf 963853888912949272) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 97926090784102505085681668) (lf 8633941019886220738618) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1071986469458493610) (lf 7231871349203642138632) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 18143619768341) (lf 1116976279532273688) (lf 999906875724726340) (lf 18143619768341)) (node (lf 11215908654132681342992) (lf 8043645193033766928412) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449862223) (lf 963886874261880904) (lf 7449862223) (lf 7449862223)) (node (lf 16712130791) (lf 7231799293808627335180) (lf 16712130791) (lf 16712130791))) (node (node (lf 1279038238836817932) (lf 1035927978913873974) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9076653869361651925158) (lf 1035922479140896812) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426767385) (lf 1103463281693196296) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260687) (lf 6789095454835348815892) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1368199) (lf 3342661) (lf 7305766421785276301338) (lf 1368199)) (node (lf 1368103) (lf 6715317487938654404632) (lf 1368103) (lf 1368103)) (node (lf 12953575607) (lf 8486340043499488362550) (lf 12953575607) (lf 12953575607)) (node (lf 108203214782563847118798918) (lf 5534653800828964536328) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 29139004497941) (lf 3162479) (lf 792726998811541546) (lf 29139004497941)) (node (lf 24741897609229) (lf 8412679151501408124952) (lf 24741897609229) (lf 24741897609229)) (node (lf 56630687899719) (lf 9150566947541339553850) (lf 56630687899719) (lf 56630687899719)) (node (lf 13503516619794991923246) (lf 7453313342881852227592) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 31338296188937) (lf 1035913685262712860) (lf 31338296188937) (lf 31338296188937)) (node (lf 3959873587) (lf 1053928081825824796) (lf 3959873587) (lf 3959873587)) (node (lf 14698569875) (lf 1053967664244621384) (lf 14698569875) (lf 14698569875)) (node (lf 1121531563521933496) (lf 7305631306099873546252) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8117288054694580748428) (lf 105562176553024) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11511308765289750364184) (lf 9150620983040286703660) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 122610245001371) (lf 1103469879031496716) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162395) (lf 6494019607249497178132) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 286739) (lf 3309863) (lf 8781695095570539806740) (lf 286739)) (node (lf 10625612834976808796176) (lf 128651921014856) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 16711622809) (lf 864790089602433076) (lf 16711622809) (lf 16711622809)) (node (lf 14967070935) (lf 1103469879971020826) (lf 14967070935) (lf 14967070935))) (node (node (lf 80999653353768227677749252) (lf 3391829) (lf 855771896036704288) (lf 80999653353768227677749252)) (node (lf 15637815463) (lf 8043591147639215128600) (lf 15637815463) (lf 15637815463)) (node (lf 106115691323553) (lf 1026920777310109750) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731273498697) (lf 8559955857719852957704) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 117110136348821) (lf 3219847) (lf 8560181059691454447664) (lf 117110136348821)) (node (lf 8707709974640019669132) (lf 7084360458003596869660) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729259970569) (lf 7896161332227578953792) (lf 57729259970569) (lf 57729259970569)) (node (lf 974899) (lf 999873890375893000) (lf 974899) (lf 974899))) (node (node (lf 828750302635278484) (lf 837768490630152203) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 103916265447573) (lf 8412526040109193527340) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106488855) (lf 1117019159478976588) (lf 48934106488855) (lf 48934106488855)) (node (lf 991297) (lf 7305703363693911605260) (lf 991297) (lf 991297)))) (node (node (node (lf 872488965) (lf 3375413) (lf 747680007421476886) (lf 872488965)) (node (lf 11476983971) (lf 1026937269984591883) (lf 11476983971) (lf 11476983971)) (node (lf 102816351084699) (lf 954862082686812212) (lf 102816351084699) (lf 102816351084699)) (node (lf 15504007363) (lf 1103483075184492586) (lf 15504007363) (lf 15504007363))) (node (node (lf 647215) (lf 3440987) (lf 7305739405685070168100) (lf 647215)) (node (lf 1044931881714614408) (lf 9150422813661565763608) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14161600707) (lf 8486529194683838267446) (lf 14161600707) (lf 14161600707)) (node (lf 1630363545429098570) (lf 8559982879317617229832) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 84023517546404981246148614) (lf 864774700399067160) (lf 8781650079365475319864) (lf 84023517546404981246148614)) (node (lf 16040468655) (lf 8043600157037493141532) (lf 16040468655) (lf 16040468655)) (node (lf 128657491845314) (lf 8634103152771341254720) (lf 128657491845314) (lf 128657491845314)) (node (lf 2040053) (lf 7453151215494289850380) (lf 2040053) (lf 2040053))) (node (node (lf 119857237680274) (lf 1116991672695062580) (lf 119857237680274) (lf 119857237680274)) (node (lf 93696104730989123407855654) (lf 7822284272944942678060) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108003719927611542) (lf 9150611998930776129622) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3260681) (lf 8560181039900245147660) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221601413) (lf 3506491) (lf 909809594007109654) (lf 13221601413)) (node (lf 99517413499043) (lf 1053962166686400523) (lf 99517413499043) (lf 99517413499043)) (node (lf 7084401006900703232156) (lf 8634058110177997701172) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9003074085041039229092) (lf 134703328460868) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 10403094675) (lf 3359079) (lf 828753596807315494) (lf 10403094675)) (node (lf 129205167038635) (lf 1053925882802536472) (lf 129205167038635) (lf 129205167038635)) (node (lf 125908377182403) (lf 963872580610621498) (lf 125908377182403) (lf 125908377182403)) (node (lf 15906726117) (lf 8560036922513145774088) (lf 15906726117) (lf 15906726117))) (node (node (lf 18143619768329) (lf 810733698323546123) (lf 8560199086184591867974) (lf 18143619768329)) (node (lf 12953460911) (lf 9150449837458353291292) (lf 12953460911) (lf 12953460911)) (node (lf 6107619411) (lf 1053958868151468104) (lf 6107619411) (lf 6107619411)) (node (lf 2023639) (lf 8559964867118130970636) (lf 2023639) (lf 2023639))) (node (node (lf 103914654638235) (lf 864793392096739386) (lf 103914654638235) (lf 103914654638235)) (node (lf 9076653868811560468630) (lf 1116987273641558060) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 1103472077786349576) (lf 1794139) (lf 1794139)) (node (lf 3195157) (lf 6125039689778361270292) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9739988966106397196292) (lf 3260743) (lf 882790195266093082) (lf 9739988966106397196292)) (node (lf 10847144907794593103878) (lf 8412417942723020161048) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12819325103) (lf 7822284278442500816950) (lf 12819325103) (lf 12819325103)) (node (lf 131407277777063) (lf 6272523563778688778248) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 83417800140907063963435012) (lf 3482023) (lf 828755795830571050) (lf 83417800140907063963435012)) (node (lf 1351106279510458380) (lf 8486529178191163850776) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 98531217821732469624815622) (lf 9150639005135377612858) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958119) (lf 8781478916191355863048) (lf 1958119) (lf 1958119))) (node (node (lf 84628054252200188107210772) (lf 819749699241558060) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12148170915) (lf 8486457122796149047324) (lf 12148170915) (lf 12148170915)) (node (lf 1531272257522516036) (lf 1117021358502264904) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007277) (lf 7231862344203410636812) (lf 2007277) (lf 2007277))) (node (node (lf 8117414157133615890572) (lf 954868679756480523) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 101717107974297) (lf 819754093060210740) (lf 101717107974297) (lf 101717107974297)) (node (lf 990912328639266970) (lf 1103490769752735756) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3375389) (lf 792714904183635988) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1106053) (lf 3244331) (lf 6789122477532624715798) (lf 1106053)) (node (lf 10805813401) (lf 117656804573260) (lf 10805813401) (lf 10805813401)) (node (lf 32439015923739) (lf 8412580087702768582708) (lf 32439015923739) (lf 32439015923739)) (node (lf 1810593) (lf 1103486373048336416) (lf 1810593) (lf 1810593))) (node (node (lf 94568470126724) (lf 3539285) (lf 8560172043696106668064) (lf 94568470126724)) (node (lf 12416589989) (lf 9150395792063801491480) (lf 12416589989) (lf 12416589989)) (node (lf 869299194305052832) (lf 7896161326730020814902) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 13282196222757368004680) (lf 6051207670890045292552) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 7822230220957885309074) (lf 9060319243) (lf 855785090176237624) (lf 7822230220957885309074)) (node (lf 3288719399) (lf 7896017197248293535772) (lf 3288719399) (lf 3288719399)) (node (lf 12101532535098123534344) (lf 8634031095177303195712) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1666396739890462770) (lf 8781695088973470040072) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1269787) (lf 98960878764043) (lf 1269787) (lf 1269787)) (node (lf 9002857885867424759956) (lf 7084369473998944649260) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151126) (lf 8634058127770183745620) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227907) (lf 7231952416195958210572) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409392645) (lf 3506485) (lf 792716003695263766) (lf 1409392645)) (node (lf 15235113123) (lf 1117009264881107028) (lf 15235113123) (lf 15235113123)) (node (lf 846779546229620890) (lf 1053941275965358132) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 8634112179769926238370) (lf 1103489672657010736) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1140957193) (lf 3162463) (lf 855774095059959844) (lf 1140957193)) (node (lf 1400875) (lf 7896071238244798824472) (lf 1400875) (lf 1400875)) (node (lf 8338874188302428700867) (lf 9150620988537844842550) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13355938164155175485482) (lf 720650713075810312) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 118209782161559) (lf 954846692946640920) (lf 891817185730150462) (lf 118209782161559)) (node (lf 12819226791) (lf 7084387479601361141788) (lf 12819226791) (lf 12819226791)) (node (lf 182524098199564) (lf 9150639008433912496192) (lf 182524098199564) (lf 182524098199564)) (node (lf 2023543) (lf 8781316788803793485836) (lf 2023543) (lf 2023543))) (node (node (lf 1286173) (lf 864791188308672523) (lf 1286173) (lf 1286173)) (node (lf 101717107957911) (lf 8486367059599694495788) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426882133) (lf 9150612001129799385178) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195149) (lf 999876089399148556) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7231862348606289805445) (lf 3277119) (lf 6789122479731647971354) (lf 7231862348606289805445)) (node (lf 11611185285) (lf 1117018059967332363) (lf 11611185285) (lf 11611185285)) (node (lf 96111964126363120197550110) (lf 9150611980239078457396) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1892455) (lf 134703462678598) (lf 1892455) (lf 1892455))) (node (node (lf 12013723795) (lf 3309929) (lf 855775194571587622) (lf 12013723795)) (node (lf 837765199746654370) (lf 1026904284635693080) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 125357547602052) (lf 1053944574500208698) (lf 125357547602052) (lf 125357547602052)) (node (lf 15906676909) (lf 765686709349597192) (lf 15906676909) (lf 15906676909))) (node (node (lf 48929945346057) (lf 864776894657298443) (lf 8560289158177139441734) (lf 48929945346057)) (node (lf 1450157) (lf 981870486714122268) (lf 1450157) (lf 1450157)) (node (lf 14430150867) (lf 1035945568885194824) (lf 14430150867) (lf 14430150867)) (node (lf 16577650871) (lf 6789095450437302304780) (lf 16577650871) (lf 16577650871))) (node (node (lf 121506572230797) (lf 954865381221548043) (lf 121506572230797) (lf 121506572230797)) (node (lf 66524279136309) (lf 8634031084182186917932) (lf 66524279136309) (lf 66524279136309)) (node (lf 1558297154224209946) (lf 1103490769484300296) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211543) (lf 720657310145576980) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9740205143287027277830) (lf 3457353) (lf 7305658338692754096160) (lf 9740205143287027277830)) (node (lf 12282290339) (lf 6641602569237720039448) (lf 12282290339) (lf 12282290339)) (node (lf 35738356228145) (lf 8486367065097252634678) (lf 35738356228145) (lf 35738356228145)) (node (lf 131407143526567) (lf 7453115184498247565320) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 99516071190675) (lf 3473779) (lf 882798991359115306) (lf 99516071190675)) (node (lf 97318390292621) (lf 6641602571436743295004) (lf 97318390292621) (lf 97318390292621)) (node (lf 117661100425350) (lf 981890277923422272) (lf 117661100425350) (lf 117661100425350)) (node (lf 16040943791) (lf 8191210127429340741640) (lf 16040943791) (lf 16040943791))) (node (node (lf 88520954929301) (lf 864785690750451723) (lf 88520954929301) (lf 88520954929301)) (node (lf 12282388627) (lf 9150566931048665137180) (lf 12282388627) (lf 12282388627)) (node (lf 1531272257522401300) (lf 1035944469373550668) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1941693) (lf 6789149493632830849036) (lf 1941693) (lf 1941693))) (node (node (lf 6375612447) (lf 1026926277217255488) (lf 6375612447) (lf 6375612447)) (node (lf 136902151184567) (lf 8043600170231632674868) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810645) (lf 1103475377126588436) (lf 1810645) (lf 1810645)) (node (lf 3490077) (lf 828743701202665492) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 155653) (lf 3277089) (lf 8560172037099036901396) (lf 155653)) (node (lf 6375596055) (lf 1116998269764829248) (lf 6375596055) (lf 6375596055)) (node (lf 106115288703129) (lf 7084387492795500675124) (lf 106115288703129) (lf 106115288703129)) (node (lf 12913148743045081579550) (lf 1103490770289606676) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 352267) (lf 3375437) (lf 6789194540624220913696) (lf 352267)) (node (lf 8486322024707295297670) (lf 9150359763266782461976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4362592289) (lf 963870381587365942) (lf 4362592289) (lf 4362592289)) (node (lf 9076870068535266394278) (lf 5903624711100845686792) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 99516339658901) (lf 3408249) (lf 828759094365454384) (lf 99516339658901)) (node (lf 103915728511117) (lf 7822194192156302082076) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729259987013) (lf 954868679756578880) (lf 57729259987013) (lf 57729259987013)) (node (lf 1958121) (lf 8781532959386884407304) (lf 1958121) (lf 1958121))) (node (node (lf 101715094462601) (lf 981879285827190828) (lf 101715094462601) (lf 101715094462601)) (node (lf 1387139475112869924) (lf 9150620974244193681436) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1098995421161226388) (lf 1117010363385823308) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577716415) (lf 7231889365801174908940) (lf 16577716415) (lf 16577716415)))) (node (node (node (lf 1335431) (lf 3506477) (lf 6272631657866327261206) (lf 1335431)) (node (lf 2617548835) (lf 128649974611979) (lf 2617548835) (lf 2617548835)) (node (lf 105016045559987) (lf 954862082686779444) (lf 105016045559987) (lf 105016045559987)) (node (lf 6778806339) (lf 1103483074781839396) (lf 6778806339) (lf 6778806339))) (node (node (lf 139275) (lf 3490135) (lf 6789149506826970382372) (lf 139275)) (node (lf 15637717129) (lf 7896026202248525037592) (lf 15637717129) (lf 15637717129)) (node (lf 5033730115) (lf 9150539923744552026166) (lf 5033730115) (lf 5033730115)) (node (lf 1908967) (lf 7453160220494521352200) (lf 1908967) (lf 1908967))) (node (node (lf 47830433718291) (lf 774702707851493400) (lf 8191246182614638837816) (lf 47830433718291)) (node (lf 7449468971) (lf 9150395794262824747036) (lf 7449468971) (lf 7449468971)) (node (lf 99739700883462732043010058) (lf 8634040102376557953088) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023651) (lf 6124985642184786214924) (lf 2023651) (lf 2023651))) (node (node (lf 85232590831888008332066826) (lf 963869282075574283) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 31339772796951) (lf 8412535047308448284716) (lf 31339772796951) (lf 31339772796951)) (node (lf 118211661586583) (lf 8634112170965712289876) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326211) (lf 7453340366678639755276) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630814725) (lf 3522871) (lf 855766398478565398) (lf 4630814725)) (node (lf 55528894275619) (lf 1035945568885194763) (lf 55528894275619) (lf 55528894275619)) (node (lf 12685107357) (lf 8486457135990288580660) (lf 12685107357) (lf 12685107357)) (node (lf 1603338648727339044) (lf 134702523154488) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 3288604689) (lf 3514795) (lf 6789167522324991524902) (lf 3288604689)) (node (lf 90067113590792198824411146) (lf 9150449835259330035736) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 55530505183301) (lf 8043645209526441345082) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407411765419) (lf 7305649318299359805448) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 963870386017198214) (lf 1026904284635267083) (lf 8191246189211708604484) (lf 963870386017198214)) (node (lf 11215908654132681342992) (lf 864776895462899740) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449731147) (lf 126450682921032) (lf 7449731147) (lf 7449731147)) (node (lf 7986798647) (lf 6272568601973985820684) (lf 7986798647) (lf 7986798647))) (node (node (lf 10477894764999764770828) (lf 981884780365135883) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 105015642742935) (lf 963864884029227052) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426865737) (lf 9150639028225121796196) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162383) (lf 675621313871790100) (lf 3162383) (lf 3162383)))) (node (node (node (lf 581639) (lf 3195205) (lf 7453250302382673575962) (lf 581639)) (node (lf 99517413499013) (lf 1117021358502264843) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115691405487) (lf 837769591081353270) (lf 106115691405487) (lf 106115691405487)) (node (lf 61029808365607) (lf 134705744511064) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1220629) (lf 3457387) (lf 999890383050309670) (lf 1220629)) (node (lf 1417261) (lf 8486457120597125791768) (lf 1417261) (lf 1417261)) (node (lf 47833655337027) (lf 8486457139288823463994) (lf 47833655337027) (lf 47833655337027)) (node (lf 13503516619794991923246) (lf 8560081958509419560968) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 31337759285257) (lf 963856087935844363) (lf 1071984262045827160) (lf 31337759285257)) (node (lf 3959857203) (lf 954848888547278876) (lf 3959857203) (lf 3959857203)) (node (lf 14430134467) (lf 1053962166686400584) (lf 14430134467) (lf 14430134467)) (node (lf 66527500640313) (lf 8781343810401557757964) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 121506840682637) (lf 1053944574500093963) (lf 121506840682637) (lf 121506840682637)) (node (lf 66524816023605) (lf 9150566939844758159404) (lf 66524816023605) (lf 66524816023605)) (node (lf 121510733373595) (lf 1103512759717183496) (lf 121510733373595) (lf 121510733373595)) (node (lf 3408153) (lf 6789149498030877360148) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 155659) (lf 3211559) (lf 999880487445659668) (lf 155659)) (node (lf 35736342700049) (lf 117656804573256) (lf 35736342700049) (lf 35736342700049)) (node (lf 12953526425) (lf 8633913994989921583156) (lf 12953526425) (lf 12953526425)) (node (lf 14967070935) (lf 1103489670912180246) (lf 14967070935) (lf 14967070935))) (node (node (lf 42334217707533) (lf 3490125) (lf 828750298272432160) (lf 42334217707533)) (node (lf 15637733541) (lf 810731500911099928) (lf 15637733541) (lf 15637733541)) (node (lf 106115691421881) (lf 1053942375476953142) (lf 106115691421881) (lf 106115691421881)) (node (lf 9076870067985174806694) (lf 7305577260705321746440) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 117110136316053) (lf 3506553) (lf 7453367408067613327408) (lf 117110136316053)) (node (lf 8707709976289488486564) (lf 9150359765465805717532) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729259986953) (lf 1035933474257207360) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908913) (lf 8781541966586139164680) (lf 1908913) (lf 1908913))) (node (node (lf 101715631349897) (lf 1116987273641295883) (lf 101715631349897) (lf 101715631349897)) (node (lf 101716973740181) (lf 810742495758942252) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232775721031) (lf 1035953265466703948) (lf 52232775721031) (lf 52232775721031)) (node (lf 16510599358) (lf 8560054939110678544396) (lf 16510599358) (lf 16510599358)))) (node (node (node (lf 1597603) (lf 3244337) (lf 6272640665065582018582) (lf 1597603)) (node (lf 11476967587) (lf 963886877550231636) (lf 11476967587) (lf 11476967587)) (node (lf 105015911276715) (lf 1035926877187407924) (lf 105015911276715) (lf 105015911276715)) (node (lf 15369789635) (lf 1103489671985922086) (lf 15369789635) (lf 15369789635))) (node (node (lf 253963) (lf 3342681) (lf 8560054952304818077732) (lf 253963)) (node (lf 15637880969) (lf 7084387477402337886232) (lf 15637880969) (lf 15637880969)) (node (lf 14161584323) (lf 9150548930943806783542) (lf 14161584323) (lf 14161584323)) (node (lf 2040041) (lf 5903651732698609958920) (lf 2040041) (lf 2040041))) (node (node (lf 47832447049751) (lf 819738698689216523) (lf 999900278654959672) (lf 47832447049751)) (node (lf 11879702699) (lf 819740899189112860) (lf 11879702699) (lf 11879702699)) (node (lf 14631395522) (lf 8634058116775067467840) (lf 14631395522) (lf 14631395522)) (node (lf 1859763) (lf 7010429357724455305228) (lf 1859763) (lf 1859763))) (node (node (lf 120409073885339) (lf 1053941275965161479) (lf 120409073885339) (lf 120409073885339)) (node (lf 30239992635415) (lf 9150422824656682041388) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568553951430) (lf 8486484176279750525014) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3178761) (lf 8560172032700990390284) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221568645) (lf 3391803) (lf 891795195497594902) (lf 13221568645)) (node (lf 10773348927598900822020) (lf 1035947770123173978) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12685058221) (lf 8486466143189543338036) (lf 12685058221) (lf 12685058221)) (node (lf 125909316706469) (lf 1103509464806129726) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1812127763) (lf 3457381) (lf 7231952430489609371686) (lf 1812127763)) (node (lf 102816082665643) (lf 981868287690866712) (lf 102816082665643) (lf 102816082665643)) (node (lf 97926681079912863791333380) (lf 9150449853951027707962) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1062978719843958954) (lf 7305658325498614562824) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 13745439023113) (lf 1116976278524854283) (lf 1044942872669519940) (lf 13745439023113)) (node (lf 1369129474381430800) (lf 8412580074508629049372) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1728595) (lf 981901273039798344) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 7305586270103599759372) (lf 16712130775) (lf 16712130775))) (node (node (lf 1279039888305586188) (lf 1053942377423388726) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 9076653869361651925142) (lf 1053936877918814252) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691760790363645214744) (lf 1103464381204840456) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3293455) (lf 7231817312605183361044) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1630343) (lf 3162439) (lf 7453340374375221149722) (lf 1630343)) (node (lf 30239724199971) (lf 7084252369413516525592) (lf 30239724199971) (lf 30239724199971)) (node (lf 12953575599) (lf 9150422830154240180278) (lf 12953575599) (lf 12953575599)) (node (lf 108203214755541699262988326) (lf 5682227753418909384712) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 46731190542357) (lf 3285391) (lf 8560081977201117233194) (lf 46731190542357)) (node (lf 26941055082509) (lf 8486466127796380549144) (lf 26941055082509) (lf 26941055082509)) (node (lf 56630687948871) (lf 8486529196882861523002) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040943847) (lf 828737104132898824) (lf 16040943847) (lf 16040943847))) (node (node (lf 48930482233353) (lf 1116978478555529244) (lf 48930482233353) (lf 48930482233353)) (node (lf 3959840787) (lf 1116978477548535836) (lf 3959840787) (lf 3959840787)) (node (lf 8043744303020015894674) (lf 1117018059967332424) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905708437688) (lf 7453205258689818394636) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 8117414157133615939732) (lf 105562176585792) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11511308769138242404376) (lf 9150638997438796218412) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 999920078253867210) (lf 1103472078054785036) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3195163) (lf 6789167512429386874900) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 548883) (lf 3326247) (lf 7305604289999667413014) (lf 548883)) (node (lf 10625612834976808763408) (lf 136348502523976) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 9150449853405433594008) (lf 7822284277342989189172) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1827037) (lf 134700509888538) (lf 1827037) (lf 1827037))) (node (node (lf 81000833945388945089052676) (lf 3424597) (lf 7305793446681575456800) (lf 81000833945388945089052676)) (node (lf 12416508041) (lf 8412526029114077249560) (lf 12416508041) (lf 12416508041)) (node (lf 106115557171361) (lf 1035927976699068470) (lf 106115557171361) (lf 106115557171361)) (node (lf 66527500755017) (lf 8781316786604770230280) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 117110136283269) (lf 3416479) (lf 999895880608448560) (lf 117110136283269)) (node (lf 8707709976289488437388) (lf 810733699665920028) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57730333745161) (lf 8043735284817523802176) (lf 57730333745161) (lf 57730333745161)) (node (lf 811091) (lf 1044909887320686600) (lf 811091) (lf 811091))) (node (node (lf 828746454143238280) (lf 864790093561856052) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101716973625493) (lf 8486313016404165951532) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641372183) (lf 1117021358502264908) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162371) (lf 7453277316283856453644) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3391797) (lf 6494019608349008805910) (lf 1409359877)) (node (lf 12013854883) (lf 1035944471588290644) (lf 12013854883) (lf 12013854883)) (node (lf 855787295844221098) (lf 963869282075770932) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15504007331) (lf 1103489672254357546) (lf 15504007331) (lf 15504007331))) (node (node (lf 81605370723245044590002182) (lf 3473755) (lf 828752497295687716) (lf 81605370723245044590002182)) (node (lf 1044936279761125512) (lf 864774696171208728) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 15235342531) (lf 8634103147273783115830) (lf 15235342531) (lf 15235342531)) (node (lf 1630363545429098538) (lf 6789122469836043321352) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 84023517546408279848181766) (lf 864774695634010123) (lf 8781695115361749106744) (lf 84023517546408279848181766)) (node (lf 11745452199) (lf 8486322014807327686684) (lf 11745452199) (lf 11745452199)) (node (lf 128657491845314) (lf 9150611986836148224064) (lf 128657491845314) (lf 128657491845314)) (node (lf 2007269) (lf 666609716570521612) (lf 2007269) (lf 2007269))) (node (node (lf 119859250954395) (lf 1116991671687872523) (lf 119859250954395) (lf 119859250954395)) (node (lf 93696104730989123407855638) (lf 7896071249239915102252) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553853078) (lf 9150621006130030886998) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3293449) (lf 8781541968785162420236) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074183301) (lf 3522875) (lf 8781559988681230073878) (lf 11074183301)) (node (lf 125905692565667) (lf 1117012563415990362) (lf 125905692565667) (lf 125905692565667)) (node (lf 1564735) (lf 9150566944242804670516) (lf 1564735) (lf 1564735)) (node (lf 9003056068993060733092) (lf 1103503967650562116) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 12013707411) (lf 3408231) (lf 8191183122324250886182) (lf 12013707411)) (node (lf 129204361715875) (lf 1116976278525247512) (lf 129204361715875) (lf 129204361715875)) (node (lf 125908377182341) (lf 981886979388538938) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906726061) (lf 6494019600652427411464) (lf 15906726061) (lf 15906726061))) (node (node (lf 31338296188951) (lf 819740903148535836) (lf 999907975236354118) (lf 31338296188951)) (node (lf 1450159) (lf 85767007830044) (lf 1450159) (lf 1450159)) (node (lf 5839151123) (lf 1117009263874179144) (lf 5839151123) (lf 5839151123)) (node (lf 2023607) (lf 8781325796003048243212) (lf 2023607) (lf 2023607))) (node (node (lf 86322065875085) (lf 864793387331960843) (lf 86322065875085) (lf 86322065875085)) (node (lf 1515577) (lf 7896161321232462676012) (lf 1515577) (lf 1515577)) (node (lf 52232909840411) (lf 1103478674856214536) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227925) (lf 6789122476433113088020) (lf 3227925) (lf 3227925)))) (node (node (node (lf 79791760533807327459983364) (lf 3293511) (lf 891797394520850458) (lf 79791760533807327459983364)) (node (lf 10847144912192639614982) (lf 8486204919017992585240) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12819292335) (lf 7896071254737473241142) (lf 12819292335) (lf 12819292335)) (node (lf 135805324288199) (lf 6493884492663606050824) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 83418980732527781374738436) (lf 3359091) (lf 8781478934883053535274) (lf 83418980732527781374738436)) (node (lf 1351104630041640972) (lf 9150611964845915668504) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 98531217821735768226848774) (lf 105558217130048) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1958063) (lf 7231979435594699227144) (lf 1958063) (lf 1958063))) (node (node (lf 84628054252196339615170568) (lf 819749693805658123) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12148170899) (lf 8634031075386093895708) (lf 12148170899) (lf 12148170899)) (node (lf 1531272257522515988) (lf 963886874261880908) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007261) (lf 7453223273088327909388) (lf 2007261) (lf 2007261))) (node (node (lf 2214846491) (lf 963875882433953856) (lf 2214846491) (lf 2214846491)) (node (lf 136901614297269) (lf 819754093328646196) (lf 136901614297269) (lf 136901614297269)) (node (lf 1810651) (lf 134699570364428) (lf 1810651) (lf 1810651)) (node (lf 3391773) (lf 7231952420594004721684) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204357) (lf 3309867) (lf 7231844335302459260950) (lf 1204357)) (node (lf 12953329821) (lf 125353386082380) (lf 12953329821) (lf 12953329821)) (node (lf 1414164371814629418) (lf 8486367063997741006900) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14899970208) (lf 1103489671583268896) (lf 14899970208) (lf 14899970208))) (node (node (lf 10470137988) (lf 3359063) (lf 891800693055733792) (lf 10470137988)) (node (lf 11879620745) (lf 7084369463003828371480) (lf 11879620745) (lf 11879620745)) (node (lf 869299194036617376) (lf 8043735279319965663286) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1621361843598311496) (lf 6493929528659879837704) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 7822230218758660702340) (lf 117656804573195) (lf 7305793459875714990136) (lf 7822230218758660702340)) (node (lf 4228259887) (lf 8043591149838238384156) (lf 4228259887) (lf 4228259887)) (node (lf 1663051) (lf 9150539929242110165056) (lf 1663051) (lf 1663051)) (node (lf 2023669) (lf 5534689831825006821388) (lf 2023669) (lf 2023669))) (node (node (lf 32437673631771) (lf 98961147199499) (lf 32437673631771) (lf 32437673631771)) (node (lf 9002839869819446395028) (lf 819749695013699628) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511405016791359471638) (lf 9150566961834990714964) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3252619) (lf 7305739392490930634764) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483134469) (lf 3522869) (lf 7305739397988488773654) (lf 2483134469)) (node (lf 8338730055520019054755) (lf 1117009263874179083) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 855786745484361882) (lf 1116991671688069172) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1876069) (lf 134701986283568) (lf 1876069) (lf 1876069))) (node (node (lf 2214731789) (lf 3211615) (lf 882795692824231972) (lf 2214731789)) (node (lf 58826892337187) (lf 8043645190834743672856) (lf 58826892337187) (lf 58826892337187)) (node (lf 1613893) (lf 9150639002936354357302) (lf 1613893) (lf 1613893)) (node (lf 131407546245323) (lf 8191075019440519381000) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 118209782145171) (lf 954846689523597323) (lf 8560181067388035842110) (lf 118209782145171)) (node (lf 16040452263) (lf 837755297430192156) (lf 16040452263) (lf 16040452263)) (node (lf 1495237412451287052) (lf 116553870311496) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8121147495) (lf 5682272791614206427148) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143888236565) (lf 100064618414134) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015777091735) (lf 8633941012189639344172) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106603545) (lf 9150621008329054142554) (lf 48934106603545) (lf 48934106603545)) (node (lf 3244301) (lf 1044912086343942156) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1105927) (lf 3309887) (lf 7231844337501482516506) (lf 1105927)) (node (lf 15369347237) (lf 1053968763756265483) (lf 15369347237) (lf 15369347237)) (node (lf 11732417495893935505438) (lf 8634112153373526245428) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 65428391796839) (lf 1103503967784779846) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 14161207443) (lf 3342697) (lf 7305793449980110340134) (lf 14161207443)) (node (lf 1053937981860438178) (lf 1116976278525280280) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1026937276495052932) (lf 1116994970222919738) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1957999) (lf 8560054936911655288840) (lf 1957999) (lf 1957999))) (node (node (lf 48932092846103) (lf 85770967253020) (lf 8781695123058330501190) (lf 48932092846103)) (node (lf 12953460909) (lf 1026906483658915868) (lf 12953460909) (lf 12953460909)) (node (lf 14698586323) (lf 1053959967663112264) (lf 14698586323) (lf 14698586323)) (node (lf 2039929) (lf 7231817308207136849932) (lf 2039929) (lf 2039929))) (node (node (lf 88521223348365) (lf 963872580610506763) (lf 88521223348365) (lf 88521223348365)) (node (lf 35737953558553) (lf 9150539918246993887276) (lf 35737953558553) (lf 35737953558553)) (node (lf 1558295504352788506) (lf 1103492968507588616) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227927) (lf 8560009907512451268628) (lf 3227927) (lf 3227927)))) (node (node (node (lf 10268778629) (lf 3490121) (lf 747685504979615776) (lf 10268778629)) (node (lf 12282355879) (lf 774702703623634968) (lf 12282355879) (lf 12282355879)) (node (lf 35738356228129) (lf 8633941017687197483062) (lf 35738356228129) (lf 35738356228129)) (node (lf 135805726941383) (lf 630578720528236552) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 117108257235091) (lf 3506547) (lf 8560181056392919564330) (lf 117108257235091)) (node (lf 103915460059301) (lf 6715389547731715719196) (lf 103915460059301) (lf 103915460059301)) (node (lf 126457193447558) (lf 1026926274868215872) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040911023) (lf 7305793433487435923464) (lf 16040911023) (lf 16040911023))) (node (node (lf 84122774184073) (lf 94567060275244) (lf 84122774184073) (lf 84122774184073)) (node (lf 12550824099) (lf 8486529180390187106332) (lf 12550824099) (lf 12550824099)) (node (lf 117112149942421) (lf 1053958868151468108) (lf 117112149942421) (lf 117112149942421)) (node (lf 1810621) (lf 7231871351402665394188) (lf 1810621) (lf 1810621))) (node (node (lf 2080595991) (lf 1026926274868150283) (lf 2080595991) (lf 2080595991)) (node (lf 12416639129) (lf 8412535051706494795828) (lf 12416639129) (lf 12416639129)) (node (lf 1810589) (lf 1103478675661520916) (lf 1810589) (lf 1810589)) (node (lf 3522845) (lf 8191183112428646236180) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 286725) (lf 3195173) (lf 891794095985967124) (lf 286725)) (node (lf 6375858207) (lf 9060319304) (lf 6375858207) (lf 6375858207)) (node (lf 12416622745) (lf 837768491569725492) (lf 12416622745) (lf 12416622745)) (node (lf 1576312102422429726) (lf 134700107235348) (lf 1576312102422429726) (lf 1576312102422429726))) (node (node (lf 614411) (lf 3391821) (lf 7305703374689027883040) (lf 614411)) (node (lf 11879637157) (lf 6715425574329711493144) (lf 11879637157) (lf 11879637157)) (node (lf 35737953509409) (lf 981884780365283382) (lf 35737953509409) (lf 35737953509409)) (node (lf 8781695141208057757862) (lf 6124985639985762959368) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 117108525703317) (lf 3424633) (lf 8781478938181588418608) (lf 117108525703317)) (node (lf 130304007577741) (lf 7895981168451274506268) (lf 130304007577741) (lf 130304007577741)) (node (lf 40136939708425) (lf 963875879145537600) (lf 40136939708425) (lf 40136939708425)) (node (lf 1958065) (lf 891787498916200456) (lf 1958065) (lf 1958065))) (node (node (lf 88520954912905) (lf 1035922481355735084) (lf 88520954912905) (lf 88520954912905)) (node (lf 1387139475112869908) (lf 9150638988642703196188) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 9003002017000365523092) (lf 1026940568519524428) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16040845503) (lf 7305676342096147333132) (lf 16040845503) (lf 16040845503)))) (node (node (node (lf 1597575) (lf 3522861) (lf 6493992586751244533782) (lf 1597575)) (node (lf 2885984291) (lf 136347495530503) (lf 2885984291) (lf 2885984291)) (node (lf 105016045559979) (lf 963869282075738164) (lf 105016045559979) (lf 105016045559979)) (node (lf 7181492323) (lf 1103489671851704356) (lf 7181492323) (lf 7181492323))) (node (node (lf 253969) (lf 3178841) (lf 6789167521225479897124) (lf 253969)) (node (lf 12416589961) (lf 8412535036313332006936) (lf 12416589961) (lf 12416589961)) (node (lf 5033746499) (lf 8043744286519220420662) (lf 5033746499) (lf 5033746499)) (node (lf 16712016103) (lf 675614716802023432) (lf 16712016103) (lf 16712016103))) (node (node (lf 30238650343447) (lf 774702701744422923) (lf 8560181064089500958776) (lf 30238650343447)) (node (lf 4228243495) (lf 6863008536317934354460) (lf 4228243495) (lf 4228243495)) (node (lf 99740291179273090748661770) (lf 9150548936441364922432) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023635) (lf 6272559594774731063308) (lf 2023635) (lf 2023635))) (node (node (lf 85232590957989897410068490) (lf 981883680853491723) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638441930791) (lf 8486322023603420708908) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804653068487) (lf 9150621005030519259220) (lf 135804653068487) (lf 135804653068487)) (node (lf 3514795) (lf 7305793435686459179020) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 3178809) (lf 7305793441184017317910) (lf 9463472261)) (node (lf 55528894341157) (lf 1117010364392734806) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953559221) (lf 8634031088580233429044) (lf 12953559221) (lf 12953559221)) (node (lf 13134550210374361710628) (lf 1103509464403476536) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1204243) (lf 3375461) (lf 6789194543922755797030) (lf 1204243)) (node (lf 90068884478223274941366282) (lf 83567984574488) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 55531042054213) (lf 8412580091001303466042) (lf 55531042054213) (lf 55531042054213)) (node (lf 1071986469458690250) (lf 738665111585325064) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 963870385950048390) (lf 1035911486239457304) (lf 8560181070686570725444) (lf 963870385950048390)) (node (lf 1369129474381430828) (lf 7822284264148849655836) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 6375989319) (lf 128649974612040) (lf 6375989319) (lf 6375989319)) (node (lf 7986667575) (lf 6493929530858903093260) (lf 7986667575) (lf 7986667575))) (node (node (lf 1279039888305635348) (lf 1026920779659116598) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 135802505322647) (lf 981879282807144492) (lf 135802505322647) (lf 135802505322647)) (node (lf 48933972287513) (lf 9150639029324633423974) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211535) (lf 8559964871516177481748) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1122439) (lf 3227973) (lf 792718202718519322) (lf 1122439)) (node (lf 125906229436549) (lf 6346382606463792283672) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575611) (lf 837769591349788726) (lf 12953575611) (lf 12953575611)) (node (lf 56631493189671) (lf 134706147213400) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 15944596496403) (lf 3506539) (lf 1044926379995103270) (lf 15944596496403)) (node (lf 26941055131685) (lf 8634031073187070640152) (lf 26941055131685) (lf 26941055131685)) (node (lf 47834058006599) (lf 9150539925943575281722) (lf 47834058006599) (lf 47834058006599)) (node (lf 1648378493627121710) (lf 7231952413996934955016) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 48929945329673) (lf 981870486713761803) (lf 48929945329673) (lf 48929945329673)) (node (lf 3557187619) (lf 1026906483658948636) (lf 3557187619) (lf 3557187619)) (node (lf 14430134419) (lf 1117012562409111624) (lf 14430134419) (lf 14430134419)) (node (lf 13872496543862660726840) (lf 6789122472035066576908) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 121506572181645) (lf 1116994971229945914) (lf 121506572181645) (lf 121506572181645)) (node (lf 66524279119897) (lf 8486529189186280128556) (lf 66524279119897) (lf 66524279119897)) (node (lf 122610245066955) (lf 1103463281961631756) (lf 122610245066955) (lf 122610245066955)) (node (lf 3490073) (lf 747678907909849108) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 286731) (lf 3227943) (lf 1044916484390453268) (lf 286731)) (node (lf 87045020344130017658339344) (lf 125353386082376) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 16711688377) (lf 9150422829054728552500) (lf 16711688377) (lf 16711688377)) (node (lf 1827035) (lf 1103490770423824406) (lf 1827035) (lf 1827035))) (node (node (lf 42333143932933) (lf 3539277) (lf 7231979448788838760480) (lf 42333143932933)) (node (lf 12416589991) (lf 7822230218754297856024) (lf 12416589991) (lf 12416589991)) (node (lf 106115691421857) (lf 1116992771199664182) (lf 106115691421857) (lf 106115691421857)) (node (lf 1908841) (lf 666607517547266056) (lf 1908841) (lf 1908841))) (node (node (lf 99516339626117) (lf 3539321) (lf 882802289893998640) (lf 99516339626117)) (node (lf 8707655931444491223180) (lf 6715425576528734748700) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57730333745221) (lf 1053947873035124800) (lf 57730333745221) (lf 57730333745221)) (node (lf 130857723297968) (lf 909801897425715208) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 6789122479188201341064) (lf 819754097288069172) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103915996995733) (lf 810742496027377708) (lf 103915996995733) (lf 103915996995733)) (node (lf 65427317923927) (lf 1117018059967332428) (lf 65427317923927) (lf 65427317923927)) (node (lf 15973728446) (lf 8781415867995595816972) (lf 15973728446) (lf 15973728446)))) (node (node (node (lf 873787397950718084) (lf 3260721) (lf 6789149499130388987926) (lf 873787397950718084)) (node (lf 12013838499) (lf 963886874261880843) (lf 12013838499) (lf 12013838499)) (node (lf 105015911276699) (lf 1053941275965325364) (lf 105015911276699) (lf 105015911276699)) (node (lf 15369789603) (lf 134701315194918) (lf 15369789603) (lf 15369789603))) (node (node (lf 385035) (lf 3359067) (lf 792723700276658212) (lf 385035)) (node (lf 828759099600830600) (lf 837753098406936600) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15235326147) (lf 8634058111277509328950) (lf 15235326147) (lf 15235326147)) (node (lf 1925227) (lf 7305604282303086018568) (lf 1925227) (lf 1925227))) (node (node (lf 84022336846697872777953286) (lf 837753102634795032) (lf 1044936275599753272) (lf 84022336846697872777953286)) (node (lf 11879702695) (lf 7822239228152575868956) (lf 11879702695) (lf 11879702695)) (node (lf 15705137346) (lf 9150566950839874437184) (lf 15705137346) (lf 15705137346)) (node (lf 1728691) (lf 7231790286609372577804) (lf 1728691) (lf 1728691))) (node (node (lf 120409073868947) (lf 1053941277911760948) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638307581975) (lf 864785691287486508) (lf 34638307581975) (lf 34638307581975)) (node (lf 999917328870719638) (lf 9150566962934502342742) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3211529) (lf 7453376395475658784780) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000375941) (lf 3440955) (lf 8191246163922941165590) (lf 10000375941)) (node (lf 12148056227) (lf 1035947767908483083) (lf 12148056227) (lf 12148056227)) (node (lf 12685058205) (lf 8634040095779488186420) (lf 12685058205) (lf 12685058205)) (node (lf 128108474179749) (lf 1103490773510832196) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 82814444134824463330082835) (lf 3506533) (lf 7305739406784581795878) (lf 82814444134824463330082835)) (node (lf 129204361732267) (lf 1026904284635660312) (lf 129204361732267) (lf 129204361732267)) (node (lf 97926681115941660810297348) (lf 102259682246714) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1071985919098699946) (lf 747672310840082440) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 31337759301653) (lf 774704900767711243) (lf 1071964470836396100) (lf 31337759301653)) (node (lf 11879702701) (lf 8486367050803601473564) (lf 11879702701) (lf 11879702701)) (node (lf 5839167571) (lf 1026937269984591944) (lf 5839167571) (lf 5839167571)) (node (lf 16712130743) (lf 7453160222693544607756) (lf 16712130743) (lf 16712130743))) (node (node (lf 88521223397525) (lf 1116992772206690358) (lf 88521223397525) (lf 88521223397525)) (node (lf 9076626847213796245654) (lf 1116987273641525292) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103972048106303450790821912) (lf 1103466580228128776) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3391763) (lf 7305604288900155785236) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1122313) (lf 3211591) (lf 855768597501820954) (lf 1122313)) (node (lf 56628540137507) (lf 702645109585575960) (lf 56628540137507) (lf 56628540137507)) (node (lf 105015911309487) (lf 864791188845625398) (lf 105015911309487) (lf 105015911309487)) (node (lf 128108608643271) (lf 5903588682303826657288) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 46732801155093) (lf 3309935) (lf 7305739408983605051434) (lf 46732801155093)) (node (lf 11068262641749675245580) (lf 9150548914451132366872) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 98530627489893313900199942) (lf 9150611983537613340730) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958123) (lf 8191183105831576469512) (lf 1958123) (lf 1958123))) (node (node (lf 48932092911641) (lf 1116978477548142603) (lf 48932092911641) (lf 48932092911641)) (node (lf 12282405043) (lf 8043735265026314502172) (lf 12282405043) (lf 12282405043)) (node (lf 1744981) (lf 1053968763756265544) (lf 1744981) (lf 1744981)) (node (lf 1121531563521933496) (lf 720652912099065868) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8117414157133615939724) (lf 105558217064459) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115288719541) (lf 6863008549512073887796) (lf 106115288719541) (lf 106115288719541)) (node (lf 999920078253867162) (lf 1103475376589717516) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244315) (lf 7453250299084138692628) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 548899) (lf 3162411) (lf 693636811892932630) (lf 548899)) (node (lf 10625612834976674545680) (lf 136347495497739) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 1531963) (lf 7896071253637961613364) (lf 1531963) (lf 1531963)) (node (lf 14967087265) (lf 1103472079396962336) (lf 14967087265) (lf 14967087265))) (node (node (lf 81000834017453136196747268) (lf 3473749) (lf 7453367399271520305184) (lf 81000834017453136196747268)) (node (lf 15637880999) (lf 8486313005409049673752) (lf 15637880999) (lf 15637880999)) (node (lf 869299194305118384) (lf 1053942375476985910) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 66527500738633) (lf 5682272789415183171592) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 6641530511650192507012) (lf 3383707) (lf 1044931877553242160) (lf 6641530511650192507012)) (node (lf 1433647) (lf 810733699934355484) (lf 1433647) (lf 1433647)) (node (lf 12101532535098123534404) (lf 8412670166292385923136) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 811059) (lf 1071931485487562760) (lf 811059) (lf 811059))) (node (node (lf 828750302635278472) (lf 864790088797028363) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 103915996881045) (lf 8633886968994110799916) (lf 103915996881045) (lf 103915996881045)) (node (lf 65427317907479) (lf 8634040113371674230868) (lf 65427317907479) (lf 65427317907479)) (node (lf 3187075) (lf 792710506137124876) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 3424565) (lf 7305676347593705472022) (lf 2483101701)) (node (lf 15235080355) (lf 1053958870097805396) (lf 15235080355) (lf 15235080355)) (node (lf 855787295844221082) (lf 981883680853688372) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15772442819) (lf 1103483075587145776) (lf 15772442819) (lf 15772442819))) (node (node (lf 1433735) (lf 3490139) (lf 8560118002699601379364) (lf 1433735)) (node (lf 1044936280432230536) (lf 864774696439644184) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 14161633475) (lf 9150611981338590085174) (lf 14161633475) (lf 14161633475)) (node (lf 1630363545428901930) (lf 7231844327605877866504) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 84023517546408279781031942) (lf 83571943997464) (lf 7305793463174249873470) (lf 84023517546408279781031942)) (node (lf 12819226795) (lf 8633895967397272535068) (lf 12819226795) (lf 12819226795)) (node (lf 42336231399437) (lf 8634112159970596012096) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007253) (lf 8191020978444014092300) (lf 2007253) (lf 2007253))) (node (node (lf 981886983818403986) (lf 864791188308672519) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 93696104703966975552176150) (lf 8043645201829859950636) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798001593970114710) (lf 9150639020528540401750) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326217) (lf 8560199054298754662412) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221666949) (lf 3162431) (lf 999881586957287446) (lf 13221666949)) (node (lf 125906229436579) (lf 1117012562409111563) (lf 125906229436579) (lf 125906229436579)) (node (lf 35738356244535) (lf 8486529193584326639668) (lf 35738356244535) (lf 35738356244535)) (node (lf 9003074083391570215076) (lf 1103509465208782916) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 14161191059) (lf 3457383) (lf 8560118003799113007142) (lf 14161191059)) (node (lf 129205167055019) (lf 954846689524023320) (lf 129205167055019) (lf 129205167055019)) (node (lf 125358554259650) (lf 1026922976333332538) (lf 125358554259650) (lf 125358554259650)) (node (lf 1941733) (lf 7305676339897124077576) (lf 1941733) (lf 1941733))) (node (node (lf 48930482233367) (lf 819740897712504843) (lf 1044943972181147718) (lf 48930482233367)) (node (lf 12953460911) (lf 954848888547246108) (lf 12953460911) (lf 12953460911)) (node (lf 6107586627) (lf 981902372551442504) (lf 6107586627) (lf 6107586627)) (node (lf 16577781975) (lf 6125012663782550487052) (lf 16577781975) (lf 16577781975))) (node (node (lf 103914386186389) (lf 102263641669690) (lf 103914386186389) (lf 103914386186389)) (node (lf 35737953558581) (lf 8043735273822407524396) (lf 35737953558581) (lf 35737953558581)) (node (lf 1558297154224275530) (lf 1103483072902791176) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293461) (lf 7231844334202947633172) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9740205138888510980100) (lf 3342663) (lf 7305649331493499338784) (lf 9740205138888510980100)) (node (lf 10847144912193109417990) (lf 8633778871607937433624) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 864796144299327662) (lf 8043645207327418089526) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 128108608413863) (lf 7231754255613330292744) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 83418980840614172431630340) (lf 3391859) (lf 7305793452179133595690) (lf 83418980840614172431630340)) (node (lf 1351106279510409228) (lf 9150620972045170425880) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 98531217821735768159698950) (lf 954868679756546112) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943847) (lf 7305766411889671651336) (lf 16040943847) (lf 16040943847))) (node (node (lf 84628054252200188107210760) (lf 864785690750451719) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12550856883) (lf 9150539909450900865052) (lf 12550856883) (lf 12550856883)) (node (lf 12544182333624451366932) (lf 981901273039798348) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2007229) (lf 738667310608580620) (lf 2007229) (lf 2007229))) (node (node (lf 2214846487) (lf 981890280943468608) (lf 2214846487) (lf 2214846487)) (node (lf 12953526455) (lf 7822239241346715402292) (lf 12953526455) (lf 12953526455)) (node (lf 14832853205) (lf 1103469879568367636) (lf 14832853205) (lf 14832853205)) (node (lf 3440925) (lf 7305739396888977145876) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335429) (lf 3375405) (lf 7305631311597431685142) (lf 1335429)) (node (lf 12953329817) (lf 125351037075467) (lf 12953329817) (lf 12953329817)) (node (lf 1414164371814629402) (lf 8633941016587685855284) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1859683) (lf 134700912541728) (lf 1859683) (lf 1859683))) (node (node (lf 11543879812) (lf 3408215) (lf 8560181050895361425440) (lf 11543879812)) (node (lf 15637815461) (lf 819738699897421848) (lf 15637815461) (lf 15637815461)) (node (lf 869298094524989600) (lf 8412670160794827784246) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15638257893) (lf 6789077433839769534472) (lf 15638257893) (lf 15638257893))) (node (node (lf 7822230220957683957892) (lf 126452897726475) (lf 882806687940509752) (lf 7822230220957683957892)) (node (lf 7449485359) (lf 8412526031313100505116) (lf 7449485359) (lf 7449485359)) (node (lf 58829174317131) (lf 8043744292016778559552) (lf 58829174317131) (lf 58829174317131)) (node (lf 2007267) (lf 5682263784414951669772) (lf 2007267) (lf 2007267))) (node (node (lf 32437539397651) (lf 954862086109429812) (lf 32437539397651) (lf 32437539397651)) (node (lf 9002857884217955877012) (lf 819749695282135084) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215052822) (lf 8486529211176512684116) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3260675) (lf 8781478918390379118604) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630618117) (lf 3359031) (lf 7453313350578433622038) (lf 4630618117)) (node (lf 1351717) (lf 981902375571374166) (lf 1351717) (lf 1351717)) (node (lf 12953559227) (lf 7896161325630509187124) (lf 12953559227) (lf 12953559227)) (node (lf 57731139264581) (lf 1103486374658949176) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 3288473613) (lf 3277151) (lf 891802892078989348) (lf 3288473613)) (node (lf 58827831877675) (lf 8412580072309605793816) (lf 58827831877675) (lf 58827831877675)) (node (lf 46734143692867) (lf 864793387868880954) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407546245291) (lf 8560009900915381501960) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 819738705199775878) (lf 963853892201398296) (lf 1044939574134636606) (lf 819738705199775878)) (node (lf 16040583343) (lf 8486340029205837201436) (lf 16040583343) (lf 16040583343)) (node (lf 182524098150412) (lf 117653516157000) (lf 182524098150412) (lf 182524098150412)) (node (lf 8121147479) (lf 5903633720499123699724) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143888236557) (lf 100064618446902) (lf 18143888236557) (lf 18143888236557)) (node (lf 101717107859607) (lf 9150449846254446313516) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882121) (lf 9150639022727563657306) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260685) (lf 5903633724897170210836) (lf 3260685) (lf 3260685)))) (node (node (node (lf 73735) (lf 3350935) (lf 7305631313796454940698) (lf 73735)) (node (lf 12148056197) (lf 1117019160485757030) (lf 12148056197) (lf 12148056197)) (node (lf 11732417495893667069982) (lf 9150620987438333214772) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 61029942616135) (lf 1103509465343000646) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 12013756563) (lf 3359083) (lf 882796792335859750) (lf 12013756563)) (node (lf 1053944579064430763) (lf 7896161310237346398232) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1026937276495052932) (lf 1026922976333365306) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61030076833871) (lf 7231916385199915925512) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 18143619751945) (lf 954848891969896476) (lf 999910174259609674) (lf 18143619751945)) (node (lf 1581233) (lf 1035913683047874588) (lf 1581233) (lf 1581233)) (node (lf 14295916739) (lf 1117010363385823304) (lf 14295916739) (lf 14295916739)) (node (lf 8121032793) (lf 7305604284502109274124) (lf 8121032793) (lf 8121032793))) (node (node (lf 103914654638229) (lf 981886979388424203) (lf 103914654638229) (lf 103914654638229)) (node (lf 66524816023607) (lf 8043744281021662281772) (lf 66524816023607) (lf 66524816023607)) (node (lf 12765570287405265141786) (lf 134699301928968) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3277079) (lf 6272631656766815633428) (lf 3277079) (lf 3277079)))) (node (node (node (lf 83572078723204) (lf 3162443) (lf 6789167519026456641568) (lf 83572078723204)) (node (lf 15503581351) (lf 7822194189957278826520) (lf 15503581351) (lf 15503581351)) (node (lf 4362592313) (lf 9150449851752004452406) (lf 4362592313) (lf 4362592313)) (node (lf 135805726941351) (lf 8559919828922833928200) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 99516339626131) (lf 3539315) (lf 1044928579018358826) (lf 99516339626131)) (node (lf 130303739125925) (lf 7084324429206577840156) (lf 130303739125925) (lf 130303739125925)) (node (lf 126458200121478) (lf 1035933474257174592) (lf 126458200121478) (lf 126458200121478)) (node (lf 16040960233) (lf 882780299661443080) (lf 16040960233) (lf 16040960233))) (node (node (lf 101715094462613) (lf 94563100622859) (lf 101715094462613) (lf 101715094462613)) (node (lf 12550824083) (lf 8634103132980131954716) (lf 12550824083) (lf 12550824083)) (node (lf 121510330671253) (lf 1117009263874179148) (lf 121510330671253) (lf 121510330671253)) (node (lf 134156258083004) (lf 7305658327697637818380) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 4228112411) (lf 1035933476472012864) (lf 4228112411) (lf 4228112411)) (node (lf 16711622839) (lf 8486322028001467220020) (lf 16711622839) (lf 16711622839)) (node (lf 14832803997) (lf 1103483073708097556) (lf 14832803997) (lf 14832803997)) (node (lf 3178785) (lf 855765298966937620) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 548869) (lf 3227941) (lf 8191246162823429537812) (lf 548869)) (node (lf 1318945) (lf 116553870278663) (lf 1318945) (lf 1318945)) (node (lf 16711622837) (lf 837768491838160948) (lf 16711622837) (lf 16711622837)) (node (lf 1576312102153994270) (lf 1103509461987557396) (lf 1576312102153994270) (lf 1576312102153994270))) (node (node (lf 1155085) (lf 3440973) (lf 792721501253402656) (lf 1155085)) (node (lf 12416508069) (lf 7084360455804573614104) (lf 12416508069) (lf 12416508069)) (node (lf 4362543153) (lf 1026920777310076982) (lf 4362543153) (lf 4362543153)) (node (lf 9076843046387410583718) (lf 6789068426640514777096) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 99516071190661) (lf 3449251) (lf 855780692129726512) (lf 99516071190661)) (node (lf 130303739076749) (lf 8486276978811053899804) (lf 130303739076749) (lf 130303739076749)) (node (lf 57730333745223) (lf 981890277923455040) (lf 57730333745223) (lf 57730333745223)) (node (lf 1941737) (lf 8191246156226359771144) (lf 1941737) (lf 1941737))) (node (node (lf 101715631349909) (lf 1053936877918584843) (lf 101715631349909) (lf 101715631349909)) (node (lf 1387137825643986964) (lf 6715425585324827770924) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1098999269653250196) (lf 1035947767908483148) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16510730462) (lf 7453250294686092181516) (lf 16510730462) (lf 16510730462)))) (node (node (node (lf 1335443) (lf 3178801) (lf 7305649325995941199894) (lf 1335443)) (node (lf 2886000675) (lf 136348502523980) (lf 2886000675) (lf 2886000675)) (node (lf 105016045559963) (lf 981883680853655604) (lf 105016045559963) (lf 105016045559963)) (node (lf 15504023779) (lf 134701180977188) (lf 15504023779) (lf 15504023779))) (node (node (lf 385041) (lf 3227993) (lf 7453250307880231714852) (lf 385041)) (node (lf 15637881009) (lf 8633895965198249279512) (lf 15637881009) (lf 15637881009)) (node (lf 13356277955) (lf 8486466144289054965814) (lf 13356277955) (lf 13356277955)) (node (lf 16712016101) (lf 8191029983444245594120) (lf 16712016101) (lf 16712016101))) (node (node (lf 47830836387863) (lf 810731504870522904) (lf 8781541992974418231352) (lf 47830836387863)) (node (lf 7449468967) (lf 7084369465202851627036) (lf 7449468967) (lf 7449468967)) (node (lf 99740291233317385788735498) (lf 8412697187890150195264) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023603) (lf 6493920523659648335884) (lf 2023603) (lf 2023603))) (node (node (lf 102814874558611) (lf 1026919677798285323) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638441930775) (lf 9150404810258172526636) (lf 34638441930775) (lf 34638441930775)) (node (lf 122609976533143) (lf 9150639019429028773972) (lf 122609976533143) (lf 122609976533143)) (node (lf 3547567) (lf 7453367388276404027404) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3277113) (lf 7453367393773962166294) (lf 10000343173)) (node (lf 10773132750418740527108) (lf 1117010363385823243) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953559213) (lf 9150539922645040398388) (lf 12953559213) (lf 12953559213)) (node (lf 1603336999258325028) (lf 1103489673596534846) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1543675923) (lf 3391845) (lf 8781442903887011250214) (lf 1543675923)) (node (lf 90068884532267570048622602) (lf 954846689523990552) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 55531042086981) (lf 8486367067296275890234) (lf 55531042086981) (lf 55531042086981)) (node (lf 1071986469458690218) (lf 6789149491433807593480) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1253401) (lf 1116976278524854279) (lf 8781541999571487998020) (lf 1253401)) (node (lf 1369121227842879504) (lf 7896071240443822080028) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 7449731143) (lf 136347495530568) (lf 7449731143) (lf 7449731143)) (node (lf 2040055) (lf 6789077436038792790028) (lf 2040055) (lf 2040055))) (node (node (lf 1279039888305635340) (lf 1026920777309929483) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 7010591510958326464662) (lf 1026915279751938092) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426865689) (lf 1103458883646619656) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244303) (lf 6125012668180596998164) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1237127) (lf 3293509) (lf 7231979445490303877146) (lf 1237127)) (node (lf 8412526040113556504708) (lf 6641530511643681980440) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691372719) (lf 7822257256844736544822) (lf 106115691372719) (lf 106115691372719)) (node (lf 61029808136231) (lf 5460866824533992112136) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 46732801122323) (lf 3539307) (lf 6789194546121779052586) (lf 46732801122323)) (node (lf 26941055131661) (lf 9150539907251877609496) (lf 26941055131661) (lf 26941055131661)) (node (lf 56630151028807) (lf 9150548933142830039098) (lf 56630151028807) (lf 56630151028807)) (node (lf 1648378493358686254) (lf 7305739390291907379208) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 48932092846101) (lf 1026906483658555403) (lf 48932092846101) (lf 48932092846101)) (node (lf 3557187603) (lf 1035913683047907356) (lf 3557187603) (lf 3557187603)) (node (lf 14698569923) (lf 1035953265466703944) (lf 14698569923) (lf 14698569923)) (node (lf 136905708437736) (lf 7231844329804901122060) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 6936696433977169445004) (lf 1116994970222805003) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 66524816023577) (lf 9150611975841031946284) (lf 66524816023577) (lf 66524816023577)) (node (lf 122610245066907) (lf 1103466580496564236) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522841) (lf 8781397857995132813332) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 548875) (lf 3260711) (lf 1071938082557329428) (lf 548875)) (node (lf 10625473221738958618640) (lf 126452897726536) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 136902151184537) (lf 864790089333997620) (lf 136902151184537) (lf 136902151184537)) (node (lf 1827031) (lf 134700241453078) (lf 1827031) (lf 1827031))) (node (node (lf 42334217805837) (lf 3375445) (lf 7305766425083811184672) (lf 42334217805837)) (node (lf 11879637129) (lf 7896017195049270280216) (lf 11879637129) (lf 11879637129)) (node (lf 106115691389089) (lf 954863182198439990) (lf 106115691389089) (lf 106115691389089)) (node (lf 66527500755045) (lf 8191020976244990836744) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 117108525670533) (lf 3187075) (lf 891809489148756016) (lf 117108525670533)) (node (lf 8707709976289488486540) (lf 6862999529118679597084) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933166948361) (lf 1116998268757835840) (lf 48933166948361) (lf 48933166948361)) (node (lf 974931) (lf 8560199052099731406856) (lf 974931) (lf 974931))) (node (node (lf 720660063086346376) (lf 819754091852234763) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 99517816152213) (lf 7822230229749414133804) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232775720983) (lf 1053968763756265548) (lf 52232775720983) (lf 52232775720983)) (node (lf 135255903944894) (lf 6789194529629104635916) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 1089541) (lf 3309873) (lf 7305658333195195957270) (lf 1089541)) (node (lf 15235063971) (lf 981901273039798283) (lf 15235063971) (lf 15235063971)) (node (lf 105015911211163) (lf 1116991671688036404) (lf 105015911211163) (lf 105015911211163)) (node (lf 15772475619) (lf 1103478677137915946) (lf 15772475619) (lf 15772475619))) (node (node (lf 647199) (lf 3391835) (lf 8560081973902582349860) (lf 647199)) (node (lf 1044936280432230564) (lf 8412553050711841521688) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 13624729795) (lf 9150566945342316298294) (lf 13624729795) (lf 13624729795)) (node (lf 61030076604459) (lf 693629115311538184) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 84023517438318590189256710) (lf 837753097467133963) (lf 1071957873766629432) (lf 84023517438318590189256710)) (node (lf 12819243183) (lf 7896026204447548293148) (lf 12819243183) (lf 12819243183)) (node (lf 15705260235) (lf 8486529200181396406336) (lf 15705260235) (lf 15705260235)) (node (lf 1108019663920054450) (lf 7305577262904345001996) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 102265051635858) (lf 1053941275965161483) (lf 102265051635858) (lf 102265051635858)) (node (lf 93694038668630720082395158) (lf 864785691555921964) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108007568553951382) (lf 8486529212276024311894) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3227913) (lf 891789697939456012) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074117765) (lf 3473723) (lf 8560181045397803286550) (lf 11074117765)) (node (lf 15369281699) (lf 1053962168632688730) (lf 15369281699) (lf 15369281699)) (node (lf 12684992669) (lf 9150548929844295155764) (lf 12684992669) (lf 12684992669)) (node (lf 9003074085041039229124) (lf 1103492972534120516) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 10134659219) (lf 3539301) (lf 7453313359374526644262) (lf 10134659219)) (node (lf 129204227498147) (lf 1035911484024619032) (lf 129204227498147) (lf 129204227498147)) (node (lf 97926681115943859833552900) (lf 954865381221662778) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1941739) (lf 8191102041038283653128) (lf 1941739) (lf 1941739))) (node (node (lf 48929945346069) (lf 810733703893778460) (lf 909835982286176326) (lf 48929945346069)) (node (lf 11879702701) (lf 8633941003393546321948) (lf 11879702701) (lf 11879702701)) (node (lf 6107603027) (lf 1035944469373550664) (lf 6107603027) (lf 6107603027)) (node (lf 2023655) (lf 675616915825278988) (lf 2023655) (lf 2023655))) (node (node (lf 88521223397517) (lf 1116992771199516683) (lf 88521223397517) (lf 88521223397517)) (node (lf 9076653869361651826838) (lf 954857684640301100) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691900403601495359512) (lf 1103469878763061256) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3178773) (lf 693635712381304852) (lf 3178773) (lf 3178773)))) (node (node (node (lf 40133852209157) (lf 3227975) (lf 7305793443383040573466) (lf 40133852209157)) (node (lf 10846928735012479320070) (lf 7822122132363240767512) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12819325111) (lf 864791189114060854) (lf 12819325111) (lf 12819325111)) (node (lf 131407277777095) (lf 6051162634893771505672) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 46732801187861) (lf 3342703) (lf 7453313361573549899818) (lf 46732801187861)) (node (lf 1351106279510458404) (lf 9150566928849641881624) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 98531217785703672605851654) (lf 9150620990736868098106) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943791) (lf 8560117987306438590472) (lf 16040943791) (lf 16040943791))) (node (node (lf 48932092846089) (lf 810742494416699403) (lf 48932092846089) (lf 48932092846089)) (node (lf 12550840499) (lf 8412670146501176623132) (lf 12550840499) (lf 12550840499)) (node (lf 48933972254741) (lf 1117019159478976584) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905574121656) (lf 8560009903114404757516) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 8117414155484147122316) (lf 954868683179196480) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12416639157) (lf 7084369478396991160372) (lf 12416639157) (lf 12416639157)) (node (lf 999920078253801626) (lf 1103478675124649996) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293467) (lf 765693306419363860) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195179) (lf 6051252714582900473878) (lf 77978150488493595035746308)) (node (lf 106113677893785) (lf 116557292929100) (lf 106113677893785) (lf 106113677893785)) (node (lf 34638576050203) (lf 8043645206227906461748) (lf 34638576050203) (lf 34638576050203)) (node (lf 1826977) (lf 1103478676466827296) (lf 1826977) (lf 1826977))) (node (node (lf 95118293049477) (lf 3490133) (lf 882793493800976416) (lf 95118293049477)) (node (lf 15637733513) (lf 8633886957998994522136) (lf 15637733513) (lf 15637733513)) (node (lf 869299194305118368) (lf 1116992771199696950) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1621353597059760200) (lf 5903633718300100444168) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7822122132367603810436) (lf 83571943604235) (lf 7305766438277950718008) (lf 7822122132367603810436)) (node (lf 3288719403) (lf 7822230220953321111580) (lf 3288719403) (lf 3288719403)) (node (lf 99135754527523827993837576) (lf 8486457142587358347328) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 679987) (lf 8560289124092278980616) (lf 679987) (lf 679987))) (node (node (lf 828750302635262088) (lf 98965106786356) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 9002857885867424759972) (lf 9150395803058917769260) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151174) (lf 9150548947436481200212) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195139) (lf 8560081960708442816524) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630585349) (lf 3473717) (lf 765694405930991638) (lf 4630585349)) (node (lf 12013887651) (lf 1053958868151468043) (lf 12013887651) (lf 12013887651)) (node (lf 855787295844155546) (lf 1035926877187440692) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15772442787) (lf 1103486374122078256) (lf 15772442787) (lf 15772442787))) (node (node (lf 1425542) (lf 3539291) (lf 8781478931584518651940) (lf 1425542)) (node (lf 1044936280432214152) (lf 7822284261949826400280) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 15235375299) (lf 8634112154473037873206) (lf 15235375299) (lf 15235375299)) (node (lf 1630361895557480490) (lf 7305631303900850290696) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 100615582834835) (lf 83571944030232) (lf 882809986475393086) (lf 100615582834835)) (node (lf 16040452267) (lf 9150404801462079504412) (lf 16040452267) (lf 16040452267)) (node (lf 182524098199620) (lf 9150620994035402981440) (lf 182524098199620) (lf 182524098199620)) (node (lf 2007221) (lf 8559955859918876213260) (lf 2007221) (lf 2007221))) (node (node (lf 119859250946194) (lf 864791193073483830) (lf 119859250946194) (lf 119859250946194)) (node (lf 93696104730989123407757334) (lf 8412580083304722071596) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106603593) (lf 8486529214475047567450) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178765) (lf 8781559983183671934988) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221798021) (lf 3244351) (lf 1044917583902081046) (lf 13221798021)) (node (lf 12148121765) (lf 1053967664244621323) (lf 12148121765) (lf 12148121765)) (node (lf 34638576148511) (lf 8634103146174271488052) (lf 34638576148511) (lf 34638576148511)) (node (lf 9003074085041038983332) (lf 1103512763743715396) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10403111059) (lf 3178857) (lf 8781478932684030279718) (lf 10403111059)) (node (lf 129205167022243) (lf 963853888912982040) (lf 129205167022243) (lf 129205167022243)) (node (lf 116561454579844) (lf 1035930175722291258) (lf 116561454579844) (lf 116561454579844)) (node (lf 1941677) (lf 7453250292487068925960) (lf 1941677) (lf 1941677))) (node (node (lf 31337759301641) (lf 837755296490422283) (lf 1071965570348023878) (lf 31337759301641)) (node (lf 12953460909) (lf 963856087936204828) (lf 12953460909) (lf 12953460909)) (node (lf 6107586579) (lf 1026938369496236104) (lf 6107586579) (lf 6107586579)) (node (lf 16577781943) (lf 6272586616372495335436) (lf 16577781943) (lf 16577781943))) (node (node (lf 103914386186381) (lf 102259413696523) (lf 103914386186381) (lf 103914386186381)) (node (lf 31339772813337) (lf 8486457131592242069548) (lf 31339772813337) (lf 31339772813337)) (node (lf 1558297154224275482) (lf 1103489669972656136) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162391) (lf 7305631310497920057364) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9740205143286557491204) (lf 3408201) (lf 6789149504627947126816) (lf 9740205143286557491204)) (node (lf 88859811120685952352403462) (lf 9150287705672744402968) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1581121) (lf 8412580088802280210486) (lf 1581121) (lf 1581121)) (node (lf 131407143526599) (lf 7305541231908302716936) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 86321931657363) (lf 3424627) (lf 7453367404769078444074) (lf 86321931657363)) (node (lf 97318390292645) (lf 9150638986443679940632) (lf 97318390292645) (lf 97318390292645)) (node (lf 127008023044291) (lf 963875879145504832) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407411994799) (lf 855758701897170952) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 84628054252200188107194376) (lf 864785695515344940) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12282388643) (lf 9150548916650155622428) (lf 12282388643) (lf 12282388643)) (node (lf 1531270608053633044) (lf 1026937269984591948) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1941725) (lf 8560027917512914272268) (lf 1941725) (lf 1941725))) (node (node (lf 4228128799) (lf 981890277923356683) (lf 4228128799) (lf 4228128799)) (node (lf 106115288719513) (lf 7896026217641687826484) (lf 106115288719513) (lf 106115288719513)) (node (lf 14832853149) (lf 1103472078591655956) (lf 14832853149) (lf 14832853149)) (node (lf 3473693) (lf 7453313349478921994260) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597573) (lf 3440941) (lf 720658409657204758) (lf 1597573)) (node (lf 105563922071704) (lf 126452897726540) (lf 105563922071704) (lf 105563922071704)) (node (lf 1414164371814563866) (lf 9150449850652492824628) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6913040483) (lf 1103475378200330276) (lf 6913040483) (lf 6913040483))) (node (node (lf 11544002701) (lf 3424599) (lf 1044923081460219936) (lf 11544002701)) (node (lf 12416491657) (lf 819738700165857304) (lf 12416491657) (lf 12416491657)) (node (lf 1597507) (lf 8486457137089800208438) (lf 1597507) (lf 1597507)) (node (lf 15638257893) (lf 7231799291609604079624) (lf 15638257893) (lf 15638257893))) (node (node (lf 7822230220957885309060) (lf 702645113813434392) (lf 8781532985775163473976) (lf 7822230220957885309060)) (node (lf 3154468903) (lf 8486313007608072929308) (lf 3154468903) (lf 3154468903)) (node (lf 58829979623499) (lf 8412679173491640680512) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007251) (lf 5903624713299868942348) (lf 2007251) (lf 2007251))) (node (node (lf 50031738724379) (lf 954862082686615563) (lf 50031738724379) (lf 50031738724379)) (node (lf 9002857885867424645268) (lf 7822239236948668891180) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122609976631495) (lf 8634103163766457532500) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293443) (lf 7231979437793722482700) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483200005) (lf 3408183) (lf 828744800714293270) (lf 2483200005)) (node (lf 29140078338083) (lf 1026938369496236043) (lf 29140078338083) (lf 29140078338083)) (node (lf 12685107381) (lf 8043735278220454035508) (lf 12685107381) (lf 12685107381)) (node (lf 57731139018789) (lf 1103489673193881656) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 2214731785) (lf 3318163) (lf 999889283538681892) (lf 2214731785)) (node (lf 58827831894059) (lf 8486367048604578218008) (lf 58827831894059) (lf 58827831894059)) (node (lf 55530236715075) (lf 7822284280641524072506) (lf 55530236715075) (lf 55530236715075)) (node (lf 131407411962059) (lf 6272631650169745866760) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 963853893275631750) (lf 981868290710913048) (lf 7453376426261984362564) (lf 963853893275631750)) (node (lf 8781505959783715651750) (lf 9150422815860589019164) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5302214727) (lf 119852807848008) (lf 5302214727) (lf 5302214727)) (node (lf 8121147447) (lf 6051207673089068548108) (lf 8121147447) (lf 8121147447))) (node (node (lf 15944730714125) (lf 954863182198259723) (lf 15944730714125) (lf 15944730714125)) (node (lf 135802102669463) (lf 94563100852268) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106505241) (lf 8634112179761805312100) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293453) (lf 6789077440436839301140) (lf 3293453) (lf 3293453)))) (node (node (node (lf 188423) (lf 3547567) (lf 720660608680460314) (lf 188423)) (node (lf 15369412773) (lf 1117019159478976523) (lf 15369412773) (lf 15369412773)) (node (lf 11732412989545260630046) (lf 9150639001836842729524) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 61029942616103) (lf 134703731114058) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 14161240211) (lf 3391851) (lf 891803991590617126) (lf 14161240211)) (node (lf 1053944578930204834) (lf 8043735262827291246616) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 125358554259588) (lf 1035930175722324026) (lf 125358554259588) (lf 125358554259588)) (node (lf 61030076833839) (lf 7305703361494888349704) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 31338296188949) (lf 954848888546885643) (lf 1044946171204403274) (lf 31338296188949)) (node (lf 1466419) (lf 1053928081825792028) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 1026940568519524424) (lf 14295916691) (lf 14295916691)) (node (lf 8121032761) (lf 7453178237092054122508) (lf 8121032761) (lf 8121032761))) (node (node (lf 121506840682645) (lf 1026922976333217803) (lf 121506840682645) (lf 121506840682645)) (node (lf 66524279136281) (lf 9150548925446248644652) (lf 66524279136281) (lf 66524279136281)) (node (lf 122610379350219) (lf 1103503963624030216) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293463) (lf 6493992585651732906004) (lf 3293463) (lf 3293463)))) (node (node (node (lf 106507) (lf 3195211) (lf 7305676353091263610912) (lf 106507)) (node (lf 15503646887) (lf 7895981166252251250712) (lf 15503646887) (lf 15503646887)) (node (lf 35738356162593) (lf 100060658991158) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143297191) (lf 5534689829625983565832) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 117108525670547) (lf 3252619) (lf 7231952435987167510576) (lf 117108525670547)) (node (lf 97318390243469) (lf 774704902646890524) (lf 97318390243469) (lf 97318390243469)) (node (lf 1035945575395639430) (lf 1053947873035092032) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1958125) (lf 8191237149027105013768) (lf 1958125) (lf 1958125))) (node (node (lf 88520954929289) (lf 954857684640038923) (lf 88520954929289) (lf 88520954929289)) (node (lf 6863008549520194945170) (lf 9150611967044938924060) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1098999269653364932) (lf 1035945568885194828) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577847519) (lf 7453232280287582666764) (lf 16577847519) (lf 16577847519))) (node (node (lf 6375596059) (lf 1035933474257109003) (lf 6375596059) (lf 6375596059)) (node (lf 136901614297241) (lf 8633895980591412068404) (lf 136901614297241) (lf 136901614297241)) (node (lf 1826911) (lf 1103486372243030036) (lf 1826911) (lf 1826911)) (node (lf 3211553) (lf 7305793440084505690132) (lf 3211553) (lf 3211553)))))))
set_option maxRecDepth 524288 in
private def p39431 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbcc960c837104323c4410445b921e215422d52518182494295fc6290d954af6223830a83d3019c0bf813c83cf07a43bd81e6a5771d2c3b3434986360d2291dc067030604f21a4c0c30691205e91d8816a5730b8c1a3527783fa01841d69276869311fc1a444ff80d613fa42bc7db10ad494e92982c4a50b1bb43c6485b917e216a933c0c102ae4862408c32500c207f493392848fdf1fbc40852b78ef61252904c32503fa105c904845f101b203447f8856a56b080490c47e9921e1fa2916d209057a48b2959c0c7029204b2958c02909b94abe068802c8f93012c8bd427180c209c2059c7c901654ab61a980b6a4cf499c42b52ab80ba48ba954c47f04194a9e0419256a54b21ac3d5519d80ba4672951c3fb07914a86034867509f94a7e33488f511a54a762529288a46f48dc059529b863e482294cc86d10ff244443f5297865602da3e1c05d01661f0c48787ab00ea00149065239816648e4097529580d20cb405b529380ba001c03a5291875a4862947c3ad24ad46761a5919d24114a3605987c3121e1eac03a528b80ba054409752898d5e149a3cdc50b00ba1e6a943c7c301654836906827091eb244c47a8718a50701749415285882e116203cc05d00f14a0e01a8070a503054405f8319243148fe23f834aa433017491f88bf102209bc0088005243148fe02e87b30fbe48fa91bd23704e921664758858a4ff1f6c3f65221802e02cc9108796903722fc40d486591fe219243ac85d10e91fbe45f87eea3fb47f493147c58f8a02ca911c4170166488c0d0527d8f22331293dd25b041949e692c87baa4ef032c09642c3882e0b0a93ac0830585212e489884aa4e7114c92a5271903622fc3df526f969e1e445c2526d85fe493253aca75152e31140758b2094eb29d407480ed16e529d657280ef14e922be48988ae920b241c48247cb8f9602ca448c913112149ae1b18384a3370d8c20e4815902a466c1a1526987ea1252933c8ff101a4822932c21b0931498e1b183828fa31f4448887aca4c3019c1dd813ca4ab0d8c92a525f921e205292ec8ff1019496e400925991fe1eba928c06124a1495e02f80b3247204d292ac383046a1072424c9151091494e40b923b068d01f6023807ca4a300cc03847b992221ee2413c827068d493e32191d38e32474c462524d809e0262920c08300c2089c92082c51016492e4888816a46f48dc406524984361272918c061248121be05980930f86243c3db4809817a0bac1a347a1808a02623cac80910221e543d087ab10e648c23e3c7c701651e6e05987c30f8e1e543cd87ab10de48c69188074a48f02cc27787c7248b23fc4375243902222fc4395241844e09c291fc071000604b291ec09106861ee491dc911105148d691a80b28fb723fc3ed52398fb648de47f87c6a46b1f248ca812ca4670d24417c7a1105d48c600384ee8faf243c3eb522f80e2481605992050f5548b68ce8342a42b4854404522b83f604b2914c4850685489e48788088fd724443f5486b921e21aa912c0b324471fac910c9110f89487e3fe820ea43b0184242826f041a202448787fca437033c09e47dd8fba23ac4075219825a01c490bc7d7242b243c3d552138ffe484648887d0a3a72454479516fa2de474c470520f8f42204246fc91311bd483640880b30f421f2a905c33505b94826113826ea40f035c0db48278166209c902c90f0f8547c60268098a343097c8d048438de21e223d3c7a7108508d68f88848846708cc11a872ea40704e41e65201833e07128ffc38523fb240c419c913106547e639b91f8a3f71d042748596a3f30db41cc476b8e9a1cc41fc876aa3ef08b401651f58886040c8fa483d922a20f28fac73106de10241cc51f38e6a15642fe81050b0147c648a8830a3df1cd41b7810b073147b62a78572a3d704a41d951db8e621d1c8ed48f791ee1c628f4c7f51127241c44948ad915a24543f847e58e8e1e223b4c7310d561da23d2c7a50fc9103620691888f531ea445685d4a3cf175c20e91e5916a230c42851e38ae217548f0c88f23bf245445646a18e621a828eec73123b71aac3b351d98252412a8ebc5d723ab1c6445891d3920e23da8e8c597239f223c44dc91511351a863508766a39b10d421b837b05b5472e8e1872ea3930e148e3c7f5106b241c41a51c586aa02da8e1c027005218e28e0c239066e0b6a8dfc4490ef946f619a82d8a3770ccc16d51b98b6e46de2a68570a36b006c01484d6a3673ea4175910ca36310d421c91af845646b619a82daa35708ac17d82d8a353119421a51a78b4e167c07051a5895e14aa8d1c4af0a65468639b8401088a0e5a8cfc347233b20248cdc90f104d4666220843889f7111c3be44f980d613ec3aa84f880fb01940c2807ca32f21c48cac8eb0fb9464e27d91918cda19cc397422f887e0dbc1cb422d845a08bc39745ad8eaa16b48c7c06b09f5463603584f8a31703542b548b9921e22e23b7c7310edd462639887470ed516ce2d987250b59461e30c877ca30b184c3be51838e6e097c32b5181895214aa8bfc06b094e13ea8bec06509f545ee032807c84ab099412a802ca2f30cdc16e517784620b628bac903118f244c46351738e5a1c941fd827f079945c628f85daa2df188438c516d81be06c28b5c55d0abe00b28b4c36908aa106a8b3c23106660a0a8b2c4e90a29) (ReplayFast.packedGroup 6 0x1b129c9c8490fe14e4616886c693c302040418453083e11944f0538f85a210ca9c6c88911654e2e1b18420a7130cdc9c3c22b05b54e16042808326f54e0e48288e0a7030d5c24a537f8f0610d29bec46b016d1ad604280830d692886042807f14414dee31086b694b701fc4448085144314e451046b58db61ad43768a5aa6f31b5c27d53778a9e176a9bac7510f1d4dce0308873248a483c3e39371801a09c29b7c0850a86230a9b6c05101354dae27792a500e94da60e08090a6cf0c6c23f8458a6cb00dc060851100e94d8e31786c4a6c317ec0f85109a6be443c2879108a6bf1414284910c9f5b3edc3338faca6bb011404d535b81ae07a29acc0d7035d4d5e2f3916ca6ab1d443c4530381224c0c107535381ba0dbc0d7527b88fe07dc93d535184020eb4096534f8ac217cc30585eaa69b03440e681aea697129c9a4c5a723194afe36892bea68f06bc0d980df0bd5494e1729252a59318dc964467b8cee19ec39753458c721cba9a1c5fd0ef94d063a98786a67f12cc258872ea447020c1909222a67b11341cb533ba42a09c299cc3ad24ee1f74137533783c6026a99ac1e303c24c4a98cc3ad26314cce45e8606a66315642bf4305860a0272997c58f025d4cb647488b10ba94cae1d0813ca653153c2ea532782fa4b1a992c36d072d4c8e3a8860f0f154c860399279a4f2024a98fc181043d487e3eb921ea63b18a4327531b8d9e1bb436452d3863e089c04180610f8e1f2c92e881b25a54c66063812d0fbe483c915531780ce02da98ac3a510214c4e384877ca6230c8c3e3530f865e02da986c117023e034c1cb530b894213b2984c0cf02891ba6918881310ba1ba2983c06725994c1609f802923194c0e3dc87fea6030f141e0872ea5ff169c27e52fd8fa61eea97dc3a923de4be63ee8274a5ef496c10752f58fd2068a943d2590fa61f6c9438072a4e3030c0e0803924e14bce1b1841aa5e33eb43308fb4a4e30b9c93852ef8a9a4aea3cec12f232a1e72976c7070ef94bae103818ea5d31bcc05b52e780561362972c51300f14b8e398877c81e34954078519f8632197c8cf8270a5c304bc3eb87cea5bf164c09a52dd9186487a96dc8530e314b662b780f2a4ff04bc93f81a2a5af4acc23a52d5844e489c92f92d384de0b241d0841508e94b461168266a5771e8c41852b3867a1e1a186c7510f0d0c26186877906114a7601380d90732099a451c8a311e51ebe3d78070a5374964038528b894e13623d3c7a70e314a2625384daa4e3024493882c4902b020c172822510294a1e07985b7025d1efe04887bf105e0d1a929c317044a494a940c1e103c61df2920c4ad09561cba91fc04f060e027290bc071242e47ba91ec475067a48de3a8860f0f0d48b641e8830a32702f401d82eb232548762a784c10ae10f3e315802c878f0f1c39383cea41b490c27743eb8ec60faa904c06124594676061921c902b0c5c40a519380fe48f248ac0612419244e0309236922301ac8c9490f863246723cac0630f2916b62d685ae920f018490442c381060b0a47fc31b247d23f6042928891f7021494e46098a92182247cc1f5256523de03580b691e307d494548ef83ea4a02476c31f248101d602e807480e30174038407780ba01da039c05d00e509be030826e812b01fc04a42c581060b120d1c0810345069604081a489e3018c27844ef80c613ba048c07f01211496042852489db018c27644f580c613d2279c06309e509ce030827284ef018413b427580c209d209ac05f026904be02f812e8263017c098413380be04ca096c05f0259148e0428522812701fc04942c981060b22293c0850a4d0b1e04182c691d71cc495d48e9920e23da44fc907113d210648388409193241c46440cd92260332442c91311091fce48987f28f3323fc3cc48a791fe229a403c8ff100d1f4e47f87d29187243c9434793921e1e4a43ec90f11d1217e487887c90a7217c429483b90be20ea412c85f10491fee42f87fa8fcf217c3f348b5918622d2451c8c31145225e46188969117230c445487b918621ea3fcc8c30ff1238e47888e291ab23c446a488991e2222243cc8f110f1232e47888ca8f4724543d148dd922a2372468c91511a1217642e88ee91b7217446d48c190ba2302455c85d115521a642e8868917f22fc47648d9917e236245ec8eb117922a647588a8908f23ac423480391d6200a3cbc9110f2d218e4888862900b2444402471991fa1c62479c8fb0e311f3647c87188f4723cc38c40cd8f9a033200bc7a3002d1e7e3cf80168f3b1e7400b47998f32005a3cbc797002d1e4e3c98016a4f702fc02e927aa457018494d51ef8196017c91541a183e606823b6c43f23dd1946399865087371cdc1cd439d8e6e0e72141c06905051d9e39887668b031cd42c0414380ce050a0a2c067028905060338140827f019c09f464f8e66193a32bc7330cad194e39986528cab1ccc32a45878e6a161a2c1c7350b0515fe39a857e8b0b1cd42c243998e6e0e621cfc737073d0e5e39b83968e931cc43b644fd80d613f2350c7490d4108be39b822ea59f12bc8c6516780d2459a966c33d016d494e0419252902b205416252cb82d6083a93dd27b00e1486e03381792435068604080c903760682964c63500594b1e067813d80ce04f242ac90f10aa11723d7c7af11fe4b16415834aa587)) (q (ReplayFast.packedGroup 6 0x3efa7ded51f1fa6055c7de551f8296058c80c551d84ee1f7409a4ef980ce019475383ad1df11d263a68748aa3717dc0d581eaaa3320cc1c2551780d601a4378868892bb119421e8498929f253c4ae551581da49ac41c889728b5544ea28926aaa2301a4033846f06ea0f42a87c3ad125154364a2893509d224f2a85c06900ce0db41e6550980d601a4313868691471d0445191faaa0f01a40338469078d4d9e0fb9366aa0b0c6448a47958f2a09c2a81c2e105b654061ba94ff888210d2a7ec4a10a0213b2a7dc22329f30c9c13854f7808a45ea2c1c01f004a00ac8b58582a9eb29dc53583e314cd53ce3a987888bcf179c0db54f188f20d2aa77c5d30349117e102832908bd53b60fd80cb026953ae25b872ea9d305e409f54e78bd24692a72c31f04ed538e06d85a3028953861008134a9bf199c35786e8a9bb075408f54db81a206daa6cc6bf290f12dc29646778c1e48dc99194672536521c90d83c10ab21cd42d5857f22fe19dc39754d791c61ac2a6ac8e311654fa646e8830963b10f49f4463d906220ec3d1890d0c7a1d92538cb1d29aa29c40768b6ea9ab03a40778ae0963b2a4c58e80eb188126760338065043a063a4aec91f127203bc493494f933a253c076895c933b03ac074899ca3af0da40cf91d6a9a722d42eb54d18c4218946c554cf915a071aa51c08f294553363a387e50dfa1d9aa65c43d0ef9532637894c78e9e1e1aa62c55929871d6439754c18b02161ca5fc55d09b152f63a683fd0ed152ee26294558c421902388c70f0e225152a5cc3f127e152de3a984690f1552d626186950c8152ce2ad86170bda4d349e152658ef24992a58c4c5278152be3bc877703da07ac026809ca95b1a4430f86410a6e52ae44588cca79719443278057279552a631482cd0d8d529e3ac85aaa79b18849e686b0a94b231446e86b0a947072c8f48576a563006c95854a180a20282a4fcec721961414866549da186433c35790d6a937188432193c7a78e233aa4cc4bb0b05525e99d8074a92b223c44d8598a92703aca2d54918c5e1bd4366548f88a6210e3a78842a91b2324426548b909a1072a44c34105e9521e2ac860f0ea216baa42c21d0939520e36d878ca903147c877547f898e51f6479947b912e15c2a3cc89711e551de36a877ca8eb1bac38654739fa63f240de8f28a8e31b3c364546f8c8651b64658836a8d70d840748384a8d30d841c254678bf24ecaa32c5430dcf1b9c45f87caa8c7114c24c54618c42190aa2fc2bd0d65517628f85d4a3d71d148f5545b8a9a16ec2b951cfa39e15caa2cc621057a515e28f86b6a8ab15cca29c38528a320ec44c544f8bfe1e2aa26c5ff0bad512e15e84210d665126471884ea88f232c320543d843a102ca1e5445909620faa21c21d25354ec639b93b0a883417c0e08f60a87f214c20e529b8c1e186a916d29b10010ece39f836907b20e1491683b2a87b48dc307861b0e0a50ee3bd849ca87306fc7b6543780a2027211bc23704721cbaa1ac09d089e026a293c53f094a13d494c8526a86701841118792a863150c252866709e950be33384f2a11b032c91c5067a11a06f4833542d810a1504461542b817a030c73654298446091aa13c107073d50960ac813285f30be404e5423885e06baa10c32b05ee08ac16c4491865e124423a541f809245eaa09d413246d0ede03383b6a82748f419e80b700ce504aa0ec5612739506e31086469437506c50284c51435506e26384c11419506644988e0a82f3ccc0ac8f1aa82b173c45587b4a82711c430788f70b650ede03585b2875f0ebc38883b69fcf0c6418e8fe6a8231abc929540f8ba6148aa06c0530235502e33f8282a8131b5432752d980824b62372c6af0dc9501e19a80b6a80b030403847d18a1e15bc03987d101e5500e36b809ca473017c91c540185ce089c93a53ff80ae00b29fec22505d249d29fdc6310eae1cba9fcc3170686205c93a53f7862e089417282c4a7eb151c32e84eea7e7035c0a253f186da11341cc53ef885e4fb619a8474a7d710bc8de41df892e077c3be53e988c20dd421953e7808a02729e7c21d279d4f9686883a720614f8e30f8642a49f187c92753e18bf6186a9efc1030731100e085840307314f762fc877ca7b717e42bf53d98ac217b208fc0d1035d046608f801b02314f5e8f481c8a7ab156c2bf53d38d9e1df29e8c4af231d4f3e24e930f092d4f3632093a19192238226fd3a10a75135626a801f09bd4f2e25484d6a7930d849e3c83b07054f1645988890a754f0e2fa855b0b014f0644888c70c821c4c2b853bf8ab616129dec1ab03dd4eee12f839aa7730d7438653b78ab2160a9dac7290ca2193c02b84ab09ad4ece2ac8580a76311143be53af86da0e6a9d6c44507314eae46e881ca75308d4935519985a246629d3c6290d894e9610d8496a74717dc9ce53a191ba220a9cfc759027216ba9cec1ab0bd94e6e040808526ee153c52fc8b1112615ca52dc35d09390f3e31683ce9443156c2f549e1869e02da2eec5dd14b622ca48ec4410ef91ad697487868bbb177435a87870de6247405b46b58e8e297c2ee939b0d6a1e34510888310921e444f0539b91ca222c5104a4d82220e72521c1050b01177604080850bfe18343078a4d148615442ee539981de07229cbc82505e527fe1ad849893c327844ff53958e3a) (q (ReplayFast.packedGroup 6 0xc4306842500e214ac87a87ab227e1abc96a4ed180d601a403395392126411486d8e4d11de0eb4976848b22693b26385806b2a72442275ac5bd0b6e28e2758c6f526c539f603591532246396c2878513228645642078e038c360fe49764985a2564584153911292d3545c3be43f9830e008400c839103ba045211fc68907f201ac03380650c2e08fc7738e9d1dd63acc0ca860f2a8d08fe34483f90c2e184c035806900ce01940128021003208fc701868d0a0e14346ec8ea11d963adc77d954b02aa135c26c95171cee461473e87050d0a3c2c32f8a1f128a04144b4808f037a26147568441035d39f6032806b1bb246141c886171d6e01a476580671d421a3401080190e1a3bfc73e825b1d623ab40ea81af085204542138ed507f63bd417383ad12e13ac605d806500d6019c75081f500d23b2c0de820f10021f6c93b95309cfb1a3403480650561380e11f861300d601947018e7d211a552c73b85011ce939f6032802500323b3c26c954b0d5239f2701c23f00d601a403280250032380c7658ed10a0254dc7644e03847e185c0358065004a006470184d90c763ac475b8f0901760a843858ec31dbe088c01d82eb063209241a3880510513ac67679517230a009400c84d700fe185c033806500b654e47548ebd0b2205540fa80bb1d621c1478c83270a8e199ca844eb180ca185c75e80bb00ce3aa40aa85912a2e00843868ee31d623ad476d82e712462604082860b036246047874eb5816a008c16c82db08521b0c7874eb180ca185c75e80bb00ce3aa40aa85910882113ca6e8eb11e1e06f48c0860b12c1380e30b861300d601948468f010e161c0c9768eb50722380c77d86671e05380e03580650a02380c76f4f0180d6019476ecf090a023c0275ad08d0c2e184c03580650e161c0c97683911d6a3b742808ede9d6b021c03f806b00ce019402d83192856380c77d8e9f1d6a3c0c2c8815503ea151ca84d2392a8a3b6600984f49c070194043942b00d6019c280803d1d423adc0aa81f51c064c0c17582a11d85380e0358065004200640dc81bd023a3ab49ab93da847f185c309806b00ce01947828ddd1d4a3ae40fa954b1cf601fc05d823f1dfa140c78987031e2a151c373423f80ca184c6ee954b1cf6009400c84d91c06184caa783910c2e019475c80bb00ce3a940fa8021003208fc1718441089e537408a8eaf028e06f4981803b04b63b1211fc06900ca3b340358f050cc21a34309954f0c2e3ae405d807f00ce3a940fa8ed91dfe1c143428f15053226144d483270a8e3b1411f89149db301a40328ecd00d63c14330868d0ef202ec03f80671d4a07d405a802306820c64386950905ce3b6416c82db0852110c3758eaf037a25a2a84c05b130a209ca84950caa9f01946ee806b1e0a4bb4aa6c77d1e26545c2818efcaa970064a1a809d2a231b5c3be508d80d601946ee8dd90a02375a77fc06b00ca3bfa78bc7470ecd3c3e034806700ca141c7548ed11d7a3c3c7588591063207d4042853f21193bfe7718edf0a0e3b82767c02500321cd439984da87f301ac0328f111dda3c1c2808eff07f2103e01280190afa135a1fcc06500d63c1c78885071e2e103c1db80691d9e377c30d8187127a172452283f9043e0774976550f8042006439b8735023554362728980a0171d4ca885007a5ee4a0a747c6f10d15380e3548f128d1301940358e8f1d16380c80380671f82006434486130c2e40140c781590a1e3ffcaa5893d0b6e24e49e1955120164baea1a92eca01701ac7e68fd703ce4bac797468980ca01ac3448e8a9d1f3a3c2858509201a3a3c28285092a9a402c035806900ce0194309861720023f947e18fd9031e0544a86954f0b021c94394872d0d161e147fe83d12a1d554601081b70362110c976554f804a006434f84daaa9b519c012801909ae4002975c1bd123d3a3e747806525d61404744954b804a0064a3384d6a5d701947464e8f80ca3a3c975806500ce39fc30b8e832a8e3a32aa4c7650f462402aa3c1550b2224f2975c0651d1e4bac30b8e82a5d7019403392eaaa8b21c492291950f8e002c0975543804200643be93b1089204521d5c7290e4616c2125c223063200d405f815111de01c41d587ab0f5a0e149138805049654b41385541864a4a4275dc7551d751a26804851320091a1634487230d0954fe78f81f51e3554f6a9e85130a124492a9ed1210a1644b2a9dc00f09e94bf60e092fca0bb54ec82e81bf1ed154ee0e081bb1eb954e601280192a6f1aa426c54778e6651daa9ac1511f8554ce0358067203a052c7eb55098d3a1d54a8455318f0a3bd2a97c2232a09545e01280190daa136277cc74f2a2d3aae01294948a4712942914e8183f64232373c06900ca3b3402d8f151df20c9c3734e6b9cd63a0c73381bd1d0139ae7358e6d037e3aaa735c1c1037639aa97ec09325fa03caa4ac6cf0a591d261fe87488aeb1d142a694950ae94dae00a800526d5546e221951aaa5b187c320552b888e0d6c24e55298db21df21f9c74d07e6542aa93c74d07fe1da2a92d2bb0705548e9e393e29df301ac0328f150cce3c1275dc06b00ce15642d849c188224622207c06b00ce01947888ea70b223c1a1fcc06700ca3a9c20783f9127a27040aa8ef9091e3aeaa90ce9702b63acaa8fc1531cfd3f4e0a48e9c9f7b3ef40b4815102ba) (ReplayFast.packedGroup 6 0x31c7658ead03f64b847fa4ecb8072019403580671d42031c0348ecb004206c40db81b901e61f3c3e987d70f764d440978ef5014a10bc0488edf1da941c60358067278628ac30585b29feb00e40df80f29fc31f4c3f64f078042074421381ae9c07009400c8e029d6f019403580671d4208fc0718fe11d6e05247fa8fe100ca01ac0338ea11e0a063c2c785bd0b6e3c1c4a489390c261d9c806c7250b013ffe01c80bb25f93fd611f806500d6019c7508fe11d6e05240718fe100ca01ac0338ea100323c140c7858f0b7a16dc78389491272184c35394c09fc3019403580671d42185c783858f1e093f06330831901864dcc27a800f002a541276fc2e705d23b7c14c8ec29dcb06e47724f01875a23ba772c1511d6b4bdc0384e8b8f5601c2744c44f043d3a16111826e9cbb0af48b44a41804206dc22181b0881317bc2e98a3c87f31f844608606847f009400c83f9047e10245208e038bf2135a520c06b00ca25a62078ee70a1e446a207c5090a023b92204c23f07f201ac0328ff91dd644842078505223908fe1fc823f0bfe0edc0128021003217ec2fc84d7081225a408e8405022d102601080191482047408b84091d6a28ac2e18a44948301ac0328a411d16143c7ff4a418a121404744496980d6019474690050a0a40021fcc23f0bfe019c5208e851e02141428585091cfa0fe47e18e0320ad0fe611f8e5d14823a1478085050a1614244b48e7d0bfe0edc7e0914b201a4454a8b83f91dc6461c0a8909e9f8308fc78085931cba290474285050a1225a473e85ff076e3f047f890011dc6545c0a381511e060a847ec821f1fc2461c22781e113020bac7994fc18a12141473e85ff1c0525a62ff80691fca43741fc89689e0308fc5208e850bfe01ac0338f011c1a412c7e0851307f24bb48274f01847e290474285ff00d63c040ac8151200a396484d83f9230e545c9768efe9e03290411f8e850bfe0edc780858f127a102c78cc41113e61e445224f0180d6401472c83f90efa545c3838efe9dc7151402d82030b26246c749c0c10632230c91c87ab000601c2742ca4100d654f472e806900ca009400c8e852242141488e82ad0c9a1362742c06b2a7a08fc2ff83b7016a01a403380650a1e142488d8ff5220240ec8668e412a2e030410181590b1e0c6490c9291127a0ab41d09117032a08743268475230e11047714a41847e17fc1db806b00ca3a147738eeb0b16141c2808eef1dca01a40328ec700d63b9c01280190e0613645208ef09d0b3a1411f85ff00ca0fe47498ddd25da08fc03580651d263c146ee85ff1d0a0fe4aa64e93847e17fc74283f91d263c04a8b8f011d9e1df2780c06b00ca3c04787c5070a1a3bea749c5ff07f2186c0c3950f25d925a676789689d0b08fc2ff83b700d6019c0328e8b1cfe3a342c985070a023a44744806500d23a140358e8b004a006438184d91d26290634e8a409e071df4249861a9cbb01ac0328e5d1e063a2c7438e8d0a0e0a9c7484f039cba3c0c2858509201a0a9c7fc4f0380d63fd48028513054e402272ec23f1cba01ac7818f190bfe0fe2520c66714813c0e2ff8f0307f30fe430d4f0380d601947738eeb0a0e1c2c7774eff9dfe450428991449dff143c28891549cbb01ac9898ecf211a1c2c12586899cb2143c726424b8a0a142c284914a847f1a2411f824b0a0a14247818e5d0a0a14247818e7d0a1601ac78595170efa3bfc7878f198e1654f2787c06900ce0a6415390c1213e439482b8035017e054403887ab244e1c148b1866729f53c2e88e82a722953c0e207861322913976344823f049639742848505016a01a40338eff0c363c0c84b911d209243749af80bf02a207d4477831925220e8489b848b08ea1e142138425229a41c487c85470cce0204784c22712293c0e344823f0496142472e8eff0c36142c05a806b00d2019ca9c953d213e439482b9115017e05440fa88ef06324a441d0913d091611d43068785084a46048b190fd22be151ca6f4eff8c2e0fe48954ee38032008c1ca82669db709141c48ed1a8da192272ec5050a12397473ececf1ca13976284850b0a0a1df4a8b92ed2295092e344823f1cfa01ac03480670c2e3974890904b21be426c05f815103ea092c8aa85112282545c768910f06324a4489c87850e193b460358299217a00d4035806921be01c43d592270e0a455c764c65f29f5145618f9230849708fc033806b1cba412c3448e7d0c2e426c0a880bf2242092c8a0803700e2019c035904b0c2e426c0fa8151017e01a486f805b004a1eac3d8880304260a9c887831908fe44e43c2860d22ae4dbc295914e84971a34033806b1cba412c344823f1cfa185c84d806921be448425d82a10a2a42f443b88c710660a9c125910e9cbb08fc035850f1cba54f4a9c911a9cbb08fc289850f0d1239f430b861300d6019c764909d209e451472e80bf03ea3b44a8b877d1dc644ec76d860d23024542771c06700d6413c0fa8151017e01a4aa090e09db701a403590e1016a122c23a8785084a456c87d85430d5e4b4a768c06700d6413c0fa8151017e01a487083a111de44440358067209e01a4870870522b60c9c90c4ec9847e143c3448e7d0c2e184c7648ed12a72030438186170c2602d4035806900ce0094849904521b639348a3815111de0eb418c954b25da0e8489a8fa508ea)))) (q (q (ReplayFast.packedGroup 6 0xfe40c7840f081204ac307893c825708fc135814b097a0194071806707f2063c48b850b0a0a1424034805b09ca04ac86e8f0b212e4d7c05f81f51d8504ae25e84e509d208fc063826b02960194071806707f2063c2078409122e14242828e7d0a160634034805b0d12545c8c288f91eda427c83d80b9054e421c92883190f56489c461812b04e923e603280e300ce063c0a58033100e29049e188f9125a110c21f894e91f307d405f8021082a3b940d7480780ca038c033818f03ce247c373c1c103763d82273c06501c6019c0c780212762532c22481af125a247c4a793c3127e067ca204409897a14242828e7d047e038c8a48efb0d121022207c5ff0b260edc49e43f987f2185c1db823f04d6052c25e850b0a0a142403490dd22923c2c771935e87f308fc0718617097a09ac28485051cfa052c0638efb0d120fe4204c4bd0a1608fc0198509031a01a48b090e31f7245744c2807f094a49443d59433054242fa1fcc2030a8a164c1fc891884d708fc135814f097a16440c680e30812103c30b899d076e3c62207c06b00ce24f430b85b28813053c2c880e300ce01940c7806700d624f430785b284d708fc25e80e300ce01941358409031e103c27384e50a7e251449e8f0d1d763bec49c8efd098224da207c26b00ca08fc07180670812063c48b8eb91bba01a4766818d097a103c1d083ad1dee1b9c78985031dfa1a2473d81c1123e4d840f3848b1d6d1b9e0fa8065054e3b8406187030dcd103e48b81f500ca3774063805b081e48d405d80c31cf63b843448efd0a060a9c789440f80d201947668319064e3b843828f14881309ac25e823f018e019401080190c2e0edc78882030a8a164c48c893d0fc2086446089610c0617440d88eaf037e026c73d426b80ca12f411f80e302923ae41358efd0c32185c2c383b71e22164c51584c1143109ae25e823f01c606340a3806502923ae40328ddd1df6545c7868e030c2e461c1db8f111e06164c10f81d108123aba0c6c23f00ca0634135814b029e3baa135c4bd00ce019474e8509207d0636032826b097a06342078eea831b09ac25e823f01c6019c03280250032135ca33818d0c2e3bac0c98eed0b1624f20c6c06500ce09ac74e84bd047e038c0c68eb32a8e3baa344d517003250d4701877c84d701aca9e826b017e030405c84bd0a0a1c2c87f8f8f100e420a135c23f006601c4344826b097a1424033903f097a142403284bd047e038c03381930c2e0edc8958593127909ae3d587d70f5a08fc01984bd0a12038c034806700ca016c0c68917211640fc8688efb11f207d406391290a7e129413587969233080c2c9812e84d709ac4614689897a1414284911c897b39dc11f806700d61a2481d814b097a019407191210326185c1db8ead22451a2625e8e77047e01ac012801912321a246f8910f0a2654dc8884df18d1212f411f8e771be2052c06080e300d601a402d95391df63c1c28990e122a20c6492887ab0c2e3b548ac4f0782960304035806900b6437c8a7831924a21eac30b8ed522a53bee01280191dcf460476fd3c309ad3b56101942c9be30304019806b00ce412c0b2851300e2413c3d9882f100e3d2c033806b00d240bc18c802500321364326834705d6409a403cecf00324cdc97547bb85d6088c18c91931be211dc3dd880724ba50a413783810742104a6f8c2eb01211a2673b806b1dfe12f473b823f0e0e185c30c806b0d123c0c48c806b016a01a4033805b221203043448df12096437c0a580c724a20c643d587d70fd24d4489c91870c2e3c1c8a9907303fe02048f788c3025e0e843008475082a06926f8c06b00d2019c0b2850f208a436c06392510f561f5c0358067208a01a486d9351226a461c30b8f07228641bc0ff932e92332464153806b2a2e3bfa48cc06b01c6009400c82a71dfe135c26c86190b021ca414c8650897b39dc0358df1211212f4842891900d6144c84d4919854e427225ec23f00d6019c6f8901d018e01a483c908901c639dca99802124a20c643d5925f0fae4d4484784bd037224647b4905d284606bc83f84152801246611f8e771be201ac84484bd0372038ca99806920f249443d9882f0632030400c92b9013112f60358067203a031c071953300d241e492887ab0f5a484401980f30ada3b548498511098212f484e82a120ea2464a194ed5804a006426b4ecb8ada03ca761d2510632481275bc0b5084e11d26f8c06b00ce3adc0fa81f303f2404c8268df10c1a29026f8ceb703ea019c03581f9209a383473b823f02ba019407186131be2063caa581f1123d3ade73b823f02ba02fc019922d1cee08fc0ae80bf00d601a40338021041e06e40e08eb71efa41747a581af1be2109c2148fa126323e126f8c1b9004201ac11f8e771d6e41740d885f3038237c4a8b8fa50a1e3eba6f8c06b1be21df275bc1b90032026a756c58f127939de0358065047e3b9c75b8e771e093a860e080bb012539de032806b004a006473b856d0ade135c77d4e7780ca01ac0338ea1029e038c01090711d9639dc7618ead036207640e7818f12724ecc49e4ec380ca01ac0338ea1029e038c8388ecb1cee006404d806500d6019c750814f018e07ec09787d924223b2c73b80e3037203cc01f8ec31daa063c49c893d0bfa4eca76ad23f00ca01ac6ec92809d97019403580671d42) (q (ReplayFast.packedGroup 6 0xf54a34509387b251a2847c8e911c142364298420a1130f6463d50858d52195a118c23106660b82840c7470f1541fe3548650a0f30f6402d5075840e518a838c77d0e361e2a837c0bb2605418e0fe9222a0ab033c94e4e898e7a3a22827c31b29e1413626194aca07702fc9655039818648a2817c3252671409e18b92709dff0c64933490f8182243a73ec73d1cf90636369818c8497092c77f501d83fe53ba809c5f92965401e39a94c49feb08649f04fed8a8e50ba7dcc03926d10b0e19082c291ff030c47f48fd8a8623f247dc53f11f5182610286089eab17dc7aa4fb7889a4f7a750c0391d413eb636994a88cef1d4433b4fa7818250aa201c44508053e8e19d940a9f4317dca0e4f93887a46a2788c6d1274d23e619a88f89daf040ca5c46c18d824702204c33322ed02b636b86cf1e21028e36780a31dae01fc04180851f0e1b5c4038409015a1de43bb87710dfe4bb47db8fb50cbe53242ee4f8f8e4a1e2a7c6c6a3231d3e16297852d0ab63dae254858493bf16944ef4f698a5e14b401584b5273a0b7a76bc0a3015a1de43bb877100fe020c76b86ff25da3e347c5852d095e3e1432e94c70bb93b5e05686d71dae0b6c015852c9ec71ddc3c3878d0e4a3c6621785ec9daf0cd475ac3370f1902ae333879481473c6436b87790eee1dc404e804d008a027c0dc80a3000202ac040808501063d8c8318ed71fda073c840815d1d693d8e04e804f008a007440382db06564bb41584f55835617ba78cc6d71e23027400f852c94a31de43bb8987835625f62f6872d087116960408083271502b64d7897d0eee0204042807f010617fc05689870daa295c12282f3103a208c8ef888b0bb214ec52884bb098e4f5451b40ad810a01fc04186d71eaa02b47c385a51cf3013c04e45a58dae020c04290a700fe3e1c0409063014602ac04f809d0372073c0e9804521023fb476b815d200d02b64d786d7100e3d5436a800d015a021403f8f1908123d8c7c98f110456169413382db1f6a012402b83371cf23e9c7db93650cbe4cea7b1c32b05b6008c94b4f1180fe02147b984090daa1de42d282b100ca501c30b8f109ebb0cdc05b4f11810a01fc7d18f931ed6126423f8f1112f1169603f80850d461bf42ee8fad00d613f42d294070f113c6640386d50bfe1de404f809d003a011402782df05b60cd419b832b1e3210d439387889e3306ac0e784990102021404182b10d461aac2ee86250d6e239c4728825116a3c642ec879114a93d5636b8779010201fc041852d0a5e00ac00f84b7095e17a47aa809d1ead3d56040807f100e0b7c16d8335066e027421a8f631eba3d5439386670d1617724c3c6d7130d3c6603f808312f23c2c4fd4f11848a27ea786c72708653c2e12282f292fb1b544be8a1c94474e14122939711cd25f636b807f010625f4367824514460bcc9d593849e0f0dd41e44efb88221dba776c0ed28b53b96352876e935f1b3c4d786d5134e4e14472888b010a01fc4cd853b0dae25bc04188e7104a3b9431f82f29dcb1b544d386cf135e4e1447088c90c42266c32088e5116a1ddc04080850976131c4cf857f0a96156c2ed89a49dc711a4a794ee188a653ca76ac3a91d091a1e39586869d9f18a436886509d871cb41e64ebb891e504a75bc36f087e10d2757c4a109e13ab60a19309032d3a9e17283488f2b4dac3ca4ea3844e539274fc7510ac218442d54e9b8c224f6274ac05302393a262a68e7d0b72473a73fc4c7283539f62dc854d0b3539de5378a6d0b8629da373c6e72872417a701c5f90b01059e0b38e7e9be337c460783e5156537c61f183e71511292e6148d4d01de2d6a520c7590b4e0f3251ecda5098e36422f3c0df0bcd28ce3ee81329433088c192826e9353011c067817b022d26762ad85ec930b1cbc92089818c6600b249ec4a72319246e337918e900f08c48dd4793864a0e9448944e78ea216aa25ed34108e9103e2fd83f9889e5442135c033280908fe1148282831b0b44185412b9d1a055c7e140e78cce53e202dc06700d204ac25e823f031a09ac284903100ca1414824850b20ae0a9c81c840f1e9e02e4a8b8e0f0066038c701805b20aa185c8c2818f203e0a840e0815d24f640a4273880720861eec1fe8eb680b7019c13585090a0a412470185ff0c3609ac28480670a0a4124a8b8e031c1e17fc78183b700d240c42859057054e40e42078f4f0172038c77d90510066461c150902905d6016c10f81b9089e07443dd8981202a17bc35284e90ba6292a02dc06700d209ac28490310a16415c2829049054240a411185ff076e0a9c81c8319081e3d3c05c80e31df64144252853f010a00cc02d814724a21eac46180e703fe4f0c520901484d7019c03280e31b963a9428085071d3e3aa477d9517081e0a9c7518e691d36380c13583b71e063a9c2c583f9148a186c3be82a11d320bac4c084111d110fe603380651d4a00842e185c920e224f451e818f0ba608640d88e9484d7019c0328ea51b96038c30b9185031e3a5c150816103823a6448f82eb089e248a073c05b244e09c432c84e907f2246c3c9840501ce09aa4a7c1cf013524fe30794c89273153c2b849178bd206c247cc42523551a260fa80c32471103e7678688881301fc0428f7e87f328ac2748a3284d7268427489a8825708fc135814b097a031c071806700ca) (ReplayFast.packedGroup 6 0x131c31082b90a7625f44438883111a066446488dd0ff6071ca2a86b1091219743848f90a66f3aac840d2e90f192e365c68b9697231d1c84087870a5a536425a85ed085a1cba5c6cb91171a131c5c9868f2632515423288c51e1a2374997c2b926f54bbea29857891b323644395219a432233293bc35d08161272849c0ef177a2ee45cc8bb321261cfc312836125dd49c63128f18a39f187c3a18f1986c24aec84e4e9f8c4a367e1b087430f452f3e39d8bfc9413016c5044b7d86c20e0a5b9c35d09291a9e353874896df1584a534a6d81da29b25b4c8071e0d2c26a298eec95f71a54a5d44239e32146ca6491bb239e49c493b8afb08462c0c5b98b71165a2d145b78b17048a18945d088371196238c32186b10d1e1b6c5ba8b058e8e1e1a211cf19239e49dc57d91bb0a362c142118bd91af632846cf8d19160f09140478ba116fa20da211d1cf2376146c2118d151762340c6388245011e0d845be883707060f4c1ec91891a35108e8dd851b0f222c1c5848b69048a023c5be88371742108c6514ba186c20f541c14b7d911214e25b4c42317b52d0e1b083d5048a0e0a584c621179e323c9978d7c960f108c6d04b05a39e49dc57d8c130f22108c6234afb9e3249c48e791bb29922e8499b8afb16d22c245c08b3516fa2d3c26382450c3e0d841ea8b01a78e191a57dd271239e46ec28d939d15f62d2c5a88afd168618843a382450f0e39fc36d94a495f7146c8dd91cf24e253249ce91772742188458084c7272e2bec1228e7f118a237435886db0f0e1ce43a38751166e2ddc1b0854d0f992bee5838afb0e860d843e68e9f0a9a2c129d0d27108462dfa580c62116022cac5b5932f848a0d841ea8747265e0e0a9cec79116962bf4981cb4326062c9a99bd271239e2c443c88423164549c62fb89879ed2261a5d0d1cf29923c6428d9337174249c46868bbb1a6234d42638245011e187c969c53b2956191a938c51b239e2e8c077939d24e2131c9d0808f0be64b4a9d0c42317d549c68dd94c9192a363c6c98361213a1d0c30f90810be620ec38c92e30a9649c29cec4231b852e8e5d187911a1a2eec2f99351898e023c9694ba38f2234c25d0cf19266e03bc8e791bb22ee146c9a88ba317424da42639397106e22542bb87170a9a3a7c1c3824517654da63108d0f18de2ebc3a38361048a1e1c1c386db29ae20da5d0d1bb22ee146c9b484c7272e20dc44a85770e2e153474f8385070e0f541228ba0a72f222429b53698c4246eca64851b26d209149b587310e8e14b43c384b5096e1b6c39786b106be238441a8386a6d7325c6c8836107aa1d0c1c188371062238c3d186b10a9a1b6c91b8d82a6d3108c5e85271884e17b25d1c51b299246ec8e78f19266e03bc9a88c911746023c96590810a5a11c493852cb81de4ae46e08cb50c4a1d0c1b094690be64b2a5d1cbe717ca2e8c3a38625265d3246a688d8d19221d1c997d32f106d4d7e1e9876e97472e8c84e8bb69923324484e8d08a6a303bca6487910be64cec3109341098e4b4c0478bb917321a3c849946d28a94d066858c6f175e1a3c849824528dd4cee0778c77176e342469783610e7e424c0478625259720c441c87a30ff24b2a99bd1cf2992146c99b9338a39f10f48e7533998722e5462b8c5b098e023c30f853b110e2324320868d0d1e3c5c62f5337a992146c98c93370c424ce4263933b011e14ec44188dd0d621b6c3c6878708e21d1c4d880b6a677108c5cb5339884630ea99bcc5908471cc43a390810a5a17cc25a84b725c6108c397532f91c61e1c36d86b0a6331e446088c191712306c04784c70d1e14eca559454a60709141b092fd87b24f1c73f52f7843a186a975c36107b20e0a4c3c5f70886261a970c54d0ae54b5625a94eaa5a703bc29d8887111a224c3fd857725974e642a581990bd94ae665a83d51a6549de93b852ca55f023c29d44df972e316461d808f098e137c9bd529d8e4a17b293bc4b709521aa4327526780b6256a918c04f0135427e1b092309e33110484f8f1924ce49da93dd46d070d494646688cf1076225c9288386a1130f8c84452778a5a49c601280b6a4cf0d3c296830f003e026a928c7170aed486644b8578a0e3239444585369e3311042f9921920e21c7c78c523f8cbe0ec291ac6db08a61e32918c23d070548a69ae8312a447189c34e8650a43317cc48e51ef8ad206b42f651cf88ca41c43c585e323831c9c7c951bb88de46ae3a9878aa317131c8db5177895e14b284fc5f70356427a8b1c9930f2226c2786cf0d0f15458622389fe915b22b49bb515f8ea21cba89ec44722793dae01681151ed545762bf858109524aba8add34d0c35456650989cd07aa016a83cca03136e41e44f45157a3ca10823a5c74b23b9454e62f91518f2230728a7c029003e046a8a5c8e326f54526a288570a287009c0db514187c60f6463b513d86ae0c4a89dc563005944ae2bb9123912e233288dc74f0d15445e11c822b0ca1445625d864ea2270f2c888c0d70361443e481883311220e1438b8572a21350642b950ffa3161cba87ec5650e5d430631090c1297543ee2a7937723c215c2872c0ef01da29aa871c835116122b64569398a1c31c6c3be4ead9d5a065211ad38b046a498a860d3a10d6d42fe31287410f4542f647488e10d6d429e26291b8a13f17b438f891ca13b))) (q (ReplayFast.packedGroup 6 0x18c44c055ab8e7e56aaae0c3f516e547362ff91ccab7f11bc3a993aaab7b34b41ea8caeab77093412e802cab7317fc28d85d4ab6f1a3c8e993e2ab6b131c73f9123127156ce37895b1a61e1c32ad7c85f0f6d44261b791b108720e7415c80e3221156b61ee83d307be3edc55b559f87a63edcacf55ab86c20f643d1947d0c7a24041c1863f0ec954961b083d92a4956a62638d88ab4f55ec45855a58e8a51f2ad1c4051f6d55d6463889128c255d42b955a18e8a563aacfc3dd07b62b9aacec51b26f5566ea288576aaa7554ca0d4b09961220c2ac7c1292b1d56663a2836111e54d062a59340ab2f0d841eb86c0ab2b225c49c5593a8da506aac8c2451921563ea0585d699230d84310854d0e8a1c643e6883b11960e0c6489460ab1b448ca0d558ba71a14daaaecc6f1a0a30443a2855106c24aecaae47a98f522312a3cd4790aed562605988bd0c054eae1ba93ab1e0d069e2218027034d561e12283610aa21d1495d8ba0ab0b1d14ac1c36125755606262947caaff0d841eb957d81da0e12abdc3610e8a23a2abcc19903d555de12284c3283555d6071823d07394cc62fe9330a2134424ab9c6210d6555c612282f325820e22ab7c825119d55b62628938aad72e84a369460aad30914a4d556790661f8aa05d40b0b315596a6a86b0aac715dc89194549423147c5089561910614da5f0c69127c52c066568be107aa09145804a8195022d0c553555f8a3e14daaaecab5175e31bc1eb88c1848a2df200bc8c1002d556e3468f16aab32efc63f8b431841555e2039188a65f147c263893921f622540cc88e3265e10e2aaac5fd0222161c1ce805724821362aa7d1ad0872009caa75553a3be2312aa8d33f09fd553e015856b046d28468ef88dd142155362638f68aa9713049775547809a046aaa2c0ed25dd55063a0854d28f954f63a78788aa73158c8af553783325392a99d21110d92c268ef85d684cb0434132839c9423147c8b885d90e2617fc35886db16091f9602d8a108d8303b458443ff88860dd42379213283a46ec3f283ff0d8216848af5531898246e28e6c6db0f0d47068e091cca3ab47548b855118c4e194aa86c6d52445542636a8656a94b1754a5285daa9f314dca78c889112953be2ff94c8a9d702740f754e58a9e45c2a6fc01d0056135a88bd11705b5535e67c84c11a0d534635482610cad3e863088fa0a98f0f8c638480d8e7e1cec64f4459901a1162a62cdf1185e2b4c1f08d00950b51045428a8707ba2a62a60cc4718260f745fa54b980b624d2a59c05b132d0dee1bd8432a95b463434252b5a07e434477591031ff2446419283ad0296030495a5441a872514ca2054aba07e4344775910321163c0488c54a583325292a54c73f0e7a2fdaa53c453093552962ff9462834f069c8d6547b8886508c0d38443027e484a5b4c46f0ea6484c219818116d10dee1bd837d005951be39f873d18e5518e8e0942aa8a70f8ca29449788ca125aa29c3d507c22aa2a20cc7d07ae2b0aa1cc3d907ca0f8c54d543386560b6a8e6c465239a10dca17c3370f11484e1ba846f0ea64eac1e840f381e6484c107542b88ca1e2aa14ca13139a25241eb805a8e9b12a429643ff8e9a0dd42218433086a201c0d383fea8470dd42378434a83b0dd42378432a82712a4298540b913e22c2a02c1cd0361500636b891ca7c30d4c15653d58bea4f521ffc3d11e0e0ffc09f40ad815a14ba9efcbe31a5a2d0c65753c78c4a37029e0c7570c661cba9d5c807086546b621c91ad08694e9e1ec83e515494e863958432a67320d446483872672191a9cec4c31add47261b080e907ae47240e4533b91ce23943fd888b267545d68ba8764a72f17d42ad857f278612a49b5c05509b14da6316824f0ca14d4636a86270d3a193a9a0c4bb0afd02b6056855b0bea17b4296802b004a007c8ae533b811e14ec0e493398976038c2c2533786ea11b421953198eae2612981c5f50ab6015c0298584a5971e4468c526f8aa22f4a91fc35906253da67b49454a12715347c8c4c529763da6a3d88cc9ec7153c755c54d1b5932461e9868d0edd2e8e26390fa815b02b42974b91917e21ca5c6c6a30d012c1e26384c51a892bf6076857289b7015c26d4a5183320ae421c488d898e4f0226fc0e30711108e04781ca815b146c21187710eee1b5c36a80ad299246ec5c8888d266e119426f8b1709ce2dd226fd4c909be139c6518d7d17b636845838d1a89cf1e445d88d151a2e31c4122868f06c20f64a9144df988e1e4460940ad88461b5436b87770ee2146ca648b91266e119444680ad09be49bc5d18d931b864d445f544dfa6722c82056c4230dae22343bb933708ca1dc45c891bb0daa02b427384df14a22dfc5b58b3716a2091473f946d174129463c89303169522363bb8f6914a1137e75586d7111a137c585488d8dae1e4426f8afc89cf1ddc99b84650ee22e4475584df16461e4458844df94a24ba47b140ad88461ddc99b846508a61dc45c891bb299245dc36a80ad0dae146c26f80ef09ce22345c68621048a4d449b59368971b03bc648808f259522360778791267618849a8934089cf03bc2738be717a22e9c5f48bbd0c42131c1b0909d0e860f5441b88311196238c41e9455247e1ac2273c7912126158427344dfa9921b5436b87790eee2e3498c8c3b18b2307c62e84df011e) (q (ReplayFast.packedGroup 6 0x329660b8bef1822153c39f947e98931cb450d4bdd825240fa572c621130e0dbc39683ff0f22286c5ee498787fe261c5728c91189232943c8863d983a34ac5dd8c7b048a42241b0854f0e7e0e0c41c863d2b29329657287911922261c6528b89176a2e642a78ca0994b32444c38443173e153c9978c1118de328631095aa973f305c63a8b9f07b2326e1b0956898930ffc62492ca99231d4c8058a1e98930ffc4c38ae50c421e445eecc131a262ec44f78245149e344439e85512a4a31c45ecc753143d2b963c88ae496d3210c23880b695cb2b944c38b6917b234ac6868c7b098e1cfc49c889712162f743b2869519fd2f761e983df1f6e2b025ecc44315ca261c5ec854f265e31bc39f8bdd2aea240c3b283d307be3edc55a4bdd8d2a33ca5ecc9f51a0e131c5cf8f69149e2c1a5eac7510d692e7e34a8cf896d334646818c710e7e56b45b489030eca1a5467a4b698c42231ca5a8cf4960f153c2a68d1c95cb11bc99195c687ff17ec22183ff0e421c9c5b4877d15ca086c3804a17898e285a380c46509321c043c44ae58bf61c84221877d06ea0dbc393835f0e5a286c5cf8bd515ca2c1c5e9c6ff246d2b965f58d931b7a32ec69c84c715c92c1e3108bd30a9e2f645ef8bd1160e2e9a5ecc54f0c42091451a84c7192e343cac18d8297ab30ec62f8c0118a6131c310854f28fa1d143a18c4f127e31725cfca39188e2e7c30786b497a736b42a693de973f365c5ed8da71946346c6cd85512bb12da639391dc960f131cad24ae59686514449c4a1b8c1a4e8a1ffc3ff0e96286c5308a4e94372b941ff874b14352c06232932294373e84221860f246e1d44580854f265e286a580ca5325d12b961ff874b1472293e9749236946b563449c4a11a36642ea4c1d1591361227e2ff861a8aeb55bc17a43ff88860ffc10d8465093210cc19582db004657521ffc44307fe1d1c3a985752b96227c5278d9717b6369c68d95d91945227e3a385752b961d3c221889f1422260c6c98dc5098e187c2b88895119619043488d7093071d3c3a987470e72110c9978d83192e36444c195a303321d4c3a38c97144e110c56d95a10bfe3ad405b4983888646c421a9109072e0e7422983d301c6040c2b98adb111e04a441e889b1305227e3a395cb0ea6069c0a2874f0e72110c6cb8da71a3635f46238ca31b4a188428f959f146a06648b888b11166210444f88e326f61ac415c95a308662b9c22981291307260c2cd4a358e9e1d1c6d287531946369c39c8987088646c421a91ad08720e74229878100560ae4081853126f62b9c47081291082227c2cd90531307199c1d745758e9e1d1c4c38dbd1b3636b46c48dbb0a9a55343488d6487ff110c1ff85752b96260c51a8a4f28f6484ca0e846f16d253cc19b82db275600740be8a81813a4d82527ca4f17d634e46c98cbb098e45245a14a4f8c424cbc6878bd11b06560c64b4a359472287eac280b693070ffc2ba95cb130e110c4c18a110e6e553c0cc9585143e110c99784c714c215c435a8ae5111d287e51380b6942f13146a34a1198764cbc8a949838aea572c4c384431b2e28e462387372b8e553c65181990d6a17fcad095a315cd15d64c384431b7a366c5f18a531b5a3624310854d098e15c444a88cb0c8e08f41228c532b8e0e74ad18caf01c62bbc09486b50bfe15d21ffc98708861cc41ff954f033256144c18a11149e285c38b854f0aa249bc6b98d951a92326412284c307aa564a50bca110702110c4c387312a9e06641ff8a17143e2c1c2b8888f1132477c41d85d70bfe3fd435a8a810fca0f5c4e54a1f88864cbc50d85ff0bae22c441a8893143d285e50b8bd9194228d441886b515cb477ca264a17942e22c441a8ae517a62d0c64c4a17a2e2175c50b95d295cb1884464957b173e323cabb8c80949f2c045279591016d293e6818d1918e234448b886212b4d28465278a110a9e1544aab8c3c9423110c2fd92e3130e1cc4aa7819914222b945838571111e477c2eb85ff0f0e1ad437e935f0fc92b9622189870e62553c0cc83ff265e286c2ff85d7116220d44499557143f55b4aac4a1ba9921ad450f8a051436575a508c73107fe2b94aab8c311846130c5084a4f949e2c062a785511a21293e22184d5130e1cc4aa7819907fe4fcc2978a4f160230745008c7b1a4647d435a87452b1e2b02580c443265e5742527cd0315ca304c6388d1119ea147c8fa84c32b9e411a4c1d585130e1cc41ff8c4919222f54ae689830e261c5c2a68b01194a2f741ea82452b25260e2b88895119602dc5278983048a506a5eacd9917aa326c6ba8d4b048a0f541b084c32b2532466958d13176a09146484c49930e555c61a8c51189230fc2a6955b2a99573626395ccabb31884ac1558588e21bcc3c455838e8a560c5a153df995e56149ef559192ee28044db959113e5575e3488f68992331d46488d1cabab11942199297093132866508b431a31563e2ff958e95cb365451a8c4519421ad48fa87450bfe563c57255d38bfe1ad2ae8d5571821573e0948ab6ab9b131469f4eb588e23ad42195159a2b2280a937c54f24dd572e2a785511b2d572602d89e8ab8f3b5ca3d542f88e250bc21949878bf618344c38f54a9ab53548b853a7a74e2fec1ef8a92ab8b1194ae25593ab260e0a93dc24524f6506aae2d2e90f11570e3aa872f1303) (ReplayFast.packedGroup 6 0x228610491e88a33146491b93230ea2272c381937d18f61d9cb0945199952322c28c87030de232dc27e84e91e2e2a9c6548c8b0b7e32ec65991548b2f011c8bd4519991647745539237195216fc8ed8cbb19661cf40a381432c321e3442185ff0c1a32dc27e8cad09d2154484d904b0b2e054445088790a3158664e59618ac47112c12b83968df71d3c37d8788954f589c63d96132c46104455356298aa2067c2eb5627954e102cb115625a6fa4c8ab11d1dd2c46272c9be91c50935588e8c49605197556c637888430d3a56c2659c9cb0d1a1a543498cb3196e1b54ad98842ac4303bc935561f88961df2b0ec05509ad586e90091c724d558563c48337285e10dc06e81b0ac1f4b343c551ddac2a583c8ee8cbaac334df4b02507f8daa41fab0bc60d0f1958563a38cbb2c1f5814b07861713964202b09c79119755846379878cac1f272c9be51e98a9e03ac2b991e9240158369be960b8f121254b04c331016d581e23587890662499224bc43d092d58163c88c7aac070d4424d560182563fe4775814b207d569e36384090d153c4e1258efd2b4e3c4a09dc13b231e16c2afec3cb050e0f425fccbf92bfa305aaffc137079957f61ec8c7497f30f8c1ee8bf8abf71c9439380e0abc718ac268864eaabb112410d8a5aa20f578c68d5091aaba441c2429090abf30af497955f787ba2fc2a20c6570ca218ac26b4ca19942510454251539306454c1f19078a65f4cbca6055f58f22261aa68c6d509a6534211dc27904752b7656e85c91a9157ce3f587acabe3171c2e18ac88cfb19f439755ef8892086c9b055ed8a9e15daaf5c55f036d094e31682530ca157a602a811aabcf0c44189834f05c1579608282190c36079c2f38580abc734042db8d24a8bf1894a2f55e1857a0bba8d9c60b1d36074430d4fd3a36616e42e18cf69d673ef47598fd31d0d450e22194c6a1fb20ec4868764a1d313442ae8584a1cf1bac36350ad8eaa43f2854c4092251429687390a505d63e027cad14305b13dd67ba90e91f2a0ba48564f759eea0b941758f889eeb3dd417390a8aa2f14b431593caa2531a1489492ce835306a4a8b54ada25252b2aefc32b06621b1aaeec32b05b1576e15e841aabb331b41ef8ab2abaf08ac16f55d586de0e62095c12b02c6053475255d381ae04f2ae8c2bd04692b966d68ae51b69571e254802caa6b571c7ec95351d19573e063812eab8f571c752815d203d571e0a4814b1d71571619a82e0ab6b567c5cb55ad8d5e0b1225ac4b50a5556ae09f83cca9870db4a6155a78a063c12ad2c5f70ad206a47db4eabab963aac6cd55a1818e07d491c5103879a43c606d872ea167440c85982e521e1567e60682bd18bd565636586ef05b15646328872b0c5618b41ce958f81fa00b2ac6c37106e600b29efc37706f200b2749c0611d251c3e3878570a0a7414c9ef557782724e7c2d98563231d480e3ac9202aadf040c1cf556da232440c23f908aaabb11e423d9086aab717ec971555981a6035439755558da61df2aa9c3790791553e2fb85eaaa2f15a42f6497d889e18a436982d10d8e545c0d585f712fa1e1421b55178c521b4c16886cb0a5612a412d8654a99b1b4c22794c78bf61df2a55c5510bb551ee92f87fc88c7118c05b54518bf613ea9efd3df1a35414e82985b920a6171c55c4f55a7463d54a26c5670a59414e68885c1156d3fd68298ff50b8a16ec6ae53df9a4a16ec561532fa98e1d6c1ec94c0a6272a342e48c22a5fb4bf42e185c714f54bf65e085c914f949be2e185c915b947d63c88cf69b2b36542e185b91ab536566a885bd1b2946ce67a85bd1a2144a63aa8682a0a7365c57385bf1aa53fd656985b715d9069e1aa81a69da33b441c143ff82522e9a0d3c3ff0bf6069c39687270b0215fc08784d9004a287a75accf718da04a45594c498a5e2e7e094903c834f46cc1ff8ff5034e110c75a875b189217ec33b8c91229205148298413207e1e44909852f173e47d4894521398f62b040948d22a3eb188428f955c973f2e7c5da51b387fe3ad4624873508861d6c2fd8c912292104c54291b325da44b28d9c75b0d1e1e448b18b691835452610c9148a2b31884a5a50538bf60f4ca1c91f3020a086482993f303d525ee02d897a950b1d6c54283e707be2fba8a9c98d29660f744c94ff58886156c0d591ad00563fd28a4c5fb088604142c39109a86e07c2829c1050321411eaa991709feb17ec7dbc52d0be13e865f4824518b93ad662483ff0e6a17ec221877d1d6a3edc3938fa09f6f17ec39a84430efa3ad4a668677034e10d42198c91028a201c7d087250b0215fc08281cd0826328498987c929553e8637f87889d6b11c42fd873508861df475a9517016d3ad62fd846f08e215fc39291dd130602da6ccc6ff0f0d35d630f95829ae7129c27f4ca1a882328268ec6210d61329615a941f055d32865428c1f07b63002624c3ff0e6a110c1b781111c061c94aaa4ae58a3e360a4c3c05b14250ffe1aa83fe8e03240c3b24355843617ec22183550e421c9c380877c86ab086c2218465130e10cc24c871b06aa571401182da930f086c2fd844308ca4c4c24c463d8802296a1ffc3ff130e1cb41b7837515ca1e4468c8a1b0c792b964c3837506de0d7c1ff862115ca1e446248ca51a3a153c6508b9918de0914ada4d1d976a31d4683824525f9))))) (q (q (q (ReplayFast.packedGroup 6 0x4c8c1a94e33a65e530465183d51a35260e0778b6086a71cc41a98983148a02da4c1c73512c31e447e9435384d61bcc38d878884d709ac1fd835308e6258407193170321258610c8961016d0d4e38f860f273d09ae39887350e6e260c135932f22a6170c52787350e6e3f4c1f18c2484d709ac02d96ef141509ae071826b06a64b343b88617261e5bec38643538e364acc05b426b8e3609ac983878684d71dc49668e3306a61a8c97f826a9c674b3438e8771280e1b1c814426b828e1cd4b7e8e332d9215bc7278e4d1c7e592415582a710ea375c71c87b504d55bf6399873509a938ce7198e4d1c7e14241558dd6ad93293c6a44e338a02143c72082ab1bb1260e07187730e661c7439887350ee21cdc4c196ff0c364b3498780b70e1a501c26a83390d465bec36392ff205238cc2b78c470e621cdc4c180e32dfa5b2452793f29c671dc438e86c70e6238cc7158e4f1c9a395c35786671b895bf652796fcadff1cc439b8219149e313cb7ec7310e6a365c0778b76adf7063c155819086a70d4c05b56f980964a22b7bc7330e6a4a221a9c3530e195bd654c824515e55bce5ba80ed16455bc61a986f30e195bbe38d871f00ce01ac2d849a18e621cdc57a80ed18b9258639a87371456258407789a088b30c941d6845904e95bb61b196eb857a1082b74c6d30c5e1b1ab73c40116e55b960688916a6871cd42279342a00f1cd41e69103200e04fab71c46509295b8637a8680a5cf007497356df84b61b6432855b18daa56c2b6ec74f0dea1a0ab6dc56109695b665dc8d35057a331a604cb9318120af462d50c786460c7c18b90c6a32711fc18d9192adaf11a497494f2adab1cd42fa877c81e7031c0fa80f2ada717cc2fd81b08f53153c31084c70c82147c3d456d1a8ce17e4b63c0550afd47468db854d23a151762a8945ca1cf1b4c168843708661cac06e89170d95416631790e69eb35b1c7ac81bf20b15b3e2fe8584ad9b0fbc99256cb874a5b02b64c7750ee607aab63c1c11eb129ae5358a7707ba29a2b62c61709355b0e39b872ead830c9413a40ab8a8e02aab5fc59119655af619b82e0a0b71aa47675011a6fa1e2a7e8c4c30c81384638b859a9bd3198433390109bcf37a470881c11bcd37a60df81bb1bd13f3e7e781bf03763d9a7e7cf5b0382416a7e3cfc71e5d3d967b28f2288cf02dc23396029f9b3ccc7e781bd1fb13f1e7eb81bd1f993d967e381bd1fa13d667b281bb1eb140a6297852d0c1600a40a24ec5842220b6401882c9d4b3b14752815502a63baa752cec51d3a05b47524ec582d605a40a8903e9d333a640b590289d333b140aa8e98ad77009c08a56b980620242b5bc0cb025d5ad606581a2a45b11240f64215a45a0852b59c5f90c355ac625684d8ad5f08dc8de56ad88160652b55c5910b955aa60188072ad4f4df424c56a58e7e1cf464143f7a8ce17e40cb818f0b020fdcb51c0db02895a8636b8bcd2d3f023c6a3569d811e2a0ab4cc01b2d31547e1b4841c82bf057c1038fbd2a3e3aca9fcc22505ca4fe240acf271e422054792569b9b0604a464b569980521362b4bc14902a63ca2b4ac317069521a69be849a8f8321a43e0569381ae04fab48c04702355a3e25784fead1b197ca7d881311b61a5ab45d37309de5a26007801512295a1e45d85f10e9a194a5c8cb910dc5598636a9660ac831b44b205381888e4e02b42c68f0cd55a0ea7b82aca57b1b5c95e568188162dca2f6c5f30c1a17b20bec17d2cff033c0a0551981da5462b3ed67d18de0f8c5f9567d87ba0f64608567b81de51a2b3cc33b047d59de1b083d90d8159d610b844924ed59ce02b8266a90f1014a43567184fa02dab37c43f073959b60718e02acd703ac2bc5669843a18f2a43c6d504be4da48c18651073612b402a80f9005922ee39494870be1180e30181a30fd622eab33c62f0d05599615c92f2acc71dec2c0566186ba1aa4386565f8a5217aab2ec3ed23f1596e02b95c6acb347942eb56578cce197c8925655997234dc1ea8c5ca51b017494655f3806603240dd80bf034657cc03956538406163cae756518a8a53f2b27c7d9242203d2b26c065016d592e19980b6ac9314fc25284ecac8f03240f981a2a643143c29a932084730b7416c82390d8959160fc903aac87035c48b47d180661f4296fc20325bd590631486c6ac7f1bb4386563d8dda1b1a4cec5f5133958ee1e99188a05305448145119875a4462b1cc6bb0a59513e229944eac6f030403a56358c5e4e42b19c1992335471e8e381c4a6ff1c9c39281ab2746110c9bf4cb78a8e088c65b56318a361b12b17c3d907ca24a2b16c5fd237d58ae1d4904a9d7b052c0a48ebcac4f01a4033872b0e460f32b0cc3630f45584e2fa85eaabab0d7c3d1556f8dae0d6c386538f88824e3aa74c7572a154e869c882d127414e4636993909dff0ea477f4cb3829232ca873c6cf21cd5196226956e8c7b111431e4a438bfa290a132c44d04c90636220818c9f7302ec7dc52878be63a6a0d4c5f70351094e36c8252a41b10fcaea5209819e53a233bc5f90ced1eee05c87baa3d3053c94351dd810a51920efc44903bd467615f9208a09f0c648ce4a19874a2862740c31b0f9620bc8274cb78cce48340734cb383ea573a656c80f0f6201c40028270995302047404aa78dd614b24e5c055236a045a318c6312319) (q (ReplayFast.packedGroup 6 0x244442e8f3691b30c5410083ad04ee203c8ca8133284a051c8bd8e668def196415c80b51bca1ab437b862f2dd223b4b20872f1e4256349684317862e236290ac7851e6943c606c90f09173485403a46079172181aba3c13d1e355d162c48327048e5d0c32f8f3705460aac7908ed51e51091e032880b101e492c4029195026604bc1d483ad0006032c7948f2b053e501c79080b71e4a0cbc1238f26ae870c9ca7d82751e420ea4ba0c29f1e515c960098015025e1f74138487390e221cc8ca920f025e00441385107837206ba772c08306421f1a09cc067028e0e841de8e671e6604e47978547220e0a06b928f38827304e427e8067077a3ccc73380a9028e0e847728f390a863cc4ba080b705023c8a772c6591eba19fc3378f251e463cdc75185131dc95d0609c9741028e0e8403391071e655d069678f2eae7f0c6418f8f27252e3c921dec1391bca05fc1de8f2b07820f14b9e8f2f1023151c1dfd64d067a3ce21dec13900ce051c1d08f331bca20447338197077a0efc1dc8f23220e3cbcb9ed33f2319441e05480b10a12151c79c80b7066e3c94113826f1dcb485403c48119e3e04e409b8067028e0e840578f3303063ca423d84671e5e14fc2a285471e623cd479c80b706760cdc1988f231e4a3c9c113904f102206e448b8f1c88cf119c8c6893d09fa160c7e98ee5220d4ffe92093feae771e14795573986325cc2b9ac48504253b6676c8f2302b65cd44388875232a1ed409881330006029410080711e56399cb9bc3392c995cd676c8f2302b65cd473380c10a124a0c3d587d7026204cc00980af09d95cd692185471e725cb619d964ca48753f4796804b052e3cdc283964909da3cc424f8ee69db3056c18c83a91db23a1479c880f244e46543d581310266000c052820100e23cac733833d2c993f9e36d972d1fce3c6c1548f272486051c0c58f292e623b6618e85470cce0ea413a880f1026465443a8ed90261490e8bd87c91e5a5cb40248f212e623b143338873241e53ea7f3cf392e5a05fc3e48f2d054645ec790801b05520a5c0f48f271e463f9c1d08ec524863a12b99c2a91e4d5cc614b8f22ae5b1624b97972d1e355cbe2c88f32ae5b05fc09f972b803645eab42d6851e695c9679196ef867602dab46c3370d8614b4297802b0bc60b84a0082da91b30b941a346978cba3cb4b87850327ea236434b56858b163cca784c0831e1154860419473a80e3c92949c2a31e6e4a4c1518f370cce151c14f8f331e521d8c34d88d710d6489ca3954978cce151c922925d28e713bc00a80e6a527141c79948ed85ca23b2948c5e92345217632f85151026217437086af25223cc247cc319044200141138f25066a0b6c17183471056496403a8e67117f0cd4b2646e18cbe0c6437046e38cbe0c6445f8083010200347928f1d233e09c4217833505c6204c16e885d0d5a1b8a45fc31900c224543e5952f104e088411388bf1e420b8c79286e311f24fac8de86ad085646b2000c65f00025c92948c0af00d6197c18c94071e4a1454409885d0dc61ab48bb5275840a07f479a85e91e390006000800d292d422e78d9417252140e643987b325264fd2812c1831cce407e2848f329053089c414901981ce3cba414c227064e0a8c79082e504e248ac32c83a127a23cc435782c5249620a48be802903d20aac78f90391e513d66b87968c9d8b199c250854709e9091e11282e5048e49d46c2d3a9233535de1a4847f03ee3b1266ec425089e46f256ccad916ca36146bb8d09114233727a2c6d706b25bba79fcf5928e52e3e5c78eb92116055c80f4b8faa4205640b790189607187cb424a7d94fa0ba41728f4494fb3cfc173902494f3346c5a880ef183d16a62d4872e94cb299453c8b0301da2be253cc0e901d62e3a532ca7d14ca03bc53c556da12255b2b94c04d02395c9e02a811cae4b0c9c3e1572399f65c863c88d6a8dcb0c8c37256678dd6599ab8fc01309d929ce5398b7101da2c7ab8ec5e103655c6e7e78fd494bf153c52f85d4ae33091460b571781ba06baaefc4c120014ec62b78501158d3ef631f8d4c9d671b3caef86ef0e193a5e0cf91e69d074ec4224811882bf56ec1cd414d9f7a3acc0af8e83029a3a5a9e5d3cb09a9177e2ef9180ae2b1884a92c73f2a4941ae0cf906aae27023c07781caaacb15342dc85729f9b153c07585728dcf1b9c7e651e58a3e55942ea4fdf85d20b9c7ef505da3ca176a7e3c7270e561a02760c08f0a7939ce2a88d9e9ce341747e34e6f9ce23b0473782e51ce53b0617382e91d811a1e3938686ae230b94793570f9e4218fc796570d837a083a769c43d086d3afe424919a9ce339c475f82eb1da55b863a7862f2dc10dfe015802906fd5c2e12b9464ae13154428f957b11c21ac2b83c5fd2e0b1124a3b570385a21104b7fc09b06215bbe225825706150c36308830c9c2f11ec23c8e16ad931e4454355f1a6b216ba139c22304e51c5638a8382945721ac452426b945609acb6480ed2dfe57c4b778a4eae0301dc952d2a52c915bfe3988aed1292293ab64c7310e6e5b244d88a4f189d5b2639b8add8b86171c5444a2b95ba1cd4b778a2a95bb09ac52787310e6a2b746cb54c1a3a61902997c5c916a93a863dc8ea0a567187c6cf52778e661cc439b8c5901de2dfa814c2012b9d09ae3ba826b06a7087493b426b84d6) (ReplayFast.packedGroup 6 0x525a371c817066a1b8c7928f37044e20a40738e67220e3cba8d1c67d01ae3c7406d80d91d9200a401080a5015e07fc0f981fd1e6a3c7c79592cd04920ce479c8e671e46441c7979191a03e02aa883cde50cfe169c79b919109fd18ce0fe8ec9018a00a411384171e1214540d2853f10161744798924b0a661ab416445a989fe18cc2d44fe78b4e13fa7acc6bf0efe1cba76cd6970526399a764c3150cfb008405b46798cf219f26f4d4ff100e10ea50cc787130b1c8c36246338d7e14b2119c02b1bca08cc1bb93c10b464632119c6330db6009c6f2814529c61d54119870b0d05083620a8f1d220e0832329cf2304463cbc073881324ba21d43299685028e091a329c547064e199c0a3806109ea13cc0078653048e3cd2329c2491e3e07e43e380c31e4e3ccc15485071e6d12ce05f816b00e511ee409922710ea1eac277800700ed104619195ac848f3ccc0998f2f04923c7c03282471e6e141c05b84111e4e030c23d878506760cdc7958f231e4a11fc330851524ba20acb4a447b9e6e3cbc79c865d1e4e019405b831508f6592c144827d1e4a0c2479082e5179111ee79b8f2f1e7219742a382491e3e3c9c0618f230d0a4a4cb458acf055e07d40c18f1a8823019405b8f2f04923c7c94a930f06623c8c7958de90d0a0d441528cfd08f63ca2123d73305463c840998f2f2e720a5c1558f231e52091c3818f38848f092478f84850446030c073925d258904ce1248f1f00ca04cc014801f048e3cdc1548f27055645ec79481911e6612142d384670289091e09984b1003e00a41248f1f00ca37948bd8f33048e3c6c97f85a703060514794846727f611ec1e08f2a848f04cc2538f2d1e6614342c18065016e0c5400f917b0d1a12cc1248f1f0242064414f82a508161044b8786531e4e33ec6b58d4d08fe3cac2dc87851e72092478f81f505260a7c7918f21048e3b22099c065231e04ccb388f2291db0eb451996c08267092478f918d0b4e3c6c0fa8589231e196403288ed1e721e1479583ad016e04cc19b87df1e4a23e69078ea291db092478f8f1b03ea5d1246bc2ab2d2d217623d845c90ab08dc170484582da3cca40bc0c301823c7c1248e66900b0c741a546e181824a0a34dc59309e51a5e2898f328d0f0e9c1468f288cff01ac05b940706720cbc7928f231e4e020c11391a301822174a8244f78cfe13fa1f5d2951e4d09de13b8f328773128c292434585223c9a161cf2d09421a5a005c3a704460c94137880f24ba46543e3800b025909de2c88ed88493092413b828f1e4d09de12482772e6e3cac14982c308f23ca2161c24905123c84b9b8f2b0636019405b964b04f63c949ad82e5044a3c741a28817058509de12497371e563c6c10083b91e720ca4149828f04ee3ca47938845074e11e442a427784925cdc79582771e6e0a4c1478f291e4e0e9c23c8f3302b60faa1dcd72d049109d61498f2884933ccc13a806504923d7479242499e4609dc79b82491e5e198427b8f2d0a1a145440988751d5e162cb95424984ea09dc6f282491e3605fc98b9305283e45ec19885a30036007c15781e9231e0ee433d42499e4609d49488f25044e09dc79b84f71e5a1434343941f22f63c84b87801f005e463c32c95110a2a2b34405815b100a3ca412482a52e211a1e791827525223c944768f270662593227bc2771e6e1f240c58f290ec63c8c0bf8f1b07521dbc27b8f2f0cc2141c2c88d6f191a3574343920289ef09d43e4817f1e36051c0258f23252245fc49e8f250cb2162418f8515048e13dc47b42759e4609dc79b80651bca3ce432f86e100963ccc3e4814702fe062c78d8f29075209d4ba18507101e3cbc8ca917f127a129c3aa94ad0b121ca43958131018a261213ac2771e6e1b8479987c903163ca43b18f231e72197c13a8f2129f6204c46d869a84eb3ccc13b8f371e463ce432f832704e91b8613b8f371e463ce432f83271e5a3ccc2868a1904eb0a6c14f8f271e521d8c34d88d7244e21f4b65827104ea3cac47c86ad0dc128667ac8f2091db089c18c82771e6e01940a3817f03163c6c79483a904de02dc407833d108e3cac23c83ea84ef09dc7978fe711da3caa13bd73105463c8413b8f2b05563ca450c880f232a0e94ba58f1b2e923ccaba5c17f22f6007c7c657499e523cac0ad82010266163cb95c6171e6923b614b88ed1e453f9e7f383bea5f34be4099551d8a2250968c784a71e594b46171834491db0a8c79082ab1e52286492e882b101e21641548f2708f20e941928fe71e7223b4792929180ca3d72476c2a31e420b941a180a508b909de03282771e5e3f9c476427780ca501c79282a31e420aa4793831f04460aac134827704de202c92593f7259a3ce43578f31246e4b3a8d1c65f11db4b3479c427787423c8c79483a91e3607a40bf972a84eb029c032851504ea09c479282231e420a7c79483a5280e3caa006c20100be0eb400687c724ae49740088276801b002c006951c91b3020c11395048def0c54196832f1e463cac11383ad04ee1f74a76459f9e72151c2a485431e5e3cd479890590c22468a27bc6590b123c8c1138f331e362364795833d0eaa080c79a84f70e52167c34544f79e36080c79a81fb1e3a19642c482271e662364795832f1e4e0cf479c8755016a37942d884f70dee4a4479886af11da3c84116802d01ba))) (q (ReplayFast.packedGroup 6 0x1d4c1e5428d8c6604c479780c501b63c6c96f87e110ea116c79182030b263b24146867b1e4e13b440b800f24ad18ce22d8f2301b63c6c10181311e5e164c76483a10c660e9c7938f29102e0a4c143867b1cce3c8401a80750f6a1a1c94688750cb254ea33dc29505263cdc2858e6688b71a6c79381311e5e116c79c86670cfa04c479780db1e360314195832f1e4a3cac1d6867b25bd116e34d845b1e4d1a6e06d8f1b040604c479785931d92031440b869b1cce092478f8fc11e6e1e6c79c86f711ae48e237bc027010602147928f310dee1b0cb5e479b902e036c78d820302623cbc2c98ec90ce3199c33846f781c23c740988f2f01b63c6c0628415085e3cac1d692df10ae4d9a34dc81701b63c6c10181311e5e164c0708f1d1d9200a401386710cce3ce434d8083010a3c9479883370d860b840d685328d37036c78d8ec9040604c479785930d030314a0b92388ce34dccb4484f481c303843388f3908b70084b0440e19e4e19f440b86711e72038479180db1e3607ec0988f2f1d920314014833d066e3cac79283ad082e116c41481a50a7e174479886f90a6519c60708f2301b63c6c0fd81311e5e3b2433385470cfa1a0479388170ce20eb446c8f2a8d0319f40988f2f01c23c8c33380db1e360cac792972f0ded19c60988f2f0a8e036c78d81fb1d9202040708f230cce244a070c0e107d7205c1f540e18ce2036c78d81fb010204c47978ec90d363ce407083391e5620a41d38f29052a0a4c79b8e670cba1e6a070c08101b63c6c0fd8ec901c219c40988f2f018a009c340469b8102036c78d81fb1d92038433881311e5e0314013833b0d030a0c1d086808ce304c479780210a8e5bbc79c40e181c20d1619c867c84eb1a6c90a40e181c23cdc13a8817068909d606d8f1b1e56038479b86711e7209d40988f2f0a8e1fba414c1311e5e036c78d87ef810207ec0628ec90d035cbc92b427581b63c6c1d382951e51038606d813103321a34070833b0cf90386afd8fc70d021ca407041318fde04c4791827d0cf904c613a8e670fde196409883a101b63c6c0148de5075a0ea44148f2b1e5202940fa81fb024a3c7c78e848f01ba037c9f78f250a2a489c3d5910700f120a606d8f1b02620eb47958ec90fde196441488f711b30cbc19a8f271e4a205c78442758262036c78d827501b63c6c1248f1f03ea20a43f7867d0cb20cbc13e83351e4e3c8c792881711b120a64148e670262036c78d8cad04eb3cac1d683a704ea3c8a656c7ef0052008405b9407067a167c8c6482981b6505c80c80a9015e1fbc32c80db1e363b24062802900f246342c4812f232a32b479186751051406601480c5015e036c78d87ab0fae04bc7f3c58923193a8ea398f2a8fbb036c78d80210fb91fbe014918e8fbb4c3c7959295075a3c8a343cec922ce3c94041928c8263036c78d8ec90052006c8c6918f0b1219640988e67049219f478f917b03ea09f40a392f91e4504c63438f27102e00a48c78659231a036c7648f33282e04c48ca87b1195a3c8c33a92e51e6d1b8eb1b800504dd04c606d8f1b018a1624a0b81308d0f036c78d80c5005223dc196832f06563c8c7958f25231a463c2c4865929c219ee3ee8ea28c67036c3438f1a8b53505c03c445b8fda497411382c9875a09ba06dcec9018a00a46f280d701b2036c78e80810cfa468c3718f3906620cf419b833b1e4e3cac7928f23102e105c030863305923cbc7f38f350b523cc480e854124490b2633e86e31e720cc4793833b1e46035c78e833d1e560cdc7928417044e205c8d18ec9059248ac13883a50cc23ca479b82ab1cce19ec0a39025030201e478f87ab08fe116a33dc67d0dc63ce419d8f2305920cdc792833d24560e849918142859319f43718f3906763c8c03080d71e3a0cf479583371e4a105c11383311e4e205c8d180811d920314014880b24ba492c3f587c70592069429f86ad20c518ce33e86e31e720cec79183371e4a089c1988f27102e0cf479580d71e3a036c06c8ec91bca196433d8f2f0c661fbc13846e38cfa1b8c793832b065a3c94791920f1016406432c8514a033483c405867d0dc63c9c1968f2306563c9411390190cfa1b8c79380d7065e036436d802909fe469c9ba520f81ae3c7433e86e31e4e0cbc795832b1e4a105c1968f23044e468c76480c50052492c3f582c9034a1ab435790638ba214cc79846e3a0c63cbc3718f230cfa00a413e918ea0c71b8c791920f1cce017406b8f1d0cfa0ce479583331e4a205c8d180811d9203142a387cb20c620bc0dc928308ee11fc23c8f1f263e3ca2941c8171009483e06b8f1d0cfa1b8c79183391e560ccc79284171e56092478f847f102e4fe41448f208dc7205c8d1867d01ae3c740408ec900521b8c79a8549241e399c9418f2f252219648c75291902e54bc7848f211e4a0cd479587932e814a0e40b86672a5e4a4c790520fa346018406b8f1d01023b243e392450f96483c9418f2f0cce039c4898015000a0e8427a922f0b12051c0a15283a346035c78e80811d92036c06c80291bca1f0c883c91110531a5c79b47c38f864a3432c803728491b8e01486e30a8e4d2479746e380c2205c8d1867d01ae3c7404080db01b23b2401487cb105e483c3718f2b1052399c12488ff1e3d20a68d1806101ae3c740408ec90f8e00a49a48f2f203e) (q (ReplayFast.packedGroup 6 0x1a4791806704663cac192845e825b582479c868d0016399c09992951e461a1494b80b71e4a04b419785151e56203c9138859117a1eac098800b0d2e399a106c147027904ce099816da52a3c8a099d6091e72002c7338327252e02dc792812d065e1454795880f244e216445e87ab02663cbc2a380e68267002c733951d0016399c098c079028e04c4a0b40e78a161e52005c0e71e4e0a6c790828f1e46002c79b80650266582479c865f29f6203c42c80a5014e0a9479482491e3e59341978f2b074a2172099d64d01ce3c9c1478f23054a3ca40058f3704923c7c18a8331065e0cac79c8f2b1e4a197c0fb8f090a9213ba073c00b1e6e092478f8065102e05b405b831501ce3ce41068289053e507c7918f29028e018432f84850a4e04cc4028f35105620bc2a4925d26e21f2a106c0e71e72019405b8315102e0d041248f1f1e42083479182932c960ce413e8f2909363c9418484850a4e020c172925312ea209c36e8bb8841b002c79b8315102e092478f865f044609c48cf925d05ca20ac79288ff066a3caa073c00b00ca02dc40b834104923c7c007833b066e0cf47918f251e5611fc0738f21055e20549fc919d07420eb491d8f1a81cf092478f8065016e0cf479581f708fe0cec79183371e4a089c18a800f053e507c7948147074a4c54137904f1e3a203c0dc885901ce06ba0b6c81704923c7c032800f1e5e09dc0b68f39016e0cec19b833d1e463c947958083044e145423f81f72a0a203c92e853f0a8a200c4158f311e6a084475381b91e42245c14f8f1d262a3ca20b6cf2f00163cdc1248f1f063a0a0479082c30f92051c3298247041a0a4c79a8f1b1e5207e40b6882d0a650a0614492931e4509de0058f3700ca198432e8280841b205c0058f3704923c7c03281f504ee0a7c1498f211e46088cb9f866104e2203c401820d1e5654844089504841b07d440b800f08fe40bc106845884ef205c1a082491e3e3ca4242834b1e56126c1d383bd051209dc79043bd9e523cac1d382491e3e07d4090800b1e6e3c8c1e3866113721e4c47684e518d90d2e1a0800b2e6e3c8c1579293077d05b640b82491e3e003c1a588ff090a3cac794818324c1002eb99868d07d23ce40b68f1b04923c7c46b82471e6a15241518f2103ea017c03288172e720a5c1558f231e520ea4742800b24ba3caca9087c682db3ccc34683e91e720ef41558f2908ce3cd42a485270b12092478f816d05523c9c29986070ff914ce40b973488cf09242338f1e8a4f092478f81f909df3cd4233c845048d0ef6007813f03063ca42338f2f001e05141de8f33028e1a341248f1f05460fa47908f39048e3cd40fc858b05523c9c40b84850426194c40092452485119e00781451e660f4c1248f1f00ca119c242973281cf10549b34015a44e21ac073801527e911ee18c8817001e496492e80790dc6051c995941688bf3c6c100908a88bb142428794251e5d0fae314865487d31c0c79b434d875223ba196c4a7123508ce036812d11ee3cbc78d972f282e3c6c036812d11ee3cbc28580a9014a029c05b80691e461984b92887309dd04b673388171e4e02a40078331065a0cac79c8f231e4a197c28a881310ea04b4797850b1fda11ec2c48147027e505a096ce67102e3c9c1968f2306623ce432f832b1e4a145440788bd10b20cbc79580bf1e3e04b4098818104663ca2098c00f027e04f42c485a707423cd422f8609120e10542e88130825b3c6ca0b88171e4e0cb4791832f1e560eb41988f390cbe0cac7928515244e1eac4079195014a23b40968589000601dc288893d1e5908ce73383d30d1a0fac1598f23074a205c79380a900ce582479c865f2d96203c4099227108e236c3d580b7069a3ccc0b787630a2601dc1f4869908f600bc01b83810c763cbc7968267046645fa22dc47910090d163698312851b0ce409ac069016d04c60db8f1c81c3142c9fa40df80d2592c79287ab10fa02dc19d8f390a861b9206dc47f0425003e6f2802902623cbc0708f1d01ba037c00785470a8a14fc79c8f351e6217a47ac8532801f19f414683451e4604c479780db1e363b24007813508b63ce4333800d1e560cd47928515102621d4a188ec51e6246047964135851a0d1479181311e5e036c78d80c5014a205c79387dd06620cac09a8f391e4a1f7c33388f888b70a341a28f2301b63c6c76480c5067a0cdc7958f2504020eb4953400f851a0d14791800f1e6a038478e80db1e363b2406285e91e62021422d845d1e720cf47958201251d117622d80e11e3a003c79a85e91e62174414683451e4604c479780db1e363b24333800d0a4e3cac35783351e49116e146800f1e6a036c78d80c5014a205c79387dd06620cac09a8f391e4a1f6443f845a868b19f41998f2501063b241968f27102e036c78d805f06723cac10088c30ffa1f2c42d87c70fb603141a28f1f08fe117491c88f11db1117610082130252117222dc0e11e3a04c479785d10bd223ec798434581b63c6c0988f2f2e5e0924733867d065a3c9c40b80db1e360ce4795820106663c940418ec90d010a360988f2f01b65cbc78d400f88b63c8c1a2845b1e46003c40b8f27065a19f2007cf2b051a04c479780c501b63c6c31992df0fc221d43ed845b1e46080c2c980e11e3a037402f8ec9004e495c772800f1e4a13d419986590506) (ReplayFast.packedGroup 6 0x15d606487d08a671504a07452783da01340f541ef80a6013c0f7451581aa44ea0afc4050bf2042c2c0872d0aba157c0af44f18d66512420d44ef888e1b5cb6a44e59ede14d484c447b81a206c2233c04d0135117e07483d702e2559ca34445d8986084222dd3830ec91166376935487e3340464683d5185d0fa636b94ae877f10bc2f343bd880a51921a5c5750c850c4636982d108820c4212cc6d704b248fa199c6ed0f110c7e37780b68633131c320431786da0fc4083839a85db0ae420d42c3889e07aa143c44b04ae5b32140c469264509de3c88d2884eb00a400f811484e709cc5b680e9187d09ce07580ed1635001e0038f971eee0b947c542718ef21252137d601001e09bc7df81651d3909be0ac814f1d0d09263999528848f0af4852423388924e92113c449087a06ba108c51f2b165172106c6cf1e225ac4362416d863e3c220b3cea5171d04e61b182452dda0af478581bf070d04d63549486826703bca89857882630bb49608382825b1cdcb0f412b889a2932092cecf2d0d032e065927e81cf16e48c540df8d2a192206dc6d305a21b2a058c1132606000a03ccf95241a01d60689404802b1b6412d9222801f04ac0ad816f02cd00360e091928017112424c4007800e43ac17490ae800f0bac17390aa800b1114b2e400386de59ba000c00700063cbc035801500ea3c8c18c800b1cce205c02e800107d202dc19b8f25010600143e38f0924b219649b29424800b00040018f2f00d602dc19e800c8003000c797806b0016399c00a80751e46205c002800d280e3c94058865922fe3cb401b80011102496492e807101ce48aa000c0031e5e02c432c918f093e13f40008f311e7201ac002800d280e3c9403c8f37001e379447e85d10e0e036c79a81f903fe3c7c78e918703a206c206dc5a70c2e54fa058c0011e623ce40018f2f00d6001400694071e4a1abc03a8f23000e005418c86e8800b0004798808500063cbc003806b002a01d47918319102e02c478480051d4502c600a80751e460c6440b80011e6202140058e67000e000c79787c30cb211747994005800e005403a8f230632002c733881700ba003c48a8913000a0e841d6922f041a3c6a03cc0011e623ce40018f2f000e005403a8f230632002c733881700ba197c33f91dd001b3cac10082051e363cd442192fe8003000c79793d10cb201d40018f2f002a3ce403c8f2b000e3c8c18c800b1cce205c9678589001a3c6c2d38f331e6a08140588f370a260002058c0031e5e12bc7c6407980063cbc035800b1cce005403a8f23280e3c949e88659025a14547969227006e1eacb1b850f1e65001e0018f2f00f2001c79c854327a23cc2003c0031e5e01ac03c8f390a863cc400a80751e460c6440b800b1cce001c22f8f2b280e167c9674079802a01d47918319102e002c733800708be3cac0018f2f00d64b32003c0031e5e01ac0058e67002a01d4791800f1bca001c09e813f0742168c2d38f331e6a15242a08f391e620fa425780b70a260cdc792922b244e1eacb1b9365005e3cb49ef931922fd001e05780031e5e01ac0058e67002a01d47918817001e051c09c81450b4e3ccc79a85491e720fa405b851300f24c1c19b847b0f563cac7928801244e48ac1d28f290302036c78f4003801e02c40578003000e162409f8139028902c603a8f2301be005418c800b1cce205c05840e78742003c0a381252e8d037e33380de800f000c033800681bf19841f48f38800f002c73380b7203e005403a8f230632002c733881701563ce41f483370cc23c9428a8813244e21d43d584f1000e58da001c01500ea3c8c18c800b1cce205c78d80df0cb204c479c83e90a16039c2a28f352e5e5cec1d696c1101e489c8ca87ab29c2000cb1b41318016399c00a80751e460c6440b919081bf3c6c00a80751e460c640058e67102e017406f8f390cce151c33885dd122a244c461800502523a2a06fc01500ea3c8c0058e67102e0fa4330850b01be3c9428a92270f5616a206fca0f1eb901d609a83331e4a0cec79c8015102e002c73380751e6e037c7909253062e1ab4357882b1e6249643a693651e59037e00a813500ea3cdc06f800b1cce0ce4795833b1e72205c13e828727a23ca4797845b0a1620bc81c40df845200540058e67026a0ccc792833b1e7201a40078f310d5e037c9b28f2d00ae00b425384ad1e5e1b34285865d04fa35b203ac13506663c9419c8f2b06763ce400a80751e5e19d49e881311e6101d609a83331e4a020c19c8f2b06763ce418a8015102e002c733805d0a8e01d40998f310e9a12a48c086ad2c82136493a80570f963c8440d93f6826704d419c8f2b06663c9419d8f39002a04c640b83410d5e0a541458f2908f2205203ac13506723cac1998f25062a00540058e671e5a00dc28288170016399c14a828b00ea3ca479087b308f20b94919412da0b21d3200acf27002a1c2c79b40b1a03e1e5200ac16d002a197c3308f391e5e0cc447b40158016399c096806700d201ac78d82331e463cbc2858131026627241d683a91e563ca414c8f21044600d403a87ab10d6489c00a82711e7202c413a4133825a002c733806b1e5e142c09880691e46019c119868d07421d2452e81331e420a6479487631e6504ce1398035117104c6096813100d601a434686850f0a5322098c00b1cce)))) (q (q (ReplayFast.packedGroup 6 0xddc7614ff58eae09fc9518fed88e602da7f2c7250f0d1bee23986fa9fb75cf43454fd98d223f1e466887b22c93f0e0cf926b106220e442487f92336120c9004fc1817a48e27dfd1c724d5204e1ac825b0d52416c409870c9f63270455b4f97833e3c227cacc171622067c6014813889e1de412d86a91da2094c4094f778ef23d627b7c6a328e93d8687e926a9eb31a8c5c74f438ef21bb479cd1810d893b3e12d83592a121c341298ecf10274db44094f378c1e16a279ac5c7265d3cce08c8c4302293cc616686c89e5f00a400f811c8757463c1d544d18eea543431384d12ab22932793c61b03023c8a416c60f0ef6113c2238f23088e1104307882d1e4e4e7c8b995769e5b20d4b10482d905a4c8a795c19f0a9e3caa56fcadf10013caeb2c951e98cf469425a85b097db2fb459280ef18cd3ca658683e3166d3c9e91e9322905b4c1c91b43438102174c2a095888427030c1a1882d04252b7e3ed89aa952346d4b93427384e62b7c0778a909e4b15649ed4f23843e186a44fc207113d3c863c88b789e3f544c8f64f1d9e3a5bcc07580e9188d3c765738a7701de2a6278dc84b08413c2622a951e9e033f6c75e90209dcb5c5c8e581ae9d3753d474d8b2307ce2c4274dd4f507ca0f845a846118ac2184474d87512be13b66b4c8584864b59f461d8d0f07aa325a190c3250642430a2d6c56127b24d642d64ed184b64212764d4d90bd53b162608132861b1bb418648558e4e1c8439688549d873a8c7014ea5835e17c2751c0fb021200b24d6c1f313591b3631786cc917b17d445e469b83e61a6a2cfc0370b3d0b2619282c89d3b11048734b038e762c0a1fbc21d07ed3a362fd91b2834f18ec0d34b8f971e210a291c53f0a45241e38e89069d171014b854e878c5e5b72733c0b92d5137961ad92bc9b33053cb294cad8b16594262fc1bb2c8d316e367963c98af01a4b254c518dae44f2510c5f51441076e0ed8466989b1b4498e4c458d9e3ac2621c5592da130fe2fc8586987311c4b0a4c2d889a564260ec0c723d1302e1bc910297ff1b3caca4bdd8dae579a5cac5fb2bc92e3e77c95b296db450495c4b21aa1e550a571c01b20a92b2639b94c2900b20147fa4a85a8722a1254bc43d23812a5625384b10b0929f65fc95bd18a529ce2ac91f32c2606c2526c05323ed26b605d970c935707ecb5b498182ae0ea490b80a725f525d617396b8922b110c22795dc8957012c3e4935d286e096c26c84d50956290a361c3370d864e1a3dfc0bd0f7d244e3928ec2920f1c8c395955091ff043c07f898090bb187c34785b910b923ee33a884291f31b5c9a148f787b623c622a88ec90232044ab7485d90ba46da477c0eb200123b61b491ea91b75a8c984858091b31d4ca11837508de444a46bc0e32af122f69ea874d144122e62e1921c90fb17045ee408b811621f462f88a7960a1c0c78b487da2a221cc04589ad114e21f4224877d0e364042453c08b187230b4a648c5b0d261ceca5b8bff0ef617e42f98c4518a2170c2608939112e242c3b283df06a62a5a43ec9ad011630b4a648c5b0d2652dc5ff887d043a2a5c52785c9189a13f40a184e923b121f65908c390116532462d8c2d135a4df4991878d22c2313427e8703172a027c274808f1f6121ce61686d518ae1a5461c84c30116532462d861f296a233443d8d990ea231342de9164908f17e497b45998e6a4f72045c08b0c1a3142045c87d188a30e461684c110e624e4447889b0a9e26b404589e1108e17fc30792e9189a1c348fd86a318b5022e4d680b7062a30e443e8c45185a130443991db18be17fc4d58b950c1a183c9748c51189a154449c873d112a223c8e8888923be226c274853d0a6e175c2cc8c5b011607ecad891dd09aa453243ec8731872185c30991db18be211c39a887d1642229c5ca809f011e4f7430688b9087a454245ccc511642302c0d9819f1ec1229e5908735135a50044f08c0b114e31440d9819f09f6417c83284891839229e9ea96d52786156c3a694dd0be121f639a88470c26476c62f877d08924542439cc2d23b6317c2de860f18992176a23889490b7187c348866890b3131c2a680eb2945211e30b8779135a211c8e296a6908f307442387470e0e1d9a42bc69109d24512423c79118bd21163ca9167086520a60778578904f03bc0e2481b8c8651b43ef4817a1e63e7417391048d9b1bd49b186cd0da6102240ac7532b55204e189830908825af2408c447259a2dca407c6a92dbd201640285bd24dd201640285c10b8e3522402cac70b722b2233ec67d14fa3d0a3f7c12907691f7e1b183868fbb110c0d591ac8f871b5432847c1a186105c864479b855a1e5619c82828f27067c104845524024e4ca8f47638a3e535435843eb8da20faa3a4c43d2dc51c561b488f48def00f426487c101251ba612288c710661c54321417580be01740ba46e5a38a002a371c1f5041d1b2e0b092d88d370574af9469981d203b45a246978c3e1d0438c468786c63b42340c68f2a4519fe7fe8ff11f863a347ec8f011fc919f60438a7d20460bac819467b803a009c08b4675867211d2338cc291842131c611465394e6194c07580ef1529194e57180e9188518ce3768ee28153172c45288a710d6200427680af0152083a304c5450b1613b4303ca2b0b9516a696b878a8b3f143cb22925b0965) (q (ReplayFast.packedGroup 6 0xedc50583cd2a0e26ec0338a00940727f44c3805b076e282c0338a031376289c500ca0110fa52e2500c3cd00ce01945004a2788020f32501c3cd07da541a4f7c3cd00ce01944f74a01843a06524fec40d079927e61b7901893eb0edc52249f38b7646da4f7c21d2d5927ae2f993d293d317d49df49d19cde3dd40ac867c8ecf1d9c4dbc7251c05264e2e881a2901f1cb42c243cd93263c5c40783cd07a6261a4c9c80f079a0f4c3558986930307aca1a81e692ef113c185496b814a01ca498c2570559228e076909c8b2b044422696cf0e5a0e621e6c3cd23121654afa47698b2243422cac7690b2a228a494c06b00ce01945098949148a29742df84e91e0a055c82548a3a3120f3403380651252228c0ca492992620f741f38928926327341ed89489147081c3b4806700ca064c10c810b076e0f343c888a301c61da48c48a13148a25ac51c854d0b6e15ccb11889913121fec0e5808f144d228e3b49189079a02d4035806900ce01941b79353071e11d43c889cd1426291451c89e50b6e115483690b914663bdc86c9043006a26023b4c7692312458a407c79107991da603380692312454c1e3845312260f3403283e107c625240c9819501c6081c80589e5269a08642f6896b14a648040cf8ebf0fe119168588667216d04b636b812c8b6b131c42e45958ea6542a1e6c3cd136e1da44f48ef913fa1d6c83c89932b920f7c498859513a20da405a8475140601a403380230f120ccc36d8a0105c218947a28977057a13c41d383a5205516563499113045e48343b6823d04be038c4f789f90b86131430f92190c890f3677c89fd140627a43b4911300d2019c1e683c71226542cb13835f0e420dd4229899313a216543c385b51402316c15c96af25e6203c42689f9119212b44f545b58c4a183c2ff89f30b7a228c306855113e9165603480672226280c1e6837513a20f1ca85899308a60d7c48987691df227f439d89e90d2601ac36d86ed0f0a28042da862513e613a4334929f11a61544425859513e93be63518ef89407280c3a789fc9407280c3a889f294071d4c4f484e90ed216f40358069136e437cae4876913d213a42de806b00ce58aa3b4ca030e8e444c3b48a02a2270f4cae443b78c1e0eda885c06b00d2441e31786f5223544160718586a2071cb42b382d7087143f646288cf1092209441d81389d2f154474b50f38e8a3572875c551090d100e085840321cf1cb470150bf866a2152857c5fd0b0d42ae0759564a1330d8c419926311ea08f430e87c2a11711bc199456b8be617e42b550858eea1272832d6db259d418e0478000a0bf3f4c69285b71a353d7e03f80851ebd17962f284b4a0ab147c5d15051a2d61612827c0630a8e491a81cc5511a2513362b78041099940ce39785678ad2159a817c2190bf60b0a2b3c567005928ce27485b722710b3e74a97270ca90b263698637059e1b1a100c201075a28cc16450258b1e26aa216c42d2e2d408e6a18d79098a362a80fc6350c6e3a8a80ed1fd0ec93da63478f68a033119421e8432a00f02b45104ff187861e527f7c0011fde0b9c7f84c999932401c55485b91545401e2dd85c7195532665508c990b82328a7efcfdf00013ff65d38b9707ae2a0a7fac44b04ae0e7a7c2c523253259227bbc46500153d0e23483ed2c153c9e1f793f09d871004aae4e9b8e5a15742af95bb02553a3e2f3811f2e3a1602409c0ef0a9a131ca3c47df84ea3e1211dc44f16d6113c11d8b7f06ef1de4409423b889e20b45bb8f7717061d0411d8b750a9a112c5918441167e0d8c2438b6084771dec11d858704761dec2bf80e3089e08ec5b08b6b08962c8c2208b3f06c6111c5a8882d16ee1de42a5855b0aba3b441ac8b7f09860ddc3ef8b830e82121e256861f23a50dde5b58b7906c62e1429783770a3e20c4885848724d51f7e2958c4486ef15448ef945d0bfe532485f8b828477113c5b58377047617448c08e8f118a31145c18b610fbe12b44078b7e9d1f113c4168b77047615441bb844b1646110459f83631d1e187431787a30e822e0a747c23b0ba23d0c1bb423b889e1dec5bc855b047616023efc6290c5e2dfc5c184ad8d22187c7e8423b889e2de42ad837712d6110459f844716a2112c591877b01c601542568b371d863a3c418926b0fbe3a6c11e80fb1d4a12a4ae393df059e18dc11d4ec388a61d4c306878a9d1f21242ad8594895b2de41ea84551d1d0dde25d844f16d6112c5918441167e0d8c2238b51105a2ddc5c28ff506ee2cdc1ea8455095a2de42ad8e0301c63a3e9358831109216568cd858d833217b2256c7450aa23b0a1bbc44f170a3fd45b584bb08962c8c2208b3f06c620b45bb877b06ee00a42ae84ad0952129c7528b790aa21d4c7618741170609fc7474377889e2e147fa844b08822cfc223882d16ee0ddc74d8b8509762dac59183630ef61dd43a98f271c06038c02a811524d60344aac80cf106222ec8ef8b79282651742a8851f1d8616342ca90509e4f1d4c5c284bb16d61dec2a587290e5a156c5bc94130a3e3b0c3a08b8304fe401c10885ff0b1a165479390509feb18843128b7f002a2e0a761c51f0f4655821bbc44f16d612ec2258b2308822cfc1b1896b105a2ddc3ba83771fea2e0c3a086251d86152c2ad87a316f2220caaf4ec38ea60ddc701872f1d4618b497343778e5a) (ReplayFast.packedGroup 6 0xec62a783b11ae235bc31087630d1a203436d865b1dc655bc6468bcd06d2423ca2c480d8c42147c8f28d1d0bfe2384a5b8c8d06d21d0c47447638c42153c263945512f6231439c87530f460da464643b18a9e131c1d8868f1ada18843b186db1dc632241b4873f0eba51f23b1c6210a3e153c26387631a3a067c4708b5d112659d449c85c7159d0ec62a784c7101a2724aa6897b0db616e43a9875107623562406c4c71ada187c39d885d2982356c1b4828119151ea637687a9101a24162a892371a9120363198c811aa6353c30f880d0e2a240c48286ed246e2014434c00f043a0d742058868920b1a3c3b283df07b22b1cb348c228f5318cc36786ed098e153c3d48d6f191a187c1b4874312e253023d4c6330d9e1bb44b8854f098e0ec464483690e7e530430e86c5246e146c6ac94f901cd0ec6263861f0e762174a608369246e320a134cd5f1a9a35ac2a787a91ad2147c4ea8d670e9e1bc4a6488431dc626342ff8453190e17541b4873f1162241442088e90c3a2794346868304d21d7c1d849e58e7e1d941e98f2b2aba2d6a4eac51f0a9e35ac312873b13aa1b6c771898d190e0da438a87cd11d21e8c48188e31162223c35b91710ae60af40cc819f01c62f1c5ad89e50d1a55ba4f2c76507be40bc56649d58a3e479435885ff11c252dc4748369190d1ea63d48d5e939b18bc62291a5171925c634693b88f533534376898d001e1b3c3768d4d06ba4df419992850e4617fc30b86c50c7a002c28d8a4b14bd12de25b8d650f2233e225bc95b2e4612dc4e2854f12e253242ff89cd19fe147c3d485d50d1a22cc5c788e30dae51645d649cda99217fc2a789cd0a3e1e443d485d50d1a22cc5c788e30dae51645e649718a9e131c26a89d51a0233fc67e8f690d1e3f4c4b889c893ab131c3c88d711ade275491b8d5d0e82106428f852f09fa08442c5913e8833188428f854f098e41548c5947d112a10648a549d58a3e131c36d90711a3927363c88d709393147c9e644b7896e27166a989bb8f2233d225bc4b70d9b1a8c36644b7ae46131c37684b71a0233f442e923719ed12de4ad89bb0d1a0f344de852b005612dc62d8eb306b20b624dec00f0d9e1bb41e686c5261e1c8c19949bb801e153c26386ed0f2235bc91b861f2a5a357446287410f460da46468fed29e526364c68d6a9363003c98794f2931b16e491b8d5692b733546678cd319b6131c2a7898d19b2147c4d88cd70de253244ad85ff23c526c6263885d0d1e33444cbc75112f52636667854f0dda256c49c888f23be48dc668885d19ae5324adc8c4493131e4465e498791d217fc1b494b71901260e00787531e8525ee28f84c70f5247349e649718db648da4adcccf0b7248dc66846cdadc23a1c8d286cc92a71d0430f92da8ce330bc6118c2b0ce230a442e8c2492931e445a049458142528402783ea926b17dc007843f035624d49d1810d220525066a98a171ad524de00785672cbe00b249ac00306de10fc0d581ef233253aa35fc5f30c1a1ca439185eb0d7e1f92498c5f30c1a1bb4367878d18b61f9421290e0925b17cc494c60d1e45249e22193bc92472c4c1228b5a923f003c96448bd801e17d42ad860d0bda244c510915d0e4622f416b8c5a9227003c306960f0fc9243e4c18d52901f1bd4b1a47e58c1a1e1a3b5c4c719e90fce007824d2b7618d481943e98c6a14aa1e6c6cf2c7d0edea15871b0e4a11943c6843d1e1a518c2f9968d0bd50d2e3bc8e82844f183430d419b82164f0a095c1cd043d02d6007810d2b1d01ae0358ad307b63232035c3dd07ce2a72034d5f7185d019e067813e80cb43c409f405b894232da012c4492491008e407839c80430444095872d0b010066873839c801f089c02d83d3079a01a40338065004a008400c89ef001e01ac3af83df07b2249c1ae955d07d232941568749123e06bc04d89230d461aa411e8937125a023c4a284d91282187c261834b1eb63d247bd8e7503363bfa007c023001e27f44e6400f93de0f34007876b1291003e05a89ef00b60f4c1e6806700ca003c10d8166801f019c03280210032045400740b580ce016c1e980692c4e244c4f783f329d22b24494402380b61d7c4f7822707a60f3423b80b500d2019401280190046541cb17898d1d860fa41ae895312e202646528749055a26f435186a905b208f404789c9138a136430f84c3069639d47bd890f1f0501ae02d83d300d6462402d83d3079a541c4e6406b876e27f44fa805b07a627bc4a483e9044e16fc094806b0fca13a48858a5c8fcb26241e680b500ce008c53082db13f2279415e903687d30f34034806506ae24c2035c06b00ce412a1dbc3a113de27f4a1489b085eb023c17a422780b60f4c1e682272a0e26ec1ef83d9126a59a44cb422780b60f4c8c48a1280b70f34010801900b627f44c383b714161cf450194b31402289ca5c85c1148a256c50485f9044e2c8408a86d70d9e1b5410d897b0fca28341f48245034e0664ae889d492b7016cb3b95151376402c4ea422780b60f3403580690042006439a8a3912b628142238227087a124c245809913aa39c47b288431ec219845074a0580b61cd451c895b0032166436b8a050136418c4bd4a39879a006451c4a45879a006407180ed01d228249338735147357bc519c40f0139289e500840b079928064fe898700b6))) (q (ReplayFast.packedGroup 6 0x42bc7018057297d3da66b58acd0b82355a7b2c11124193d762e08d3c9eb7359456585c11aa9286e2ad8a1a9e871a5ca60883b097644149354f2b88aa3c24a2288ec80d301a463683d9181d01a61f180689e4705140c94981930230ba78bd17b05652e563e482b294db1ca43968fda930309145e645e78bfa2e545218105043242bc30d80510bce26024fcc9ef14d909a633d839c816f09a405b89c588ca10f41ae849914a6185c3c644f18ea613c224bc21d0816125a1dbc21b139a3dda03cc07906a318341db407988ca3adc4fc836f08021d2424b962306a201e205bd1db016e2712212c42505d9003e00790509df3003c7ae4ee5801e58322b3c00f0acd3b06007960e9d7f003c80f4a4d801e293274dc00f1d353a8e0078ea289a3003c26848ff801e23fa408c00f10213ace00792ac82bf003c0af4135801e04d228ac00f0a293a1e00795c28dcb003c372431f801e0c7a741c00f27fd3526007965a879f003c1e74d3f801e5b5a69dc00f2b610dee007837a949f003c5274c2d801e4df25ecc00f2c492f560079486971b003cb044b69801e30b2590c00f2b8d118e0078462959f003cac64ac9801e56ea54ec00f1ed52986007929694bf003ca034a5d801e4f3a4f0c00f13c1294e00792e8948b003c9664a1f801e4c3a4e6c00f238909560078254805b003c016490f801e45aa35ac2d105d9084636b8b8e816f476c13480b719f6340467984c7141a33dc308885d111e33f48ef874f0de253243f285ff19f251744e68cfe816f09a405b82110f2230bc4878a0d0d6a357237fcd6f239e323235ac2691a8e25042a68577111e22648ef883b213a32343a9846f23760ccc2ff860d1ae251746b24211816e287c1348a0d0f222d844a08d5d0a9a08442bb80e3080a4832108cd47112a222437f8ec1179902de0078a1f04d2110c2fd82190d6a4a6c3c88d651a8e25046ae861b0bfe02dc10895851ae21c6c9e94a278bf6110c20793d3034d287eb908a1f148a04643c88ad316c23c7410494c504d213546a389411c023fcc5138413149711bc9914a45801e287cb90826914721ad43c88ad3185e35bc6b2894101da187c2a78577111e367c5ec8c8c8d6b003c306937f0d6928e60078b68943f5c84134873709aa287c3c88ad31a8e25045b080eb0412289c91b86db0dda24b46b88d650a3e153c68e94190aed289e56980eb1aba201442c909720022f3490494012092185409491bb1919287e00787370bf6103c50181a7149e2012506c00f0ea2287a4f7c0ef01d62a2249ac6352a71204e306893487975a4c1e546ff86de1014b114569835e15a477245ef8c1a17b4a2685ee84d3476c13444b7912e5592134c9ef04d212dc6a689c5001e18342f994c9296e353c640861f06d24df480888130f1a1c9438d8d510db61bfc2f684fb0332512c5e044b7801e12dc134860d26fa4202505c08f1f512816967868a9027003c306937d250919c600784490bee283c3be870926fa4992308ca0b19e512de50289ef04d217cc3088671025a12dcb91467184d2281430685f3299218444f797230ce20d8c4098791141a33ca409cd471aba35bc5b087410c3e204a25bc60d2992280425b8a138ea6244a502ca0513de09a430694c92e46283c2078a13096e003c3a986b49427003c3068bd4941f003c306871b0d6912de50484b719e63404506ccf70b6a33f225bc7911aba32346b8854d08aa12da505c0e719ed28265d6879117992816500826894071cdc22693d294031bb430687e50d7e4a14392875318b64fbc2f649fd8776050a446d3470bdd12de31082bd096d1c06446870093eb212cb1981ea93df27bc1348747122527be1348cd5127233340078ccf098e336c30694c919ae2174b128cd093cb187c1b4874325b63c224eac0ef07b23c7a4e4c61d0572316a4d8c7270e560dc44c6c333237a316a4c3c3e507b22a72170c2e12d7a0cd43c4497b9f9a03ac9eb49719ae21e4467f494992922d824adcc2f0f22303a49cc98919b5241607683d71e3d23ce96795a68f9b0da431082bd2896108436d884d246e23a43a28cf689e3003c23483f52c1512de1b4841b09e2213436d88e9246e43ca11cc335047212d4b574269a3b609a2176d31b07d2316a134c2691a7e351c6668d3b1a82153c25b8cf3120a0bb437894c910861b3477185ff08a6351463f86210e7e4cb4474884d0f9a1a34ab795db177d1f3631088e9109a256c3e642ed920a153c6a08d471a86187c347873b05da351447488f30f461f34426889712021b6c7718c7f12721e1c3c485ff08a64cb44adc6af083524e639387511a7a16e4ab2876501c60f4c1ec93ad184124161b4836318fe3084406c44513051f3647487a311c22314ab9946105720af411e8de5177d0bb66a38d430e76350430f854f0dda1b3c3198c7f06d223a442682ed0bfe475c9968b530a361124362871d298d0bb63198c7f06d21bb4942878708a61c8c1768c5a896f1e446a343b193620f32134c00f12b612dc1d882688f530da439f88e88ec7003c05b465b801e0ec69be884284d3003c13483b11a963594ae68d6110ba58946aa43b184d21ea41d88d511aa6353c347873b0cb63b8c6408369120a188428f88e90f9a238446586b728b24f8c15c8bc1047a379232dc00f1aa2188428f86db1a3a238432d85512c4a352232dc98723c9) (q (ReplayFast.packedGroup 6 0x260c4398363082e2f145658d55190a09141f288c10d0220c46b0883d19a9105e1b196a5082e09145e383d911821a0441b883111c620f4680862128b254942a88d3c9a032b446ad8d6d19ab523c8f54bc7990631fc645855116b745bca2c441786c65a9453d8bc3177e2f2c5cd83e50aa2188428f957b0e2a42f4458883f0bb6105c8f54873984a2e2c6108c2710e62fc42a894590c421ea4470498399a22ea46698c0519b2318c2a882452e2922f639a962c8dff1bfc6148cd500d622f45ad886913052b36205849a930702dc39a806b0bf24de45e386771aae1cf45668f6907ca03a49358f61106e20c434688e31092260c3bc8b8f1ace0d749dc83cd0db6517c6b44983816e19dc6ab85f906c61cd49e98d411ad20af4b7683f3033217bc6af48bd816e19dc6ab873d0bf2335437f8c2906c601ac39a867111f211246a08d5f178e16649e985511ad20af428f90bd0c4a359c3a796070ec51bfe0358cd513060da422280b70e6a17e433b93d3025a355c6a08d69178e0af419f8b5b07e6357c2ad860d0bda532451081991ace146c312933b0d6d0fce28f8551033e455c2ed433f8bf204b42228671043604447bb95eb03d501ae19f83f31ad601ac5698d01016e3ad46178677117a27946ae8d651ab2038c2a887530e9e1bfa4f2ce030e4a356219fc0b700d60fcc5698d6b0cee179c6ae8df116c2359475a8cdb185e0d8c2a8819f1a02286c6b789e50d2e3234429841d27161d8c22982b91d661bcc13d833e9d6b0fcc05b806b02be2b4a1f9c79107e601ac5598cfb016e1cd42fc8677117a500467b8cf9175a15440af8c0f048a35643a9874f18da33f430f95249ab356143b143f380d602dc1f9879119f62acc6078cbd06c617e433b85e719ee2d046f8873d19f2067c2a88a1b19fa187c34b895b11d2214c03488b1083a1d4ca2785d69437067ca6488430bfe282622991e692b71cf41b1861f0d1e3d0a4a4c54b2cd91f36a478d5887e701ac05b879102be2aca1edca010c1a401a058d59d144101ae05b86770bf20f6c0a387352e4602c4a62806b28020fcc6808bcd130230bc10480e9071220e43fc969f03950fce3c88cf7175a303c2e0873d048a03a41c4883b121a1d9434787cc80d7051c05894c507b602dc0358d01185e336c10480e920663efa035c06b0dae02c40a394c52e4602dc33b83db0f2233dc65e8c0f0b821cf407489491ec102c6b9180b70cee17e41ed81b9028e1cd4096806b087e16649e980b11a025a8410489291ae2351c6ae843f0372051c6b285510a3e23c40cc942307e604a464648f1a99e176a1f9c36f087e46b40a1802b0a62027c7a640b18372051c05883e707e502c633b85f9025a06e45048735087e4f4c0a3879119e633fc04788f10ab618342f680b1299246ec51081992d26028467e8eb50a364b3c99d8f4b1e8e1a3c68e86671ea20a547a048f199fe33e46798cf70ad21f3651c8cfc8ad3147c39e85c108b71a3c3b28903110a14e2035c3db03725c8c05b8677028e1cd422d8d01179a336c6ae90330ad201ac3a9905512b635c46b28551143515a605b83db19b640cc33b8d5d179a06e439a88f11402156c2f6860d0f9a532464687530ad123c605b83db19b640cc33b8d5d179a35942a888f11ae2286e49c8d4691e302dc33b8d5d1aca154466d8d010e6a415436687531ade2794646445bae460f6c0dc80b70cee051c39a8a0908b60f7c82883e70ea633dc65e905511e2256e2ad860d0bda53242b448f199fe33e40cf855112b5116e05b86772e4628243c88cf7197a170439e88f11402183467f94c91442188415e8cfd0a361a3c22d86b691e302dc33b83db2e461e4467b873d197a282467c819f0aa223c467f895b927233ca4a4c68d0d1e2e3c67e4939a9aa5162478c0b70cee33dc67c8551197a1cd437686cf20aa1b34391875319fa1b1c636861f05720da438cd08d0e31116634686cf08b2287cb1f43dba0163dac4a480b70cee1cd4b9189390e6a103c1ed8677028e3dd41b08f830b8234045e68b43106220f447891eb19b6114c50d88431eb640446b74939881e0f6c51389391f06256c50488c1048a20c441e88f111da3404229884321010f6e1ef83db1a011f36795836919fe18843e682bd2896154421086db19f2213430688410f1a114c476500b9ed6252405b86770e6a5c8c8058a27192232342e08c82a017402cb9180b70e6a103c3a9905520f2210c49c9071028e5314504895b048a498c41b8821210234046b884812bc142061b187910d0233f283cc45320e324e40a394c51412256c1b1824524c620c4424841b057a25c282ac6ed0d9e280411cc33304720bb2828c06b18d93dae4a48f6b016d402e8058c6c9cdf19f40ac8e6e930711144c18c86a06f11144c18b289613067c58450338332067c1288d64a05f3ac43a788f2a0572ab41f28c04a03f2ab41ef898318c522f69e18109117940462a892b2a0171e446464fed8aa2067c2ff91e69fb7243c2c04ec19d821e1a6f8c5f90ab64f0c2f6860d22b50fce1e98735156637c41ef843f06de08bc9068c6d00a604043a9846f11b20a1c1f993aa87e301acaec8d0084a3156c2f6402388961614011855f0aba098c128802c80d301a41f84f83a3ea35727bdc1b724593ddeaf794372d9d3c9e0888f269eeb30bc54485c118493dae2fe81110042) (ReplayFast.packedGroup 6 0x306209bc13714f60a240c94d61ad2657f26afc7290c1a3b243f24249889e09226aed2290561356e39e873b1aab1e446904bd797821a4c5eb4d418a564afa69ec04f00a607c2680c76319b311cc37994f299af17ec8df4cd58c3a4452669c25f2d9909861ab8024849f0984127802c8ca3243c3284cd18c5618b421d4a8d889a531a328cea31c05193e00d84d30ca21a34af187330c9e1ca43918a8c990b348c60a8cc12dda2eca09dc7590275320e918830e8ca31a3432b865109a60f3a63fc68d10210eae31583aa87a31d4ca0e880707a1310e31291e4981717e439a81050432179c8578443280244225e6c79119f92f2e3c88bc99a5e1a4c67d43b18d1a1bb41d8418d86b206325e3c5f30ef92f1621e84612b812efe293809d24592dbe138870c96bf156c2fa8ea501a217c25acc7790e1911b6236876296af5a4c75b443b822610ea47fc5fd0e5223fc2c043cb86ea3c1c1e58de896a702d40f84b09ad8e16023bbc7770e192b4662184d91e492b363e482b0951b29342c245c78b8e2a342e08c3c8b8f16e42e38a8e8c631a0c3188684959703440da4a978c162dba544cb0924d510ee080802c87a30dd423783d12d2604fc21d80272a0529ee1bc95fe94371e446974a0586ea110ca11846f2d260f424facc0b2b550c5e12e8316939311049d045638ac63a1a4c1c0d1022d260664483d918550526205948481e70524079495b9d36160249cc54f2b3649aa406c6eb27711f7e22296e68f9b087456643b386d204a48f583b3107e038c4fa47198572379237fc5290d8918f62fa855b108e3a3c9cb85f08b1b086c005448b940a4d8a22fc7df0a59116e1b48403857a0fca19fc20908bd08e6b4c800e816f1bb436782388163476c05b806b016215a403580b708b602c62018cdb1ad601ac05b87350bf219dc69f93791aba32345e68369067e2d8481980b1088a30bc4c08c2d108635bc30f848b1aca156c3069339250a2134b768d708917210c6b7861f06d21d142a891d70e3217fc9428d70816340cc33b8d5d0bf21cd49e98d471ae20af41f984211aca213c30688e301610cfe2018cdb00d634fc6468369016e19dc6ae87450e6a17e49bc8d6b0ce2179c224833f1aca2b4c9e98c2f130215441eb8d7124c6188495d440380d6100c05b848b0ad3119421e87350bf21df41a893d3152e2734932916d036211ec76c448b816e01ac201845b887a105e36b859888071bfc035841708b6100c2b48d3f016e18f43e6880d06d2122c49c8369048a0f641c18681106221242c6874f0de2210c3f284532bf2358a2c6cd6d1ac25bb42ad858c9273022c5e38c2689171cd42fc93790cee23cc49c848b184924e61b4824507b21a0449c8d6091e71b3c376874f0c5e23cc62249398ab618342f69285033249ca245c5f90e6a4f4c9bc8c270ab618342f68847250a4d6404f8c211512122c04783df02523d1a406cdf119091f36589892316522d641b183d90d021834a648b5c8c7b1cd42fc93791be22f122b4c06b1a7e1bfc20b845b080602dc39a806b0bf24de433b96a50ad218f43e6880d033e24e42a88c251ab609141ec95d09273067c1b48a1b0e32022c6b6824507b21a02406cb1316ae248c5af85512e291f3622d86ff016e19dc20b84030bf21cd403593790ad218f41b496a5101a067c49c8551184a09141ec86810f9a495249cc19f06d202dc33b806b143621a449c83df07b22a2249cc36912720914a9289c9046924e67ba8bbf1855203636786ed16262d5c49183d90aa25494340861d205e2d7231ed6a517e22ca46418363048a154450d8c890c3e56da2b4cb8b15fe2f0c5cd83630aa20f6450d895b1791100e05b873500d617e49bc8677088a100c40693d30ad224e453d8369179618f46aa8d3d1306356a31ec3690e6a17e49bc880d088a4f4c49c86772d4a18f415e8b5306d22b2c7ad83df15a23584421845323d6511420d4ad1888a1a3c3b289031096106c22996e68c7b19dc39a85f9101a5a9422293d315a2358c6a285c107be156c30685ed011e53240cc8d6d0d1e1d9448187f3038e081c31e4bcb96be2d645e3c2bd16a7156c30685ed1442066428d842128924dea53dc5f9206e31fc6458c8513070af42ad860d0bda28840cc851b26764dea49cc6772d4a29ec5e28bc317962e6c2e083df0ab618342f694c9144206645e4851b0d1e1d94481884b11be547c91a8d1c8ad31cd49bc880d2d4a15a44c18b5316ae34f46ad819f28b224e428f854b26752d4e1b4855116a6067c50d8bc70e33188415e8718978f2b446b685c107be2efe30f868f2a912d6e480876496a72d4c5ad8b5e955b0af485e4983a06e320c63f8c8b0f53067c2a889388ad32bfc5e18bbf17962e6c0cf855122e218843d488b088b7105c05b873500d617e49bc86ff17522cec22d8c05048a15a4669860d299252dc4238cd718c640ac439c3610d0115a660280b70cee334439a806b0bf24de437f85d10aa221cc3bc856917520914376863318c60d841ec95250d0218748178cd690e74de49e985699a7e260a22dc0b70e6a17e49bc8ba90cee334439e8445080620349e9901f155a318c6668cd90b82023c2b48cd30c1a53245108cd70a36116a2b4c1290b821cf42a8851f0ad2335ca6485ff2816175220bc0b70e6a01ac2fc93790cee1bfc33885e708920cfc45e93d31a7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xce45b740b58ce2097412680b48ce3113499e839f021a2b3a05ac44d016a2b3c1cc43e787be0f9c593464f86de10fc1179387086509a61b8826887f32e641228c7684cb1194421400b8d1a0ddc005407986d22ab2005c0b11ace002c1fc868d00f2193c36a825f16d21f0c39582648c9f1a546b3800b07f201e47618bca87f3340434683f388961b5c7a2825706b2459c18982b1055e1014a7b407987f21a4c0058d671a021a342fc80790daa578c3278acf2342097c9b487c30876000ca3386710f2231e45a68d35198e5b646908b2906d20fcc694463d8e7a1cfc653407987f21a4c34a800b1ace34045bd8be5196236fc6c5815f011e2bc43c883df179210043ef8079013e482c6b88cea87f31a4c0058d670d1a0fe436a825f23061f0ca2094a10e5601545ea91a10ce21e4468b8b4d17722afc2b4c08f1d0d117ea78853a87f31a4c34a800b1ace36745bd8be51b161354260808f0f221d7c5e48401013e3e621d9c3dd07be2afa1bbc6d51311002e31e80b106ee359c34a8693001631541d9970714350ece34a869318aa1a3459d8693163e1a5462a94d101421d743498b93186e023c34a8c550d1a1b549b4879118362d9c60482df1f11002e1bb873508be17f41fc837708be17f439a8d010eb61a34605800b0daa578c32791432e0e2a1420986d50d26359c346936905be00b4ad285310f2234d468596d9290234a2005c45f06ee302c34a8d671a024e9c48286930d2a302c5788d01196217f410d844906ba002c22986770ad236bc1d98cea8ce31e44685445f86ee1a3422f8b3b0bf21b5c34a87351ace1e4427d8bc888bf117c31ec6d50d1a262222fcd670d2a1a4c5bd8d01196236fc5f2836106ee19dc6d78d8b0f22023c5e4856919d60af41f98db70c7a117c578819923910dde1bb867116ba113c4c04b5d86ee19c434680b116771b5c76749d58be62ca24ddcc8306150dde3388d6706ee113c2fd94770d2a359c1ac8791179225c6616858c86ef1b5c3498695137625c41bb8d9c93771b5c349869506ee31524b8c6d712e20dde1bb83591da2096c9b6831292e3170c34986951a0232c41ec8361167519c63ae89d50ce2359c4b88c2b0d1e30a43c88b67181d25c64ea867112e2110c4c0c5fb28ee02c24b8c9d50ce2359c68089810d1e25c46a68b67137525c66808d670ce227544c0868f0eb62d741ec80b10f222d9c5a089712cf618944188d9f0a9a2dc65278cf696bb3404643879116ce31b24c0cc891302353c5ae80ef0f2259ec67e8839112e2c041a8956523da36aa4eac75d0d261a543388d6713aa31545b38a1b8f22306a4eac6930d2a19c46b389d50bf6110ca3b83b7143527564ea86930d2a19c46b38d9d16ce3ca24eac6930ce2359c68089d507b20d843c88b3b16ce2d3407792ef0982342a5b3c6d50e660d7421e9187167b118c24c4b3b8d261a545bd80ef25de2cce260902293ab2ccc5d280ef0f2231e424b81191926027c8314989ade21d8a338c75d0ce234040588d670d1a26240458c2b18462e2c5f88c05057a18943c886d50e860da460793b90db61acca2593b511c2066447485ed0a9e309a4c4c9890bf634043ad867101621ccc36a91bf00d226ec68080b10daa1a3439985fb237e359c4ea873f06c22f343c88cff197a189459d80ed1566086494d8cf70a9a51f47a1952496774bbc78f84bb19f25024594c7231abd27563c88c6c931319c40588d670d1a1b5459483611312353c5e08ccf16aa3544312879119ea598436d93b5289606640cf85ed1a9526263388b2901622cec22889890f222d04a3b89d50be633e259dc67116520f6434680b10daa4da416f835d013e2cec59e8aff096e2f645e14b3d86ba30b43e6811913f23fba59dcba916763334077808f185a00043e68118965334040588d671902322c5cd8b2918c6322415e87910c4a31b4b3086db0d661d7c79688e08ce31d7433886930d2a359c3468c5517261b543c8936918360b7c1ae8c2d0b1a1f3404f81190ca63fba338cb3d16ce17ec34986951ace19c46ce97051e5519c61b083d90e7e17ec3498d670ce224143c88d0b09824bbc0768abf04324a6c690854d236e51f444c861d1076427c83f49058d2a359c5e546718bf659d422494770d261a546758af10ce224146db4b678bf61a4c34a8d671a0232c439986d5237e1e4463c4b3d9ace31a434986950d1a2cf46ce8bd719c62dc47958da32cc20af48bc8d79013e3ada59ec3d90f222cf46978451169a331ca3b813313aa17cca6b4b3d86c20f641ae8ec50daa545c59e8cdf16ce30b426087cd0ca64bba66fc3d9026612dc4ea84c11b0e4d3c6bf4b3d967a337c077954a9d8b2dec6758ec51b1531a63498d0118d2327c599836301de324c260875f25dd3d0e11e84bb2a113cae6b38f298f22345a12ad6f1050500862fe811121d200842c0855f04a93b665af93c29d93519c13a8ad0885b1834216878a9d6f023c7c443bd84be0ef275ac2bd011e3e1a751cbb71a620af46624e9b87ba0f7c55e4e8f8f22306222fc5f90ab6117c2f84e8781d600026f4c1b70c1a16a26b8c2bd1f0135b608c80009ad73ca45934d698be63a9225bd62101de12dc41c4d67927e1d3c34686f110860a343184a7bae7a0dfc8c642118d1a084224ec3d914f5085e10b849c95c317242e18ae09ac745045fd8a7b87ba) (ReplayFast.packedGroup 6 0x94a34cc3bd1c6519ae68a8d1f19f654c468446699a06456467a462d8ab63eda2cac677179d145e60a8bb31936347a00bc0170a2e1e442ca462b95ae16f45624595949e2f3c5594553990e30c228bc791002e17242e08b7089d7172405844bf8bfa256a0b4c36102d10fce8728699156d0fc65a58cc51d460da420d842108a606640cf8d270bda18347c743e78be604b21d9cc151822039c6094015802a096c36c8a6a802f293c00b436ba386457a136c25f20fe18ac36a86a92306587400142419b4635ec2568d50833b32fc15e8bb082d30da460141639a2a2ec44608c1280c30d6436b8a6a802f0184b028061033a058c00584450c7a01840b487651202226c00b92cb0f2211149098d351cfa13a467f419d8f22348a0b4c3dd07be2b020b1c061002e58140458a8500161cfc1b0876512061e4461540618f220182072c9ef13f22c4a030c017001651bc0308c71153631cc636854d1f2231dc69d86a918f20394274876522aa2a146b9816880c351bc00b800b0eb60184542816307be0fc4222889d11a62adc55f8ab90c4a13a4066c66b075239f2030d46f002e002c3b28903106622440308cf71a222ae4a58819d1a3e305436a825f008618145bd8b4680c3002ca3787651202226c41e890911aa240c4488017019a1114030854d236e12ec120825584be1812120c0b11f2209b2030cab71a2e018467a40cda8de1d94480875b0826309c06640e5920622448db90ab1dda12ec5938bef02d2039463b419d86c255f20b4c6d5230503363ad8413019a2adc55f8a870a9a3a7a0b1c891118e51bc00583d3150a11140b18c71153631cc63c854d2156189447a83e706be4cf411e825f27c631da0b1c3d3118e0ecc1ef8625156e2ae42a68715155608bc11e825f27c63a6a072c44d17ad03360a1887c80871cdc5464017801630a431e8791002e31ec9098d351582348c1ef87651212240446a883d113633fc2748bc90b36167422987130bfe520c33440218286415a00bc7911852002c00b83d3150a0084634804304aa31da021cc7918e631b431e800b07e62a141e9800b0b2a0f9c02188d3118e0334a2a4043973203946398c6d09d2189454d83d30cd619a436f80cd0086515443b88cd0a2e1fe40b18169039503960478c6e819b31b42618c6e808726e44da88c728c2515425f823d00860904742822f101631843cb855301ca048c0ce836b0199008654283d30c7a0ecc010825584be0952010c79107be2ae474d80b100420fce25d8fc728a900861ef83f30042234a1f9c3df157213a42fc86250cd60ea4010889d0b3616742a585510bfe161455d967f14424b3c5f290448043231c8ac8ab4802f1e44614863d00161d6c3b2890910f2005c0108c7918e61b5435495e309fe31b48b284e9097644948c184128043005c0058c290c7a1d9448488790f221b54354936909d612ec316802107e652842cc843f05be241c36e91651a162ee45a696d9011e3e2a36ecbb31a0a2d1c36e8cc0920f2eb46798b41197a1b7604782bd1f1518b600580170eb61aa4209912c89d718f43c887650d521b548c184ea8c0b1aa4a8444eb920620cc3ad84130d525424a04823d120e4bac8928c0f183613a460a4017801630a431e87651206231c3c8801718ee31b48ac8c6e802f002c614863d0162005c136c7651202226c41e890911aa1e4455e8d1f1a5e018609484e90c4a16743348bc90bfe48d200bc00b185218f43b28901113620f448488d51206237c463879128c251548ac84bf0086342c9c286211a0a13ac274866b00c209b455a81291792166c2ce85530aa2081400b860489d7189436e84eb0cd1095683f86d529a21aa431682551e2d322654a84fe94d70c2c18991672d050f9e3ad83e714d531a636b844b0b312cee05c8c6892631aa459d43ab8c4e0eaa35fc6bf126125d605c8974885b1c9c2164c8787ae51aa493c5f7124d320e01495a4990302047af442b885642fa3ddc0310f75085605f821498d300f4990460383fe180a60ec033183915d60b2857498c7030c6bb43278da65c0a055c3270155315633896548fa305943e84c2b9a3254645604623947223ea25fc4bf0c461902614c4450eb6104c542800b184f1a8c8964c098f223042602c00b0116146439f836123fe1d925ebc903120218845eb4be589862ad25ebc54d2baa55d25e7c5c9179d29b63928a6c95ab14b45af442d8e5a10b42f64a4180aa1372342c4c509862b52222c44506da0fbc3ab827f0d461bc4a648685148218c2564c72d0abe1574564839a888b2f34200c445080230b45b94bd58a9a55325e6ca3917992f3e2de8ab8979b24fc47dc6a30de21d3c47d86309797093412e83931fb5256e088895a979304a470891ea88e311c43b14bc3a07234425e0c25b06ae0ada5d4c21b0bf657bc068922c974b347cab28d14973747b46d44b9386d25baa5c5c2190bf64a6a17fc2ff01392dee25d966a90fb0f7c43e4b6f828259fc2af8e0296d300a42964b678e9e3b925aec74f12250526223835702912ca63c89052963f1cfc39d8cb095e30d6436b844b1e8a459c12b8d5c959f111c36b8aad990637921bdc4410052006c1bd898185961d8a482c6250a3e01e23efca530f191f0e39f8bce8c7b1cec31e475da112022a338c67107b20f7460d467198f20f8c5fe423f86ba0adc15a823f0676)) (q (ReplayFast.packedGroup 6 0x8f4179406981362f7200bc017027204d409281390046002c3ad818f00d21e445f78c71085651bc593876501de240c44884d8831f1d6c1318069831e38cc19285b9034e01a2131c7330f222fbc638842b28de31cc36a8d3b22861d942a68c7918c2098c48044d998e255946394125802e049409c43f986761e2209cc023001604e41fc87910ec231dc63883b318e61534aa68c6e885731c42dc8c7287f304e4011800b0f2231bc63b8c71076651bc28b8c728273005c0af8017004610acb3e875b1ac6302c6b586210f221d845f783b3031e02c42619159118a233c4248825107613645cc83f9011e04e49698c610a3e0f6c5fc44d98dae3d647ec86708857008c005879118ee2fbc2158b9907f255a4a308363119e318441d84df13c910ae2fc87350f2250046378c7717de31841d98df10dae3d641b1946f18e602c463a90eb18f1098e3129618831f2fdc04bc3e318e5008e04b8023026a005a04bc791031e025c5a782630766348a131c09701161d740118017024a346407785b91809063e3c885fb002e086404b875d00461cfc0058d0d2536348c0c78d190b721d9448188912a6233fa011c791012e34c40118097002e34341d98d2302be098a011c09700462eec39f800b0eba022c1b082450dd21a044818d350eca24fc69185bd19fd008e3c88022844f17cc1134023804610ac49840238766008a24ec7130aed008e04b8d0d1a62005c691849d0046098e68c84c710ba111469a4023889617e408580231c0600642ae826309b1127604b8d2308562d3c39f800b0eba022c1b0849d1a32145e2dc8700893b348c39a85f9280233246f88d2b0aa2067c24e80e31c061c9476087630bfe1bcc5048788893b586c44f8a8888571e4452786d7089e025c00b85fb07ce302c6988d191b2a343404b873f00161c04096875c82c70dc40b140978766025a1f3c733298d0ece3a8860f141a16a2129c4c30ed5025e3c88096833b10149dd4169a7121e320b1c7272d7a10ac3c440cd819a170c2de8c3c819b30942dc8c22812f033400b8135019a005c005875b012e0f643b08c151a7601a4338967d024a38cca9884c1112a21e48b241258daa058a04bc0cd012e002c0b4873f1fa61d944818909106621e469d812511221aa436a8253033a1844a988361182106766098d17033a1b7a129ccf5181e0d843084169819a1b5400b81638d5253449b495e30ca104966888699182903361d9812504a61114697862502d2345468f873f001602c42748163113a234c06641638016058a1d9c2530ec20f4c0b481250e7e002c1f3849d07662ecc058887d098a3e44466854b07e2225c2f9860d0af217ac071851b241a430415e8cc08767002c1d980b0893b1cfc092816904a61d840058d1102c6111444e88d30162345c2748b030752166c2ce854b07e217fc2f685f30bd64fcc967904a87cf1d841e9800b07ce0fc424e8f910161127622296230162340c68b835f090d094e0b4873f0016058c481825282c7224446381630cd10fc65838bc282d304940af8016824b002c3ad812502d20f6424e8e33182a0ecc6074169824a025c1f88c19169634540b480ef1072225c5d243f18016049439f8fd301621d9448188c7296219a20b4cc19169659ec68a4125812e005c00585f9024a0f6424e8b11182a1d8446d80b102d22e24311867109d2145c2c3810907e1145e25d8d7328aa412c46283a911a22c0a1f8d67d0142130c505416987b217e439a88f528021b5c6f881b318063e547ac8bf9202a19c42a883a7287e1a5a092c0970e7e002c05886e70a2e16f43b28903118e20cc425812501c6380c0b4866b0e4a35641f84125824a51a48ac8c108dcf17e439f88f512b6038c9e18e030b0e152c392855f0976241c68f8b4b0b7a3b040d8936d0c2e1b9a4adc8f50bf21cd439f89b512b627bc68f8c190b7a50047b08cc493df188432093410f45256e39f88cf119620ec484895a936b1cfc418890112b751a43b285bd182905a64f28168920f1884a6048f58bf21cd4a008168826b04d412f872b20fd21f667b8d1f15f63442405c46706251b7e4198b7c8d3359ec5a3466b8c42231c47a94550a9652621dec47b08710496a348c18812f005c10c85fb012e0f4c0928103089a07ac9f98190824b025c00b800b02490ece2de9092824b0f6460a8c0f0b7a1d6cb3e8125093a063c34c81a7aa62130444a88791a7645943384125a2b2233444b8c0b0765025e00b8097077a002c00b8097034e063c39985fb0daa51dc8a1844f02d2002c39f8fd30eca240c35486d5109620cc9da8611182a321466083830332426411e8125160d1846448854d236e335447a41a7877a1cfc0d3418f831e134e22185e6834f1ccc60586d51a7634446098fd319ea450c68b8765197e242480e8879033b08f48b284bb0c09025e04b800b0e7e15b47e987651206231c44881638ada19aca5d8610812f17ec00b82190e7e002c2698163089a07ac0cc809702be34547e981a70eca32fc0ce890306d23c6a0b1c00b002e134c39f80970a2e058c36ec5bd0161058e39f84d3012e1d9448188331816058a04bc0971fa645d43344097843217ec22781f1012e290ca5f90ae8cd319a468a44d38e7e038c0828103182651a441d890d04a73f4c3b2418f8bf60864521810503e207ac85793f309a6063c48793e72df6) (q (ReplayFast.packedGroup 6 0xa1c00b86d30896095c4228359101521e6193804d06212116200805b050e005c225825700060e74393872b06664fb462d425588ea1e2202dc05b04aa21141b6805b0e6e1d4c920825f07de4ebc02a84d70e6e0154080857b11a5211602d825f0802205682d80168eff3f7c7ee46f98efe27e2222cb2105b21be4788405b888a016a3b6c6cf1eb11bf602186fd246d1bfe3a98815238627d2294c63921fd10ee43c8434881313042628b6487670a14145870c869b247c37f802c80b7340402d875b08021cdc00b86ed0d9e0ecc21d824d04ba102421f836f241a4b1c4229187013a48dc2cc8805016213f41a644098802005c21d825d049a1cdc5408409121e282c56b84a927b5102602d8401002e0ecc21d875b031f2a0412686cf08021cdc0c780b714161c8c0148ad718b605043288409284246f41518043100a087c4f7443b8766100400b86cf0dda016c39b822f13620e6c99e876d022604043b5891f0d8a10ec186c409061a165c156443b8d9e1bb408981010ed608bc29482d308751db636f867b002e280450543b38802005c02d83b312c21db40858ac91362598c1cc43b388020eca4fcc52b0d8925862008aa512c227e2552c401002e1b3c376805b0e6e097454d843f241a03e48c2876b14be1e3254dc24d0e6e2a0405b8a0b0e462b5c62d91bd0ca24a1415186171d592a062008a00941702dc2958ac093f3100400b86cf0dda016c1d2801d004e1dac169c2d30ec52636ab28b9a874b08bc36786ed080226341cd810701f21dac48f8409237a57743629285055a146c30b817b016255b41d28c7718f24134637498d8e4e1cac4c649358eb610ac7b4413786da03e409b839a87931d4c239827b079124a648f802d25aa27e2007cac9001e5b0c8e18b328e2b1d4cadf942308de24d46b04103889a040c10c8ac515011a2e3a786f50c5e54f438a92370d1611d4967833529211c5637a874f0cea1e2235fd6af0f11016e20083ef002e016c2c2c6cf0dda100439b8a010bf24f4c21f8391016e1c943918f390b0919461e6830dabba00ac29542538bf224a20c7c751061a02da02dc40107de005c3678f590dda1d6c02d840507a628040219237100a094c56c927d0f2234546938b4b157a2edc0c7865084a70bcc31e876512062244129879116722aac65f90ab1981094e448863d0f220fc4129861f0e2a31d45938c711f9a2a6a129cd291a2e2afc7e68b4c80b710141e9843f06de100437686bf0d9e010c51c8be5246e000c13487af01c61b7c8f883bd108a290415c8b290f2218f41f8805b04a615cc44b890b0eca0bce34a80b084a72d1455b8c71176234446818129011e094c7a4405b9696347c5d28d2f1a2a2af45db8c771a1204a444a808f1d1220841798f531e923d04274805a926f18342f98aa5126d0d3626a859702ce1364335824b14161c2c3428bbb221a3bf41a6904897cb0a8414c83cc97bb08240e24bd7a72e3b625eac5b310092f0e23d91ac97773ae484390a120f6426c84b8fa70a0a02aa5d6c5f927b62c249454b99898e44ac18c4b8999da2bcc65a88ed1b610d16225834491434634125487d95e636846dc8ced16fe2284699462d9cde18b21d6d0dd142241241d68ba682bb057443e8e9096f701f455984d5023e3e7c89b906716ee2dc62db8b7496bf1aa4a204b57a7a2463c0158ad6968f097c83f872b07352cce39b8e8307352ae65598ab90d262cca4dacb57168e26d25abd1351de6142489b4b4f8216165a5a3c50f0a023bd25a0c79118dd2c4e67682bd17cd2c1e5838ce093df059c4f74b079a1e325c5e88e5d1b252c0e35182571d1601822bccda70af2339257dc25f07d52b5e31a8a0895731a4c34a8d9c95672acc55c8da0958b0974a134ac18e46282255dcab317c2506c6e24ab9898213146c64ab3898613146be4aa58be647ba546ca6b16d52a1e00b87a8950b0e9463e4a6b99c2325c6c487931a1d290e35190590c5e311437590a894172bcc74d8aa494131b3c4fccbff0d8927beab683a5153526d677b850522711ea657b8a7715da2bbc5588af315b61ea4541497b985a1252294c52916bd21665f58b851b8636d46d388591b25256e68e93c70d61241e28f8aee92032bdc5768af315b62f5457348f5a67e16c246dd17720b24f42469c3cf0e5d1946047897a82bb3c040ae81511f89092e789824b1e1e1942468ce770b8a17245ba489d9ce239ac2828fcf000222740de8fca8ac742b42b1802c913f031cb2795ce913b3f542828fd6911b4bf45ed85c5150516762ce8bea90fb3af4754467d825219f243cd693078d20962fc84fa8cc319848688159205919860b781572061197e412865f0cc2449a412d0cd0cba435a3d7c9fd16ad1e6e19b82d88ed7247c363475da1463de417490c28cd719ac76643a58eba0e9488c903e874b0ea41d290428ebb4f9486c46e781821eba36fc029003e045a34cd30d073d19ae86e850521bd16765ed859d17cd19a63cd84948ca3092c76e462d950616fc5ef46238b26449a308c1291969136626c911c8b7303ac2cec4c5243252ea2bcc2bd17b5137e310958089b33bac282912084c7098c68a442b8b9216f457442638b72347a0d3c88d0a5a17bc01481ae831f2d2c0cf8d268273156c31684a90be104d639d873d1a41008e3a9827f0de21a8c3184017804658141d98016824b) (ReplayFast.packedGroup 6 0x2ae05080070296044413640a1800e052c1c9844d01420d640f240a1800e052c1f784010142089c30681cd0b3a16a2050c3ef0e6e001c22685fb0296044407180a1080a101c1e9805b08021064a3b8805075a0e747b18573112a223c44c88cb11c620f4424889b0fce2c1c1ff83f909062e24055836902fa23b46da8dad28b22f7a055cab119de339c6748cf1041612b43a181290a3e2f240b983af0156256a1ffcc6b196a2e9c657945919750fe61fc8af315620da40be43f982e218440948db51b5a2f7ca2c8ce6873b328c6cd8d971b4a3684672839d2b960da44a943ad977a31f469b8d0f19960fc46968d390e8624121cecca31b4e2f6c72e8ce48297001c22680a10296095c001839d07230d6436b8f45079a5bc442a414b8296001c22683ef08020e44001826907390e46003814b0c1a06a4050824d04be097414f85672a9e35244f4824a84d318340d4872d0e4e0eb2129c6472836187c6e2417d95522b6c57a8aed15ce1d0c30f854d28fd052e050814b0006097c14f817d049702c426a84fd049505f625f80068297001c22685fb014205f4126825f04ba0a7ca7581b70052052c26e825282fb001c22685fb07de10041ce872706e606dc35f81ea800f001c05083ef15e1058e141879507f1001e0508405080218e4003839307220e2c281816302fa09a436f8a41140246b44c1804704a72284058417d82c61004202825282c7140c003838b07220e4c050840502c609a436f8bc30a5626f20b1c401080a0284003839307220e2c28183ef077a459c21a817d00b6101c31c809f0b0a2f0c0158531016213fc973816315062b6c57a8af314ee023c34884c31f55058e0b183ff1b1a2dac6c8969b04121a4481043ff8ad2130c1ff8b8310ae2dda1ffc209212a3d9c80d8ae5011e0ffa2b4cb7f17ce18444224435877a01d421a8a1f117e0ac2281c40109ca140a153cf63098e15dc447883d054e0824a5145038802016c1f78407080a028431c80070e6e038c20c8a87151a234c316801902fa027c10f80b10b2e08e62618239166e2e145c18b77167e2de43a186210d220da42a894c0847308240478f3d1cda05647b640078c721004203805b080a001c21f836f00061ebc14f8be5047224b48d88199047a140c56d8aed15ce2bcc5778af70a9a131c8234503843e2014a9a4239887e0dbc00191b1049a09749e181b1029717e411c400780b6101c31c83ef0142027c20084050e6e001c272841902962a1a272ca01034f18342f981a682bb2da40d7414b8832052c5c2815d16e9052e2b48209029621646cd8bdb1afa3394ae5851f033e023c4784419937a02dc328872318b505760a58b3717062dac5bf8b77167e2de43a185bb0831052e075800111a6023c5354007880e18e41f78401080a001c2c28961150d001e20283ef02860fbc200858512c2016c20380190296001a00ccbbd16a231f46878d25199634b422d8d38800f18e42c283ef01421014203805b0802006404f87792de20b7405884fd0dfa001c0ae8b830d222dfa0aec0b1041205740d98e710a065c6a0aec7c92d3206d4738850b1cd5001e04f815d054a1f24003867d17a22fa45f3820909ca413237ec5f9201a1afa31cc0a106ed15a65de8b511a1e15a468d46118c2236c2316cb7f1a6632d46dc879319d90a9e59b8b7711ee2cfa14ac01d0505052e2fc8bca81430a84153814b0722028414a81e5825a1b5c0f283128b3b1c942f642958142052c1c882a705421b5c40540a1852a1bf41f782950ea21aa4058814b264e016c050840707160e4407182ab054e0a84346840508021cdc8f88677156609a436f863922be152c2b08bc3068a234c4e88ae715ee558c57942958d5202c40a580a105560a5415382a10d1a1014203805b0c5a1354559880521ba3bf485d910d0b3a06e408687bb013a3ea22cecab301c647c4508859c8c5b052c1c887370bf24bb20b1cbbd16a231f469c8d0f1a4a34b404781290a3e3d320a5c0a10542000c0a5844b1e8a058c1ce414b814218b41f7805b080e101434682ab0d5202c4559814b0542000c480c75108023cda0a5c4d5100a400477e89010296050c824462da8ce12fc050862d12c318344f4874d144119f659b8b0b0cfa2dda316c2a10006028402d84070d5210143d483ef05560a9c20089b702860d1431686bf8c2e16a2316c0b1013e18b4a9a4345a2f2482c3c440a181420d1439b86d30896531a1a2c2a7054202841a2846705420284225839d0e4e04b437686130f0d074e0e98ac281432a0405043ad9bd217b2050c737075a02844b043ad81421cdc1d686ed0d9e46143c343ad85420eb400184050e46161436f86ed0d9e27e21d6c737075a02da35ec6bd0d7d0eb60508737075a258636794c6875b0a840508727073a47c43a887230dda1b3c5ab8c5b075a1b12469cbbd17562a0c5d38b0b0f262f8a050c43f08021cdc0508a01003e007450540a1887e1cdc05086ed0fca02da1f4c6c707d21b22422c08f04123cf2050c7510e461134050843f0ef210043768c5b16ae1b1450083ad87de1aa405882ab052a0a9c1508405080e016c29591810b0a00ac0148805156646f40a083ad1369074e55884551551016e200805b050e005c12b884511a60dbc001919903a60c42469c05b050e100400b812d0dda3d14166861308ea1e32422c05b0802)))) (q (q (ReplayFast.packedGroup 6 0x1b4c412438b898e1c3c380437f898602c21b9c1052aba0fdc9f381892bdd0dc61bf92d486db10f44e68b3c86d7110ca0e434d8db20f9a18dd1490bcd0c5e6ad876486233404116430d9b0216f46a242ff8a9a586209ac73d0e7604d41f18c4a85a712d436242a78eb210ea12fc44904bd0a2676c93c327aa12a456a4287843617ec2248bbe8497092c4f4413b8ab24ecc584827502760452141d553027e0f1a13cc21b0bf62ea47bd426d8c5617247ae426987a6557212fc6d507cd09760778711221e1d9212ccd9f16b5095e077959b2cf509363769640849709d456a4239844e293c10e85c6846f53c4957422d902a181435486d52a1a0d74b78936905062b3420582ae842717cc30692f684170c6c23f821283cb0c9c0288310834f147c835419d88e61e2a0cdcaef0a3e2b6a0c7d16d222216ba001c879000505ce376874f02d318bc2454167a35e05a20b1cd8d1b72147c6e141419a1e34e428f8d2c821b08b49a2410b83de53aa083c04f05fd040e11b82e081fb067c57740f98dae0d3c19a89ba816b02d46558741197102d63a187451b65016e5ef808f1b05008e3468c4d0015001e0118a39000d008e003893f00b6008c00340ab8dea5ba4a9e82cd08e902863d388f680b7001c20088fa801f15848af40078142003c00380f9241a03f4117825d049a0dbcad19623016a113439b8715027a016c3a880aa80b7016c00380f906de588c117825f241a038c126800f2b463d942268737020e1f740b940f9801e001c08580072312041c007844d000e1cdca6380f906da334c76b8f272d9a2f4c0f286fe81f31cdc007844d298e041c003805b0802040c07c825f04ba04340888bd301c6575c11e84d5100a016487c8579026e4864129410d8bf611341cc94eb06e609a40db40f9800e003c2fd844d08021cdc1cf8397021a03f4393837102c637a435f877d01f207b2085c44d050e588c5818390820f003c2fd8a0281f34f9c18282ac801f03e4003800f06de588c085860d08e2041a085c0f9000e003c117825d049a24da083d6110c9d03e60078007045e09341b79623241a10fc5e183bd05aa1d8a034c74d2d3235a202ccab31281003e527800e80331b543548988801f001c8c480f9001e0164083800700d2016407c800f0216041c003805b0802066c0c780b101c600642f985ef269a089a00ccab30032059c1ce8f630aee225444788cb10922c1c25681408337097c36a8b5e81f3003c02c8107000e100407c828704ae112cb1186d30e4e5bfc0afc2cd020311d419940f9800e4624080800f00b203e408386ed0d9e1dac169834c82031cdc1058100828333bc5c18dbb1f2e32e2080c05b001e0164083810b01f204048f88401000e1cdc05880b70dda1b3c54d87230ed64fb43c686f900560e9482f916701622984156818516f611f424184812105040657d810129be111202cc05906da001c0a04059800e462402c41379626370a02cc007001e04dc02c815f00b6066c0588ab309aa3fd4200860d0be610b41cd823d049a0974aeb85670bd6146cb47819d157623144668849111614dc583419d9b8633b45f38db11b820af427490f482bf097c0ce839f0e5a1cac1b987790ef619543a68ea480b3016c0038ff5080204dcaab8b4702be059c00c839d001e13540588059047a2aec46288cd1092237444b8b0707fe54c46da8bdf1cba339a0b3cd8d1b8633b45bf8cb51b722f9c22d8db080b3001c7fa839b0e5a1cac1b883730a5e13f425c802d00f6027c02c415f82be003a09bc737000e3fd40b3875323f2003c3bc93af049a0c5c1b681371251059e003800f1fea26c454d839a80c33fc40b3400f801e01840d3406984ae112cb11837100d1003e00780a1800e4622007c00f04da0184003873701420db43a986ff04f208e436f852884731cdc050836d000e018413686ff001e4ebc0f2c28b0512092a050c05b001e09b403080070802028407181e504ae112c34c804d04b107960f287a90032234c54682a707390286200805b04da003c0f28061000e3fd43d48019073a201426a80b1142e23bc050400f800e003c0c7c36d02830f243b1400f8802016c00780e304da001c8c480610bf204b43d488d3003247c45a7918901c62a34316967f0162087c11c400f84da001c03085f9001e063c1368007231201842fc812d0b0e001ca0f805b0f525a640a0826e801f0db49d78753049a0974007426d800e097c1368b4713961812136c25f000e2d1c668907e831f001c873839a82032bec6a084a9257d0186080836d000e063c1c7838d00c226c4080418f8202001c7fa89b08203040420084e48203001cb118737031e040433d86df141504060c78101072a044e36785988203063c0808113123e001cb1183970ef21bb462d830d0d89063e00396230e6e063c105c753016d07966d88af310fa16ec6d0418f800e588c1cd81e52312001c0c741e5800e588c39b89b7016d02ae28a88f4800f02ac1b7843f000e1d44a17876282fb15941b5414b97b635f40478b7481570fbc480800681432cdc5c18b3f16ea2de45c28b7f11a21d0c1b4854f09bd001e00380a1015618344098f54815702ac39b8007089a17ec050814b02220e2c0718405080e016c501817382e6201451341739b4236346d88af31b8637046dc851f28b6189444a888f11c6477c35b8a5129c9) (q (ReplayFast.packedGroup 6 0x4243ad86ed096a1b3c1d9817308e601aa06fc0df07a60d7452983da81cf111c9c083d10f023b9206fc0e703ca08e42fc8735021208f49bc80b10986037c467883b0712038c2c38241a5ce59ca11cc109047a0d7411c824104bb1a8c378835084830dfc05886490726233c9e48c9e84731a049f1836306c2233c41d838901d203bc5f684971541079611c81e50162042411e84c301be232c48482410eca16f432d8677189509063e1893f29510796084823d01620dfc0f280df119a232c44b890907161d9439f8bf48473042411e82390bf21cd439d93e3119624243b28659016216f42e4937906ba0db4764832684731cec084823d27c6232c484876503cb0334a1e83f8826b1a8c40840e78eb6039c34a840700d5039e0f2810901ce04d41e983d907ca2c9c53486770472211c5978b350bfe1834058845d166104d60f28109047a04d459383610d022d3400b8a390d1504d60f280e7021208f409a824106c21a04a4d865b17010906084823d026a0d841c181090bf208f441b88cb0c9212ec9ed85870abe014c08a840b047104d611e8135166a5184467883b0712498c07189e51649039e084823d01ce0f645938b2d098e2f643248b2f041a2332073c109047a039c1208b2681cf039c120cb7d106e232c1bf864881cf2cb426386870c922c944668b01112e039c59741e59622101c5868b11021208f40f283d307be299c120808b28c2231446e8a5d0292087421e822707ba2c3a120cb1103ca0f4c58683df14ce042411ccbd9043a3ab44e682a30799083644b80e683cb2c3439f8109047a07940459461119624243b2820d0cee1b7458c420d962e08e428b8b1b132e2c620f2c109026b1bb41ae8be507b504261208311026a04243c88d088213001c3c88d0104820c4409a8b4b1832293c68f80171ac604245db83a304ba079425b8d150bf21b4c50086ed059210d455e81131c062c249ed80fb16420832089c72905a504261208311026a293c5a58d63002e347c3ad82e3011e044c131868d18ee30645a586cf140204245c78d1507e233ec55c825684c70c441208135149e347c5a58c191ac60b8c089808f002e1d6c12e810996961b3c376809f04c627946ac810901f63afc392876b0d8a4f6c16b8b2084c731dc60c8d1f157a104c0748129000259fc7a3425d9a2a098c12e41139ac6005c5a58c19198a114425b81131a290e8e34683a283cb079466244b58dda48da24cc4c70aed122e3a986f504fe05a2241d6190a96380a240c46f0ea60cca21ac0e90b821cf47b043dd9636516457c41359a0204d2055c80f01550e8e1ac83cc812f0e8c1ec8096874730541ee8bf684b32cac0778c8e826b09643af82410eb6001c12c8325002e1b3c18886ed14023d6491b8bf918aa04d403584c3095a23343c8876110f60e8c1ec916518e50e8e25688c5113630545f784e90aa2166c1d1848684b3096434a824106221d6c03542598482005c367843509023d641208017000e0c4460486ed140248dc12c80b08903090400b86cf1eb2090400b818d000e090400b83110dda02c491b863d08e61e4423ec4c308fa1d9448188c70dd212b45dc447d8b7a3f4c4f28bb301c63b6a239c791182a306c2de9175095910d61208017000e0c4421a86ed140248dc36680b1181209663c8863d18de342c68284730c3e16f412c44739a0e154468244358482005c3678311086a0d6405884450dda11ae91b879108b6240c18b85bd1a42413428d8f310ec5116e26188c7110a52d429b861d2c61113631e8791198e330c6308cc10c3e15441b094c0888b1b3c7b744358482005c367800706221d6c52184510b321bb491b863d00d61e4482f870109ce304a20cc6cf066a58f2204c3d907ca2a7a203c68d072a002a202c6cf0d4620321ffc245011e3dc21fccadd26250fde9a793d1152d090669f824087df1bd491b43e7a2f61f2402389e88483294c12043e3985a126a120c24107a60d741edcc2d072f5b143c6424186ba0e5c12086f104821a8c158c35d06a109061ae82411bca31440a4916729ee0ac438183d1985a1e3430b916084830d740038311016209042e485bd17b20db4193ca8f14fe2a8c574832715d50906529835d06a209041b6cc2d0f990d465ac8c2d0f1a185c24c42418622001c1a882410bf20db4392839f985a1e221b6c581161215fcb4c8114848348dc31e8765121223544818891106602c400384d507a20904538898d188251a464e42419066231c058800706da52c4120862128aa45641cf86850aa6323a1b6c4d5000e046491b80b106ba027c27e8c2d0f1a185c0a182ed18ae126c1b682ab036619fc335889d0ca6198c1cf43d1800e0464897914d201e0aac53886531e2a141442d43978d1a0f34005435186a217cc36b8a0f09f50d46529835113aa18342f987870f1a0e5c392846b035e17ac013802905b2316c296437f8c760dfa09cc5f502710d2e3bd834a8793292c1e843c789a24d421dec44d16a50d0e0ff8342875f0d6c56743ad8ea628121d2c35107b509ce0dc8272873f1904261840916c50e762828e508737536c0f84287813a0a1c00d81b687333ac4a4887710d790e5e94e8786872b27341e643938b8609721c8c2d11d3a3c32193c24510e5079619381e510f2006c00f89e904961cac0d89198849714ac06d40698ab601a4125438d8e6a) (ReplayFast.packedGroup 6 0xd845f48cef033e36444a2808f23922bd413488470bfe479c229823884d336ec5c18cef033e154462e8da5086a4e6400087f50fe22b2c167889323be033c8f685d70b1e3cea11bc2131b66003c6dd8d011972001c62e836104be2e0c5f4823719de100c6c8423797d21b541098db304be2e0c0078dbb0e66532c2fc8d911b4a147c11b8d6e842750f412f8b831a0232e40038c5d15ea003c6dd8be91b22023c8e4819f160233ba007c73317d2097c5c18d91011e340465c800718ba0d84306842d13aa084c0078af51b660f5c8e486c1033226746d2425f8ae62fa46808cb904be370414c883504d2230214cc25f1b822fa46c88d011972221c5278db30532369451e854d2aba0f4c29e88c1010e20e4af7889701c6126214cc3811b823e846808cb906c2086c5f4837315ea0f5c09488c1106220f48f584530a4e08cc2c695d305320a9474c90168ae320dc41c88cb112e191c389849904d615c2241c733090515de5f482bd18ba3e84ab993e924c515ce0038c5c8a4f086c2fd844903da149c04e83570b1915a605f92dc8acf44c431190408acb34041eb8ca28ac33404719455b966e03bc651446b81de11aa2a9cd01274d15166808d62879f340404b8c4f19560f5469240f78f92064402887c926da50dc07b810509aa0f3cb6f45378bd214aa299c4a30a6a14ccad780928a2f1b5c4bb43f987f21dfa27bc01d2d7513ce041931089733e8c01584f68523138414882a9051e0a6c32f90b521aa32dc89942919de219743338eef05223b1a214d30b09e6447c33390ca881303242e9860285a710245cb42a788c210f41ba82a705a50ef668089871a0232341eb8ad284ff20cc448827e86ef08ac6ab86a904560ddc6ab428b84b60c4213fc3850e2e2bf2115c63b016107be37d876283cf186430b8f0309b1059e0f881ed01a25a42085c76d00921d5c3b6804911fe1a8c13f838a8093096400b404382ce1aa42fd816723b608ac282801b003e0124029804f2bde042c02181e7077a4d8448a842905160a840db9303032e3a3440281971d1a10ec09f92b4808717ec28280530086042e11593eb19ba042a021c6170432141402780532bde012402b801f0bf6059c8ed804314061a8c150918f03de10ee6808ca083df136405840438a0a013c02995ef0092015c00f85fb02ce476c11588072bae50cc22181ef0862110c10c85fb187e1c1c976804321c21c7c7c682a10b5610ec25c880519424ad20b3c5fb0a2e110ca3b8505003e014c0278d3d124e14dc30b81668a6f1b3c9e9852b063e4e52294cd0118a9145e11582d92842575c37785158d9e1c32282c22b000e099a06dd1990e56036a00ac44707a60d5c00a4503888e2ab227fc245000e3002272ca83057a2ac226fc66f09f913763eb886b0b261514b8f891889b325a426c43f187e213fa1bcc37923950f2eb7a8a8285071c941e5427b87ea1d4c234828304f61d8a268c059223912fe866854521a512e6571813e896f360c2db8d46892f35bc2db8da4846f54c42608236891711ec701447388e62a0a241c6d119ad11f66b78db31b4a54c46c8447395b6046478e809f20c629da1ccc48b0ee20e62235d2510c91117636d8ee125e5116eb328c5a889b2e140778da6886b36940778b8288132f6c0778b0a87f300047ef82eb1fd10fc613a8a9487bb2c2c0748a82879b067c629406580ca470c09f43cb8e521cb44fa43a38d220e4a1ccc27f0ea6122c88386f50da64b3c5368398861b13141864263848a098a1cec5b72a810e4e2a685b71f210e2e3788682861b13a43a091b723a222542ff88d5061a1e1a1c1c375271d0dbe3a9908b016d0d460298266864f1d4c23783ca861b1b6c42d42f3898a130c68142d7851608c46f242d388c23c1a132c83310960992143c39d1cb10a161ab897084db12ec61f42178892102c10b4265a4d6235c8cd425980d60d744b8424b850e09e211cc9cd0f990796a4487cc82e7146c50c4135847a1c62035c63b000e01aa06fc36f2332092c01481b080d701ac08480df0d2a1a3c00581e51a85037e03581352cfa005c06f8109047a2d041b087910d020794685413581be01ac084823d02e608e412c83d308120f6409a8497165632545ce8c6504c743f4a304259847205cc06f806b021208f412c873f06c2526c5be883b127e2434186876484b3042411e8c9529360d8c1328c64847305cc06f806b021208f411c840907b2052424b8b2b192632545ce8c6521fa4f8a11cc109047a08e41b086812936363a11cc109047a324c9f18681119e0d8c41d8c650712038c4f2825882e7101406f806b021208f40b9840907b2125c6498c650e76187c9f1881b118a038c241825882e7037c0358109047a05cc39f83610d022df441d890d096a1d946bf85bd1a8505ce649873b27c61a0446583631212319425a8765092e09b206fc06b1812196c0358109047a30dc347861f27c62314465890910922fcc39f8b1501be0f7c1ae8a8b092e1f34603845306d2547c3d18199033e152c2f68c3481bf2fcc39f87651842170c2de8c310cee30ca035c79105e6037c0b9875b002e1bb425a86cf1eb2025c338806b098616f422d887722c905ce06f8173021208f400b875b0dda12d43678a0128de3d6403584c308d61a1c23e844c83cb1a8c2228c450dd618bc142912882e7037c5f7873f002e))) (q (ReplayFast.packedGroup 6 0xa94763866121a205947f1920924361d640a380cf054e077416781b902564a1c30b90d320c2076c7bc80310172453caf490cb0a6614ac86742cf8c32185c2ac85ab28ee2eb2153c21f08023cca095c12b039a0a9c0d742cb84f6050a152d0d1028e0a947f1814f205a45ec00d8a4f027d0a960a3859684d30cdc86141158232045406a857e83b7058483b82691d8e43440b281db1fc509a60a394f682d7287c15a416184d205ac7f1816121a105ae0a3816b1d8e1f24067814702d63b1c0238007022a5a4499880668533001c08c4289800e046a0e5c1c1039509a6868815520590956003811c8397072c7f14253837a1744128c47b20c109363c290d68493070490f8cb28473143c28985092196435419690cc839706e40de81b5adca41820d3c91720c105ae0b590d082e7381c3be40e581ca2b1c5aa80e9184504d600b8d3919761154678412d83ee230a05ac54f01de3c62007c12d02e604d4677800718ba003c07189e50869003e0078d37000e317409a8cef034e369433b83a51b6636ec2a881b5047a3e846e0907f1a02187465c80b51e3106d60078d37000e31745f48173170606cc1c48837107220843fc8d91011e0bd424481ca834f003c69b800718ba2fa40b98b830366069c1c48837104206d424482f51b2106d60b98b8303660e2441c87f92e2636420d3c00718ba05cc5c181b3047a3e846e08d0120fe181465c87230976095c2a789131b7505ce09a8cef088606cc2fd800718ba04b4a3b8be91b8209140b9835f0e424f4c6c88dc5273a564a0b9c13519de110c0968173008611c42194173801e34dc09a8cef036a1a340038c5d088617eca3b8dc1025a2fa412281b302e6069c2098cb91c4655ac9e98dc4836b04d46778443025a11c421980431ade003c0038c5d026a33bc22185fb1a6e51dc6e0812d17d209140d98173034e32e42098b431c4642d441b93d3144e232c2868252834f11bc3a98a4b06d60eb4199880682e7001c62e813519de110c2fd94771b8204b45f48245141a0c6c6d98a3d09aa125c7128a26826b04b40038c5d036604d46e08fa124c620c44248be902e6069c6e282bd08ba15da0d3c173000e04d46e08fa118ba06cc1d88d6f0d0e130c6c84173800e31740d981351b823e849318831109220dc4658be9082a003c69b8cb922d2397415c8dc518b61b3c30e87230c86040434696f0826b1b545f4800718ba10540d9800f1a6e34043548cb92de24da416c824d1b8a0af472e884d109e20d44719263047a41fc30e87230d661b6c12a412d94a604b4229800f1a6e04d4677845529e632e2096c00f1a6e04b46d28a53026a0d646778d6f000e364462e84c104722e0c2fd840f0492370426a81731c7208642448e1a82e70d646d281b315ea268493588311072212444b92f30572145c11e8d91147a27cc2b8412d825a29140038c5d0dae1cd42fc891d19de36442078599170620b46d981731b760a2436b87350bf22474677800718ba36442078b830b3220b46d981731b76003c5004173833e15448cd8851116a45c42eb85db1b8a17fc0b9412d8dae069c1348da50e6a17e448e81b5025a31720daccef170606cc128883124d6038ca338db309fa4f0c7018dbb0a96157c0cf81b5233641a483688510b16534a128c849233606640cf82511b7509a66b781a7170606cc2b6800718ba03bc11c8cef04d21ccc71e8dff1e5e04640c48a41231e26d2134c44101de1b5c0d98bc71b7636442a784c104ae57b465c888f070654048ef95371b8908e6077856d0366588441888391092225c8cd8199033e36ec9438db3092e4b820d3c44f0bf651dc0d38d6f081e1cd472584d51572391a0d3c703034d06ce0078d01000e31520d3cd911ade04d467781a71b82130c0038c5d0366103c47c84d51c8d06ce1b18b83246e1e346d985ff0c1a3a5c6dd41a78ec604d43998fad081e585c5c18dc51b2233bc6dd852f0366069a09ac9e10dae11042cc8da51ade3644260923708fa2254444853d010e2604187400f826a33bc232800f000e294cab7813519de27246e296610dae317422382390b32369212fc37b0ec606c41658ed2826b097c00789310269097e0078135046f1b643999450826b003c09a82138dda0f4209ac5731b8237141098da5046e23846808cb906d237040078d6f098a08e4408956f07a61b6cac981352ae508e66e08d6f001e340465c868d2976233c41d957f02922bd211bc573119220d40078d01197255fc57a840b18fe52ec6b742139b8a370400784ef1b76364428f86d706b6340465c8369117a2e0c0cf821308420ae42814213801e213c471937b05720eba0f2c7351049003e003800f1b823e846808cb918ba0d8412f8237042607945eb8dba83cb097c5f48b83000e31746808cb906c2003c6e08fa11b22084c2fc808f046e33bc0cf91c915ea510c4238db30bfe15442eb91e71166114c41081e4846f364421e800718ba097c5c1823701d20d4c57a423784be2fa45c1800718ba340465c8361001e37047d0808f087a0e1c41b883910421fe478581c90572066423284368427369421a8a3d070e494441c8647112e1272007c00718ba097c5c18be90e661b5411b8dc50c52003ca6585f91b22251421a808f00020b3c1be80d11f25003e11b8dc50c521b540078dbb042636cc2a8825f1706340465c800718ba) (q (ReplayFast.packedGroup 6 0x13652682b2808f019c866803b219600c4023802901a2418402680d31d8e00dc03b87ab0fae3f9c4d540d3808e013406980290036009c03390cd1c5246348be85630c4e02c2026c0d501a600a403390cd0076432c8688e290a1a0752023c067219a00ec86590d1007a01342878ec7008e001c08e85f91e4a15fc2ae918c809b019c866803b007a38a40269061022e03ec7638047000e0474096c5f91e4a15fc392872d2e7903ee83b803b2196434401e803101f604aa08bc117023f185c8694117809a4184868803d0062163c81287e1232a22ac3d885cb0ada01d47638185053101d601e80311cce0bd2026c05f21a2047c869858f0406045c01e934d007601d49ea812d030a3b1c20a85d100ce43340188e290ec60c54026811d087e026c8c38f7900fe399c05c87ab285a56248678549095e58e486b404d862a00c402680531ef2428c03f8e6701721eacac4925f0a924ff413490d6822f047c86990d10b1e048401d90cb007a00c483b812f1d8e065401b812b059e1ec445485cb0ada045c0298108825f011c1bb8f2504a9047e090803b007a4d5c08f93db025a185c0ca804704a904b608c811700a608ba095c0370965019e01d90cb21a200f4018850100ce15b42fc857f01aa04ac81685912d56229443587d709ba59244d590d3034e433a095c0670bf200ec2bf80d527aa3c9486590d10a0200f40189209222241dc830813f02f63b1c01b80bf00e603ee3d88803135a0bd2033d0d10076432c280803d0062119c7bc8067219e14d407d902d13523b1c59d8e6702561eac2c4885f2412148c129907681f7019c867853f007a119c7bc803b219614d48688501006216449858f8510e217448ca816480cf00f42338f7909c2434401880fb205a164403384bf0c2e41dc0da8adf135903ee868803b2196140401e803113523b1c73387ab10d632b486986172c8641dc0e5837280cf00f4868803b219614040188591261621c48ca88a91356173c830810901a20d4a01dc03b0afa00f40038a908077434401e8031025e4334031936d1ef201fc07d90cf0a7e00ec0de8ec71cce02e409587ab0f6216242c580671006434c30b90771d5a26b4830811f0ec611b418a812d219106f601d812f219a03ec867853f007a4db47bc90d10062076c03e902d20ee164405d82a506ee06f49a78250807704bc866803d26da3de486880311c5214242838ec721aa076c03e82a3055240b483b90a3218a07d401d82eb041641bc86481bd20c2047c21392ec81f704bc86690d101f63b1c28480fb1d8e12a401e936d1ef204bc86680311cce1ec440188a9049e15b4b0e424fa1a200f401896ab0b9640b42c4858b019e4824869891706f903ee254874d23021f24b0e939701f6093c82d437da0c226b483b42a7800e3cba0b2c47b02c904be097803d054e15ec8bf893d0eaa015494583c728ed04be01e812f06874db47bc412f894e033c81680d120c207ec06a80d3018a43440188e291fce04bc3ed919510021ec44d6907700fa3b1c733851303ab244486a41cd8a1e434201ec03d1ef201347148a3281971424868403d868641840ea81cd20ee032c763803d2196015486880b9037200c41be90cd0a12399c3d687b10f72200c10781f72192297c50f90c312ea43121bec5fb28ee4a2a1a1c1cd20ee032c763803d2196015401889ad1002496473390d10a26142486a90cd22fe1a7494541cd81963b1c01e90cb03720734830837d205a48242c492870172017430b918121a6433c196834286fb00c40fd861721a6434481287d90fd65ad42e885d32302433a152c1f50dc6164418787fc819700f486587c9020a032c15290cc819700f486581db205a06e401880cb00fa41dc37188010fb61f2408290d10bf616444d5906103aa51dc26a4283a1ae0c7486240cb817641dc10c87c8807b00f405c80bb1d8e01f483b403da1a212ec2fd81b91c52032c816803d06e63b1c144817b1e4a2dbc141857e86e74184018850f1676399c86787b1100626b483b8617243648243ac96db250e0dae8d285aa807b032c81680cf097606e40188e29039a075483b8373219a1404250803d0a6a433c3b1836b1d8e167c73390d30f561ec48c285e910d6200c0db852f041e0b5435d80af266e10a42c4930886d70a240bd8f252d2500f601e803106d61bdc763856d05110dce0e69077007a06e4018837301261edc3de885f1006083c05781f903ee434c86494e714be2914867949d07710dce29a837d219d032e06585890b220dcc866437b8c2e41da1b9d55d007a06e4018837301261ef440186e320ee08648c48adb0f222ad21b9c535259e433a065c03d037200c41bd88710f7a0dcc04990cd0a6a433c8d285d106fa41840fd80ca86fb45dc8d28e2903aa27aa1bdc1b90062465440189ab0dc641840e6907686e71284280803d006238a465684ed2c92434c0578547219e185c86b90770dc641bc40087db0e0a26ac862906105ce5a34861436b9cce02e493c435f8e161c0c86290d7063a20221a9c0071d290cb618a876280ef3b1c0188076861f21ac3eb84ed002604ba144c0cf008e05ec14442f588ce3de216cc38f1d290b3ea0a84b2854f001cb9342a580aa129c26b40678b22019c81641dd945617320edc17b0f9104ae284812a82cb26ac83041618a121644095d2a51ccd00c6003816120ee) (ReplayFast.packedGroup 6 0x3b1c3e481912696433425280a521aa141c5228a1f21ae5274863865f17224fd2052ca5f21860a8c15490a3218a0934061804d2822433a048d0d314be430c868804d219e021401d8fe3006202fc04885090472433486b893d26960c8c2c495a12059024605f803b1fc600cc52f90c321a212cc3d687b9014a3de40e0809112ea1d74862801302c902963d692110f56497c92c80bf00763f8c019805d14be430c229804d219e00c4a1b936d148a1d8c50f82e30372435ca4e8315218a104427982c727ee00440f980f080e34d2c0c8406d8456132a033d35d081e4f9a027c9190b261f8443a930a809b00ec0388f79009a0114033804f025e432a027c06d0372019c25780a920c2013c86981ff00763f8c06490d100624b643e787e903461744295406d80e23de49ae804c80cf01c47bc804d008a026c02790d321a24334026803b1fc602a483080c9006206e40338116809b013c86980711ef2434428d8e291d8e013406080bf218a41dc0368107219a142499a858b00763f8c018936d0212432c2b781dd1959013e01d8fe30152418406480711ef2434401880d12196013c04f809d27ce06e400f8ec725b215d429587cf014a174497a404f80763f8c06890cb008202a483080c9010201c47bc90d100620b8c05c801f008a013c2968ec721461ab402e850f0ec60c5416690c3044a0b1440c92590f3201cc250806d219902e606890cb0bca00ec7f180a920c203240388f7921a200c4714809b03724b643e787e9017241dc0f180d30a5e320c45d85d1034602940fd81fd0fa240b48648ec7260207a205cc03b1fc643440549061019200c496c87d30171034e2278e292aa903460388f791c5250dc2ef874d26da113caaa40a980e23de428d8e2901a2434c05481b926ba026c04f8ec7009a007c06080bf0a5a431483b86d30606461a054c0d30bc600ec9e180711ef243447f187630152026c04f936d2462006c00f90cb021206bc296856f16ea110436992e28153034c0388f7901a2434c868851b039e06a483b81f9015214b40798ec7017e0132079c6ad062a01149f3802d05c60b3411082c921860b14a3d80d4815300ec7f18031093e12a425790cb219a15bc280858b0151034e0388f7901a2434c868803b1fc600c48c091a50a56432c866849f0ade140430440d18bd214dc2978029003e18d40db809d063e4e42038d0d100763f8c01c807120ee02ec0e080d321a6034483085e923021d8c865856f01f603cc81640fb8bd2481c29782d505d90346038907700763f8c0e090d1019207cc05c87d30d96034486587ff23021fac4c940b9900203ea038c51b00e202e408f40719c5201c401d8117219a434409f902d0b2200ec7f180310a02069c0da94fd21aa151c38190d6827f434401d8fe3006205fc8bd801b009604fc86593b7276106d686684a100763f8c2b78063007201fc01880c70b22069ca7e8eaf015e197cae7889f0f3a3be43ec87e106ca430c43188ab044a133434085cc834f15bc30341a19b32465c65640d38a3602e401d8fe321a200c471480bb03f2070410780d31002432c9228cad00e2433205ccec701720132038c4af09f24f449679177234a4194317949511b62f1c943860b0be61cbc2188e8d0b5901b603690771c52469425792cf292a2f1c940882d013d01b625780bf01863b1c862917d055245dc27c9666809b433c868803b1fc63b1c019803100e21eac3d8886b0fae22a46cc902d00da432c287856f195a172c8668589234a12bc68093f3009901b601d84a923021d349e1803d292a4f2c31484d4807b3b1c03690a300621c2c38190c521ae030418e86e10f6620bc404803d068d01b601d80570c9a01b426a92e71fb5065628990d081c3428c17590c5010e1d74195870b0e1203841598b951816012c5af84d481c30b8c003892320b6445a009c68d00763f8c01c805700263b1c14d90c501c2435c18e87bf05c60b9c5ac8777218651dc28240e180263b1c14d87c90162096c8628763066e0cf486190c905ce2bfc631821920ed01b62fc84d480271a3401d8fe3007200c40368e670f561eb44359211032a431402b803b1fc600c40d0870521ae069c94590cd01c2127c0098ecb09b5069e86b868d0c9659043a690cf034e433425394ad22fd069e25280e083432984862419586820ad20b2c29d21a904be2548edf234904b62d392ce823b07d401d8fe3017600c412440d180763f8c0dd80c90062434406892d91d8e045e06990ca81f71d8c01d8fe30fda068407d90c514c20cbc3e040fb83e600c4061820e81ab00c4198833d218a01d486440d38952012c77340d180763f8c06880bf2c8a15d486990cb2696460486685d10a121a6a068c1f300763f8c064902d01a23b1c05f8c1d0aea1fb486581a30ba24602068c207007606448168fe3019200c43e490cb25b21f3c3eb96bf135643342c492ce80eb030c9544067995a54cc96c404da50e4632023d0610192174c0d1400d80763f8c018800d041600f67bc82e3286d00ee03390cd007638a4026812d008e40b401d90cb21a200f44d48ec70a1e01d2026c067219a011c81680cf0076432c868803d006238a43d888a901a2463427c85891e4a168c4d48ec70a1e173c026803b007a011c8168067219a463479285a3019e38a448882d90211034603390cd007600f425893db054d))))) (q (q (q (ReplayFast.packedGroup 6 0x31c02690cf094a14fc0188e2910da21c443f91950a4a24644d590290d5a434c83090c9148a011ea4e83bf085e1e0c0814045a05a433402690cf00763f8c0188ec70066011402780472c91013e76380cb2199011681687692199004601d8fe3205a031c02690cf219a14fc00490770062004486585351ef20114a4f804f023d011e4388875232a1ed44b595ce808b00ec7f180c7009a433c29f800920ee00c4022935d129e06e483090d103f614042c892d9061e1f3a008d02d219a002483b80471ef2019c76390d10b22185c86985b304060ddc0088507017a435415490c4802343442c8803b1fc6031c02690cf0a7e021401895cf24721f8443a96490a0e004486a4067809a433c018816121a1011e816804d219e433429f800920ee00ec7f180311c524db40e7906103f6011c86280671d8e00cc06090d10a121644039830f0f55019e9b681e103c612ac97682ae808f4db4028830525010036a01809b286a531a004d0d1001a432c02690cf00763f8c004804720c202142a081f9065a0244763807101ae00242ff82072da6186a023c0c90376174c3658fe118bd004e52f90c280231c2c3818282801b0034816803b1fc600240098cb30fb620040088031008e029c371404780120034816801300763f8c063804d219e15040fc8207010a00c491c8689017602fc8628f791d8e0aa407b40138b12164c023400d80220034763805d009a433c004854103f20214018832d0ad10036008804d219e00242a0803b1fc64344033800d08124182006c7c9009600242ff804d01ae003486684a7127a00b453994de801b0024868801300220134867854103f2021401880630a0e435415182a921464314061800d25ba432418e930721ad019e2c4858b008f24f48664013a1a2004400481f90062004c10780bb01863de48628359286d004e008800903f20134867803b1fc61ffc3f580470ffe1ee4009936d1c5200ec7f1800903f200440338ec7286e012ca1a84ab03b24bb44f082ae802700ec7f1800903f200440338ec71ef201d4151801321a901d601d8fe31f7200440704067806612cc92d903a802300ec7f181b903820d0a004c207009a433c01d8fe321a64344004853f0a86433486b806700223b1c01984b30f561f5c03a90cb2696129c8168fe7196501d610390d3009a433c004853f219a150c86b806721a200ec7f180111d8e00cc25987b110061eb443187ab24be02bc2b784a3099214d428e8f791df21d8c5c690c301aa43140dc93f72462428a008c20721a6013486780090a7e433401d8011219601c42d3918d005234040a2407180763f8c868856f040e01348678031205a064406394f701523de2033d0d1007608e476380112196143486a84df1236169c00f819122f5004603887c88013002486b90d100ea08e4763801100ce43240fb90d3040e013486780850076029486587c903224d2c77c90cd21860c8403185070f96435441782a30552428c75390c4814b002486b90d100ea08e4763806721a6140428690cd21aa029426f8f790b12169c08e902c80eb002486b8067219207dc868804d219e021401d8fe300ea3b1c01980bf01a602e203ac00921ae019c864801101a201d4069cef9064103468698063219a017c81685a721a200ec7f1934b231a432c2c1856f140d0046061801080eb002486b8067219207dc02690cf010a1f2c461882f0ffa03447bc804500ea06e404c82e30ec60cc41a490c480eb07dc02690cf010a230c3fe803100e903460fb803b1fc600c40e0807580ea004638290c48013019c86481f721a2434c103804d219e021401d8fe300621b6c1948009219600447bc80390176070406880b91d8e1f240c8934b219a018c252904f26de0a443fe8075218902e602e80b881a300ec7f180111ef2070405d80092196019c864832903ee4344869804d219e02140688ec700ba14243e390cd183a4d2c81640d180223de401d8fe3038202ec00490cb00ce432419481f721a6081c02690cf010a00c4025917b03224d2c866806325b902e690284b28023002486590d31c5250dc9b6844f0dae4612004c06721920ca40fb90d1009a433c042803b1fc600c425d856f01223b1c008800900c643340548f79014a4d748578a06814b12ec868850d014a4352054c5351ffd004602690cf010a434403390c903ee0ca40488ec7097600ec7f180110a02143486690d5014a3de405d85351d421f12052d0c921a2434c103803b0c2653dc15485872df6431424d85a725fe11fc352905e80230134867808521a2019c86481f706520244763803b1fc615bc25d90d3002202ec0618f79218a0114154830521aa0a6c30990a30cae161c7de4011809a433c04281f70652024476384a300763f8c2b7804100621f1c3e2936f0fa6219492587fd099214d47bc804526ba4f9c0dc82e300ea4b64862801105f21044861409180ba143c05f92050255019e8688207009a433c01d8a5f2186024486584a300ce3b1c0cb805d0a1e02fc09587ab24b2217c52290d709e623f40f981f50ba24184816920701ae11b409e406780ce291486b40678122297c50f804d219e430c357803b1fc638a486280a50546428c112902700ce3de2052d0c3009a433c35786db00763f8c86890cb0ade435428687770b0e51c46a84091a1a6297c86190d1040e0134867803b0122) (q (ReplayFast.packedGroup 6 0x2b4b478475067203cc10f80450826074400492ed2cad037600380d91402005c30685f3246e1f94392871b0bd617b4056968f27e64fbc24880f308260372079c0ad0432057206ec21f01ba01142078567102e2f7a078c60d0fbd038678e806b14e103760e7821e81b3183461687de81ab314c5bc8c87195d034e5cb8bdf01a62e9a031c063174d034e1b083d702520e144188839107a1e948f5907502e103261c38d0106c22aa204ecdf1013a09e201dc0191526032401d8a9881a3429c89184ac8077103401d40c981a21d6c06440d1ad92032e31982588077476c01d40c995325b2454c8049018f0a0413d40bf978a096205cc039008902d63a280b4814f029c79a8e76815f066c57b40a995de366c2e28d64814f29dc5b085c516e9029600b814114fa0c9428f808b012b0f5465d409386c20e72048d07d1f0207047f540778ab63002038cd01002d01b656d969d14ed019e3be87210865018e27f8cb4809b1dd43908438808f051c023804507a6039a023c147008a0f4c023835d0e91011e0038147008e018c0338071009a022c62c868d1a02300402283d32b6a01dc10d804f0b7201b433b85f9189e050c094865b001e0fc4274835d14a640d4905839680ef051c02283d300eb0d741f140738a364132033c147008a0f4c1ae86ed07b5018e3548046809b17142df806d0cee313a023c1470059005668080148073340412c93a6805b011c01c804d07a600b43b78a76805b0f4c3b7804700722b6c9af802d07a62044022402d808e00e41e9802d0ede2a0a016c047007201341e9808f000e027c9af804500a200b4579835d000e2a640478ad30986018c3e4941f07fd018e00382b7048200c47928fab1cea142c8c68fa4805b01141ae804d000e023c02383d3013e01442fc87350072340436a966129a24da4a6595e30f36243c0168ab122f6329411f8679080a4d4455380dd15ee04e44838eb4808f001c0268d0100d600642a9403980c600e44758007008e01c42cb946700da17140268f1d22f6012caef806680c700e44758007008e01141e9804d1a02018c9c08357056a0adc114879504fa1d8a038c3bd185d01b62b28c4680c734047fe804f013e019c047805100c6519c0ad816f258e39a2033cd0118760f5c64b40639a020144a3392c71cf6055c7a740519e3a35b2023c03911d601141e98007009a013c680806b07ca0f7c2a98bf10b92011c5e08b87013e2fcc0478fbb0d26002c2028bfc808f507c11640398072011c1e98b670ef22e3a01cc04d26be3404031800700a201ac1f28bfb0622507c01c4051a6be340400380631802013402780e900ce04646808c99195606cc64684e900a1019e026935f009e001c6808063180203a465581b3008e0f4c2fc8c8d07e213a403390090d2232d411f94d122f5019e9af81b300c634046558c8d09d216fc02685f9000e0fc4b3f904b02ae054c782807d2135018e00383df07ae4d7c61783d707be4d7c0038c4f025206cc026804f008e16fc27480630bf20fc40038d0107a6204411f8ffd29ee050c61d808f1e95018e78e811900a313f4802404f809e0f5c1ef80071645013e6808b3707ca001c586404d87a65574023d35f008b001c21d403fa9ee059a01ec13d01b205f201dd6c9153100e61e98d01047e10ea019d6db06d500c6015801f04cd004e47b94451cb900462fd8108801b06742d44009949e003400990cb00120734763400d80763f8c0048ec7006601dc02690cf001a004c86584a300763f8c0048ec700661eb4431806c801b00448c6801f0026432c02690cf1c5214d40068f788027004400985891279004e00980090079004e0048ec71c524354009902d00723de40ca803b1fc6002476380311cce1eac3eb902902d6432201cc0510019004e00884a700763f8c0048ec700660134867808500624d2c98b90d3062a150400990c9040a00e45c690c501824aaa01cc01109f21e3a009c16b0013004400490770076004c49e917f00961f243aa817f28ce4a241d5869f0715004e8688011001241dc026803b1fc600c4865856f002600e4816817f260a53dc61f934f1ef229bc88881bf20c100e600990d1219600e415190a3007e4d747bc403f80763f8c063805f009a433c2518041010a011401f879e808b013486784a30a6a00ec7f1856f0082011426780c70062090c07a803f0fa90116433803f905e0d7a01cc01300763f8c86890cb0ade013486784a30082002483b90d50a1a4d747bc8535099221843eb8d99023d004e0049077043200ec8578fe321a2432c2b78011006245ec563801f0a1a463c8c690d50cde48da008c00920ee4334008813f219a3b1c065803b1fc600cc009804d219e4334018970080274334868858b007e434a008d0cd205a1da4022801100763f8c81680c7009a433c86684a50a7e018c0049077010a013cb2480130fb221fc3dc85230a4a1ab401f90d30ba6418402381b9039e3de401c8093017a02543cb90c505c6088415d94332185011e101803b1fc6031c02690cf0a7e021401890d10342141c86590d505524db419690c51f823de201fc00906f5004e02690cf219a40b4008804f094a14fc27a804500763f8c0638063010a00c448c89ab2052434c83090c9148a197c86a82a3214600fc023852511021e641128012808f29140268e290d5a011a027c03b1fc6) (ReplayFast.packedGroup 6 0x37c4cc8019134e131487d80ad1349037e048804701da4e6c07080ad13b9024603f8083124a24bc2d2884f10423c2c030c01912850136040808313e224ec516897f13b20f842d28235109a09144208a3111ee1a9c4df4003881a000a012c0a32ab50016040807f27320724075803a8007000c00c8a58800702440018a63270a2394002898b088e03d40f28a3a800b045c072400381ca00944b68003131601fc04183810146001421e89e70b4a213c41088891e162964030812507d50016001898b000a00944b68081010a01fc3be8bc70bf229544568a3a800b01fc04187370ee21cd43ba8733136628ec52c80f510463c2a001c02512da01fc0418447071a1b4c51d80f510a200144f382d100062f1c39b804d1bda26cc0d6972901de37e2001ca2912da0204042807f14aa4ddc45b87fb273226cc06f80030c3a18a411e8a59098e4b4a002c447004a020403f8083082a169420f84211366114c1b48737139e2f1c1f69325000a2b2c24a926d05ee3d5a07ac02512da0204042807f0ff222d49cc93771366295439b8bc6804b020404280f5004a001c4d9810d14c60e3451d846313ce169442888b526ee04c60568a54821b001c4d980f5021a29649c288e710a61694098410d846e00964c5810d14c603d422985fb0436112403f8083000e26cc09d881d10620bc41a08025042e0f4c1fa894b139e55fc1b094691476038ca338a4723d620fc13281308277020442496ed026311944f3411780fe020c511410d9316086c224807f0106120c52c80071a7e26cc4e78f0b103e20d446083d314b503d60728081010a02b49918a55148e154407a89e720ba169207ac0f5178a273a07ac0ad14aa4c8c52385510b1a08cc1e98341010201fc041836106ae262c098824505e2296440e848323be298c8b88a2881cf1694072c007136503869d485a481bb028c45e40a7810a01fc9788f7e8123001c0514065835617dc22494cb0e4246a2030c4bb010a4abc514404f815a27da01ec35d0e92051c01e955d009e1aac030938100c7297c1d74061807a006469f80b1080a2d5c0a3804f2aba1b3c1ae80470e06018415187c922f6165c084801b001e018c30b81e9187e2f542684063a2f600740848597013e02c424d91bd0d920fa428d83e701c20fe406e4061808e0d7401e86cf080a00640a3804f16ae1c0c03082ad04821362030cd3f052e459c36383e90e3a18dc3ca849b03ce404c26a404f9a7e10141ae8515047e507c377917b052a0aba01ed55d007a051c027806100c61a8c09d877b09e1018e0a3827a80c3051c0239189009e1a34351806300c2019401e86a9012203940738805014e09bc1fb935901523f240cf8ced19b6339407a8cf081cf011c7fc40e5808e13ac7fc409180c6013c35186a90d1a46241ae8047028e3c7432980e514ea29c439d85c90eca240c4639461047a0ab411882d72166299201ec147008e4624027806300c20194354955d007a1cd40708dfc807b051c023804f00c6018403286a30d5209bc01e82ca80cb1a8c354806501620244246955d06ba13dc33495c502ae0d42048c6a906ba2dcc1388775089209d47c6936b03cd0196351835d00ca11a45b992b704e2077c1a5813b04f5019639a955d02310186031804f0d461aa41ae8147210a296ca95943b0936112403284f706a201841564065828e053404883c307820f141568065006204342d0861a812300f40a14063809e46241ae8047028e0a8ca7b8c51022e296c24d844908a6482c08480630b2e024479f80e72b6a06645d583dd1b09045e02782a3028e53dc628917b003a0b7c3e4807d23121aa402380b106ba5574084806301ce2e5c5e88be707ba130c7f940e7808e42941fc80e92b3d018e5c28b0b048e2cfa027c65b009e340411f404f828e507c1ae8141055d011e02783d707be58ec023404fac76045c1f28147005a013c351800e809f58ec0a3802d0d52051c022811707ca34041e98cb50c3e557402780e9008a0d746808cb5005a1a341e980e700c6206c3a48c6a822f0f4c8c48147005a011c35480b881b7151408b8c5880670b443698751105a0e441f48785031e00cc06d415b98721d8a0abc6d706b626ea0a9c3cd181905061478141051a0a4c24a4141852e2d6419d8762827f0c643898498813b00646dc4075821e0272038c13f00e208740a08074828b580c3b14141827e102c038409d850a027209fc141027d02761aa809c82833404024413f803224d209ec00f1a020964294413987763aec4fe412f800e104a063c019155e476c55887911556031c12c412b803202c208fc71f14d9025e6808096823b340419241179a022db2083cd01228102e63ad80b881f73404a2940f79a0229f2010c147004100d601a92aa81eb17142dc408d81de153c0cf8a89289e3612044c51f033e586c6c2926b03ee20dc418883911c6477c42487f922e217649c581c90e2615542ab82bf0582023404486b10a924882020c2450c420d8c15e9263046a564c41b88310082208447188491e16578435986b725e602f40df85350652150c0fe886e81e70d5c223846124d1005600a804481e319d431840ad96ba02b411340dd97a241345f3405b80b62dda056ca13015903665418b9701da2f6a056c60d114e036450080170c1a17cc003800f01e2294c91b87e501ba1c9438d85eb0bda))) (q (ReplayFast.packedGroup 6 0x8c57b801915e608f4003803b1506009406384e506c60104064927b106e20844718f0b26f614d456d4041804a031c541801915e6008c57b800d1586001c01d89470106010453b4025800e00640118af715e6188411e800d1586009407180831e3a2b6c036826d25a64f0c0574025800e00ec00c800d15862f14554836100462a0c5798af724f6009456d404180060104131408381c639e4af7404180820206346802c80ff003456184470e661b645e38aef1162008c0f280af15ce153ca524065a09a04aa011c01915e60034561800700760e543768633015a12d434683d115522bbc57683cb06c215443a2924f080a003a006c007007634045548361004629dc0568aef08ee01943b19585149e003406381d31fda2bb2032c0ad15b6001c01d8d0115520d8400c8af315de1ce43a8874f15da003c2a8848715a501867ac800e804b130c569402380322bcc0568aef000e00ec07d802315060f2c56d80250ef21b3c57b86210066031c5278aed0aa2560c554804d99b20f22012c0070032008c1e58a830bf62bcc0568aef007603ec56d802515ee00cc063844321c23562019d26327d25162012c0231506006457980ad15de001c01d84b515da1544012914306de1b345548d75001d00963768adb000e006401183cb15e602b439a871d15ce316c36284c72302010c71240238dae4d0c207871b0e3a008c19984190ec5008e00c8af315ce2b6c26380ad015e14bc26a8e4e800b30ec591808f172d000e001879100c2008c0018005009a09644e3873f006600940058765149e01c2030c023000600140268259138e1cfc0198025080e1d9425a86dd147d013669f8004804702b400280030d525984145804d00c2002c6808023080a46048bf94370bba59e40534061800a000c145804d2cc21aa4042807f010639e47c586c31f69013618880028067000c4e383d9000e269a012c0051206006401980071096009439a85f500c2013405194ca80c3000c027cd0104b1009642587f3009e018400182591096237c9c286330049018605f8002809f020403f89a7009a28c49cc896701460192019c903115e237c003800300660184027825880c302040418a4914ae28748b8871328ad013e46f884b270a2f1401240339206001c019823d106618cc0018259138e4bac4d3403391be22bc4258003006601349c280cb004901364ef89a68067000c05f8003010202145249377146203740844025811616944f14005800a000c0408085004a256400c89fb000e26546808017137227b4019897911f227c402784b51fa62e8a019c07f01063c2c96088c0800b00140018d0107b226e2012c003037200644fd80219a0201aa002c0071329000e0108003021a24cc0038047000a25e44ca808300fe0094074957113f6024401987f5106a321c35389b880670084001810d1266001c4ca807f004a03a404081c8804300140108033000e25ba019c021000a024401989c1124900ce0108005004a0244040807f041203a40e187f5106a321ca5e8972804302440108033009a037c4e0806081bf01fc0418f0b25822d0a026d4bd138224aa019c021000e0094048808100fe020c104804701d255c40e187f5106a321ca5e8019138d008604894bd000e02444c789c100761aac00c88eb134e268c09489990b7e1aac35085dd0d220082012c02500662554a5e809080670094003895100062564002894d00fe020c01992c3174100ce122801912cd00160488747000e02b439880250102021403f80a3000a17e48c4891d1d820f4c2ff8033116e17644b289a513ba1694070885101c61fe40e3820701bd00ce00380a3000a024439885f9123a02b40128003010201fc3fd885301d600cc2d28f0912a2263c0e39527041200ea019c08100fe255c0e381c9040e03d2002c091015a00940408085010600143fa87f70fe220d447191df109201349bb85d90bb603942ff87130aa216945828a2d13b21b6c01986b9146d01360488007015a0094001896513ee269451785a501de277484e844113860ff446c4005800e02b4012808100fe01340028965134a4e64517404d804a000c040807f12b226549cc89f0800b001c012808100fe043402681c7000a082449d404d800e25444af8921008e01340768955273603842dd89571496258a086c9c1012103d607180de81d726542d289d281cf508c2f091ba81cb001c4cf4091826200944b6808100fe174404888b70ff607240e380e3040e037c51d939901c9037e2fc8c3f1c064db48c0861b26ae3202012c081010a00942fd80df103a477c42488dd015a039c52a89e726ee110c51d873500324f4c52c938514c5037e01280df131601fc041801914b23c2c07240df815a009451480eb010a01fc52a80df1166222447180f514c625f452c853b0986285207ac025037208ec9c2834d14b103ae01289e7004a039c42888b50262037e0128091810202149bb8a3b0cee52ac523404d810202149bb90e311450096026844f000e0092026c003000e01344ca89af1332556c22189911336020400c89a70d42177425688c5109252f4784898e809b00944e084430122011c02680ed01c2275c2e280de809b1d2c2218091008e013407580f513b616fc4eb40f581d61a8422189d713b6020403f85dd09fa13a47d781d720e503ae07080e30d561d9a06fc081010a) (q (ReplayFast.packedGroup 6 0x1dcc0c0861a80531dcc6ea809b1bba00a42c4826b1b9205e430d40299a02377c01493091b9100a66ee8dd51a02026c071826b1e46162c014918d1bb1037639987310e6a49dc6d040999d66085c04c402f9d6600bc6f78deb05ca37b2065ceb31ba6143c71c40558ee61dd43b8812b019624f4b7b858900aa09ac0b940cd8a220332069ceb30eea25ea068c7330e621cd439b80db0ac2131c08e40cd8a1a3772064c0c90197144c2878e54819339442888e62818f014402c40b1874e31f204dc737008e1ccc39880b90019025e2c487350512009204ac73500a1024e680809480a33404056804900a2016e1998a5f05d9012600c805b0072013c3a780071436013c02d80930072001c02487510e7202c40668e8f1812034404b870081271a4c058405b800e1d1c027805b0032316202dc04f000e1d1c61d8751189e1d3c007804901a230ba027c0930092013c2e1812a809f0064049805b00921d4c3a787510e36026ca668109047a013a04dc019012600e402487530e9e1d443c8804f0162026c0838d091a5e347ca988693112e242c18b409b848a0bcc5d9885d1771013e3c880390136013c6378c730b6a31e2027c79107b20d8497586811072342c106804e813700e40568d091a4e31dc9758839112e22e4058409380321d1c05687510e9e016c36787230dda1b14b47875318b6459c04d8eab001e0124058805909aa13a486d91b9228e198c4478d9f0126034464b40bf913620f41b08e7302520ed4332859a81371d1c3a880ad1d561d3c00780490ea61ce46558db106c2187c3d188c501360c646c1409b9b621a44058405b8ea6014400c80b100b61d1c3a7800f003602b43a88eab00921ce402c809b012732d40498db080b71d1c3a980510e9e003c00c87510092001c02d409b8d2253041b08519072632aa02dcc4f18b2022c1d18c2e80a300e400b4049803202b400387470ea61d3c3a88049001e366c6238d971946368430f8e73118a354c2568d7c809300e4024402d801a00b4aa2401b8c3e18946e1400588ca001421e9680800b10f4056821b02b6086c2068039015a00f42328bc51602003421e80070e4a1c9c80c8f930362009c00d809b017e3c74028825f0072001c0a59433000a016c2dd959701a6325c0478b36817f02b4245403d807a124c247831f0f121e3438d861527a500f601c8007043a103401e800c8073006401c40b3a3024f6a057c00706e214c2053c39b03d900e601c8285007200ee056803b08ca092a01dc21b0dc900e601c8a53056100e63518869015e001c053835d0d1a00f401c87031dc500e6003803b0e92031c01c80b104b22c7c059901d047a0422059cae128ce10aa053c869014d02be1508108814f001c08c873509ee17e49bc83510211028e5be926318c902463a082fe809f476c0078d55081a003c00c804f1b5d01263c880118122345c00c8d15014e02bc68d80071826004434083611a0231c2008c0a306b202bc68d86d70032345411e80111a020124035818d089e145c870815e815f1cc405180191a2a024468b80070d56103c6098cf509aa0bcc77d811907e61a4480140a7800e02bc2b040a38032028c68d8007014e02be0238fb0814f006468a8bb1000e304c0518d1b0122345c30f94bd0d5631c447588c11a2220c473980ad1a25028e00380911826340427340918d46210c378874f127e28e468080f08007000c2b44035800600d2044c00325b9021e0018e80810b000c344408380063a4a040c003016501fe0018798804b009472140759b262f4415e8ce080db1bcc1a7870c80d31e446934053808e0524006404181da09fa017c02f05d20bac717402f9c3e0b9c710402584d637f2011cdbd170a33c4b148db4803f08740a2401581b613142b0400d800e00bc00684730032001c011802f015a17e400f800d00da02bc56d802515ee2bcc1e5862125a63dcc8f8826c801b003456180150dae079200fc531005600a400f855d1539005600180ad15de2b6c0178a7700462bdc0068ac3000e00ec4a38ae71e3a010457980150112031c03f883500a501060568aef15ce153c01780071e3a2b6c53b802315ee0034561803b0c42131c24c8b990082226434680c7107600b4029c0f32cf62aa2017c019001a2b0c011805300ea014c0718af3001a2b0c10d85fb15b6008c57b8ae7098e00bc043922d033202b457795ed23c25392017c053000e453c5208af315b62b9c26380e3001a2b0c10d81b9004601a464195472d22046c7b38e75005e0852034cadb00462bbc057845f2bd9014e0118af715e60034561821b0bf6112456d95ef03d6021c0cc806915ce02b457780af00a501a60068ac3089217ec10d81eb033257bc043867704da2bb4056802315ee2b6c57780af0aa214ec9c6917080a7131c9e294e48083153cab18081127100960298025003208f40068ac30046001c01d8041118a233c424883b0106031c93183d3270209842298a771e3a466c03480fc81070104467883b00a600345618025047a001c01d80831e3a079417e8301163a2aa45be83d30e91020e02088c523be2b6c02980e3004a0034561802315ee17ec10d95ef0586546c183819915de4d0ca728ae680a708f4003803b0082233c41d80c880830064579802315ee08f4a0d84bb004a0034561800715b639fc57385f904da014c1428114804b) (ReplayFast.packedGroup 6 0xe84035801700161e445a58d0902121b3c00380510dda00545db924d0062023c7ac8be5076634bc0048f9d231e199c7cd40158dda1b4c056841705f60fa2005c75b0007001c06d40018016000c0008eb30ee20aac386400b804a3404017812b003a000c39887350e6e00dc01480d3001600542b085c301be01547008e1b02f6121470580350ec631f41d483391c5500de012802f02563acc3ba96fd006e521400a4037804a00bc095801d0002000c75987750e621cdc72685071caa521414b86a31c5614a43338e56804b04ac00e87330e6a0094720850101a10096001802f025600740148e3f0a1a391415180ed1d6638d47118003003a143472282970012088c0a380010e661c7439087750e621cd43b885892406025c0128e09030a08048428e3d14be1b1c1858e31002e0b945f384c517b500be00e80030e621cd404d88050b12165c012401d80023acc3b8870d000604ac00e82ab0e6a1ccc721809b02fe421400a805c803b04ac0008e651d6638ec18e8e0f00061dc438682a31c4e0aac14b8e431c5a026c76a807b24ba20ac4048df32dfa394400a847725a20262005ceb31c72005471a4001801600743b88eb30eea000477c830a803b0a7c001400180064f9c001800b006e06240c1801d025602543b987750e621cd40f8803f005e00040258e151bd6389c0e08b7104d5012e3ba8003001600dc0c4801d0ee607c404a80dd030600fc09587310e6a1cdc12283fb0816311c5918c1f1bce4fbc06f805e80033acc6fb8dfb05d6000201fc12b00061ccc38d87310e6a1cdc38f8be717b60b4c2628e051c0216dc02592890b622f7a01bc01d012a002c0018eb30ee61dd439887350e6e0a7ca7b803f1e3a00dc1558293159a019a00ec0950016000c75987750e621cd43b8873703160a7c03e917b29ee007402582ab0626019c06c802f066e0c7c16d40678ee23acc3ba83130ee61ccc39881731bee37ec70080010c7e0bac5f3405f9d66392471d847f1c3900de00187350e6e062408c400b8e6a0144005809b00061cdc39887751d66521403d87350ac204ac00a8d010e661c6c38f80370432017c0bd8a45006a4a242d883cf0ec616dc19d90911509017e005809b006e08643b9877503d634043b8861b032229149f980d71df2182c03381b6806f1cc439b800b0e6a1dd4759809b290a1584001807b02563404399871b0e3e017c95892892e4e00dc0bf85b1079e16dc7028e0f00ee0e9c5228e48806f1cd4005809b0e6e1cc43ba8eb3290a01c453c8e17148a00dc71b40718e6a1cdc399805f25625c9c7598dfb001637d4242809b0e621dd4a42812b0e6a3814522932320bd017e398873700161cd43ba8eb3013652142b080030256005471c80551c36121453c8e0102f6291401a40558256000c03e80e0806f11e42428e18806b340475987311c72386c7058e47090a02c2014c0030e661cd4b7c400b8e661cc439a87030256391426a8e3f15722acc375800a800700a4095800300be144c01b803500aa1a8c97f4037806e017a01ac0030256017c289805501da000c095805f0a1e1ccc39a84d51c1600a430b8e1b03ea032c28980550e06395c18e815901821c6c3b885890c16319c7278543010600d471583b31c49017e02f8dcb000604ac01487330e621cd426a8dd70a022acc6ec92ff025a169c622807080bf000c09587330e361cc439a87712dfa375c28080cd1bb23784381805f09fa4a840b480711565017e7598dd30256000c09096fd1bae03346f087031bc60c7402f80290e36162430b860b1b9e319c061815503ea376c2a180851952022406280811b99000e6ee87330e6a000c02ec4d51ca1000e7598e3b025603042888029006e017438d86171cc603c470e87030b12169c7328e0f063a05440fa860b18ce397c2a18ca9010a000c70980c5010306e40d8403782561ccc39a808080531ccc39a8029025600dc040c4d5050e143c2848e4c806f03ac072812b006e00a43b987330e6a186c26a80c90102143c07687730c361c6c39a87370e3e16242d7826b030238048a78f8c810304ac399873509aa032438180c100ba1c6c38f8e65063a152407885890b5e060409c8e49040a4ccc04040f18e661cd426a812b019203b635184fc81d704ac75987330e6a38ec26a80ca81cb398409580290e661cd428784d51ca5033e0288d96806f00a401b80ce81a3135471f40cf8e661cd409584d51c86143c71f40379d661dd404d94850e621cdc39a85610052033c01b809b0e6604ac26a80d102f203867288e0101bf16dc13540d18ee6186a01bc0d1006e1cdc023847701be1b9c18a931681bf3acc0708e3a819f1c6c38f85af019d005639987310e6a1cdc00a40cf819e3984067802901d6396c49e80e11ca5033e01480cf01be039470680eb8a1204aa072c93d1c160386287812a81bf383c067c0291d661dc410180cf0b1e164c7218d011c76396477f8e2d09724a8438640cf80523acc3ba80cf01be521404d8e4281bf033c3988737079e390a067c7330e6a13540958eb30eea1cc439b80df0a1e52141e78e3e80531dcc38d87310e6e1c7c6ef80291b9637742d7858f01be09ac6e4861b043a061c1e78dd4805300a46ee8eb31ba61dd439887350ee21cdc06f858904d637240679547281a371c1898dd105d6223409540df8e621cd440240298052)))) (q (q (ReplayFast.packedGroup 6 0x45bf8035001a32d464388390ff220dc47180e9000a34cc10480ad246e19dc3078009038a1b6c37686f1003a174c4ad8dc280030004676805f0026110c01a800500760134097403b815a0004676805f0a5e293c6d88163006a00340028003064e32d40a18b9e8027000402e8cec800300a40568d01082a00d40028003196a04bc0098db10ea212d41a2813702c600048774013800a34cc22a8be7082a00d4006800718b2004c47b8dc3107e0104425872308b500d66c68005000602b4004803b16fe00d46d080490056153c676805d007a32d4023846f00ce370a01ec03b16fe001c62c8005015a002400180351b42153c02c8256806b00d46e1803d19da02b400486771b6215440028d33000e31646808d5913ca32d439c874f01c649c40074035807e17e401d80ad000a001c01a86ed0d9e11440898d59008702cc4c2403f80762dfc056800900ba33b401e8dc30da600140018d33000e31647e180e30dda044c701403d80762dfc0568009033e19dc6d885511b1a00146999171116e214c6808f09196900ee0dc803b00d20c6a01dc021009202b4014805909aa01040b18345026e14bc87b402b800e31646d0802780920232002c02b06ba00f4002895d19d9001601586cf000e316401d804f117a2dfc319835d088a1c8c62d916705721bb400286c5013e146c007812b096a36c427484fd196a0d845f38d8d007a023c29c8fb31efa220c3318849004e529c20d403b805630b4199402b800e00ec0158869002900ee0028477007500ae1ae825d16fe0d7400289c5026e33b46e18bd91b622f9c0038c59001e18940138d3f196a04ac274802b1062498cb1094691b42038c2fc8c89047a440487682eb05ba08c47cd87a127c100ae6d887411b86189442488dd012239ccb0c8b930d6e3684004854b0332146c2fc85f0804f001c62c840b07ea003465a8c87015a20c47398008800b00141098dc3007e2f64356806d00d637941708043004e00ac2b5406d800e31642fc804e80d71b5c223876300da0a84772406991f22dfa01dc03b1a65017622080ad082e00a4024805d0ec5019e421878b0f12003c2ff86db188500162328441000a27fa030c0ef1b09017e367803080bb110461c4055a3b63494005cd010015000600080ae80a70004a664051800229ea025c00106f1011e000836e808700040814041800202da01fc00126f100e60008a26806f0004980403580024f4a018c001228500be0009400805b000427d40258002461a00ec1191e3a01140978ffa802f1d143f740158172011c006400b80321e44028800b02561a540358039002e1d6c0168111021e03fc0828045002a1654017946f0eca240c4198025098600043ad804528de1d944818833118e01ac00e8016805f00047928ad125ce2c8431a8a2714110056000800b00d600e400a402d800e04ac01c800b0002519ca37806b0d2a005c3ad94cd063601145e787651206231c419802509860076513801c804b31bc60888c1175d0076a96802f18362ee44608c78801700e43c88c77000e3064005875b01b6014400b812b003a02b433b831b0012347c55e8bcf004a34bc51c802e804b154439f8693017e2d6a00ec00100721e4463b800b002b533400b4009a3b6002401680311a0231d2004c0350012005400e8051005a042c13b40098002005400e80510bfa00b41d0801727a6110c37688f9004a19645ab8035016e0c6c391812f18b6459c02180090c8a1e4400a801d00a223e4003802d2e322ed201ac01d005a006403440318f220072017c68b07de0e62016c039003900a6000840e803b000400e840f002900760038c53003a33a41b180191b722f8c1228d890256130c01295930d0e36f422c869111e6003a012c007002a0f4caae80f6803b0074010c0491ab100760008015003236e433b831b025636b400685bf144d005600e8021000e27046298d01003a008400a89c1195e2f3400c8021003a27046dc812b001e362434887430c3e0d840108b79004a3f4424388cf0a9620ecb3d94692cda366a012c015000e0f4c8c480f6803b007401091db001900760958001000e011c8ed8025003a17e401480e9004200646dc802d1b121b5ca008ce924d620dc46584ad00c100b68ed8021003236e401280151a5a082401480e9000e011c5f18245071220e43fc84231b1100860108791002a00646934029a3b6001c00a8028803b476c0038015003a00a660b879118a5007602880290976051c012800704e604648ed8047002a34b40548d9b04124bbc020813310520d841b387e3113205c43fd8bdd03f606943f687db29da162400e4029a3b6014404e802523b60144003814704e602a46cd8119098a4002012d1db002a3c845a4401d8b8a01043f180e902ee01bc0b88175292654543608123024e22641b287fb104e06943f6807f093e138c8c69004802b340400c8015081a007401c8db9081a2de46cd8caf06c200940148be3048a56a42354029881a2de40778caf000e014cb3d88371072232c44b813f1b1100965bc8d9b01de1a340958691098a003c1ae84451b7a49ec5f18149015200b200ec0390002006400a840d1b72007422386d727b900762068be3048a32bc1b0835d0cee36b400e836d001900760958caf000e011c06a88371062232c41e8be123d6523c0074015800e103401c8c528017) (q (ReplayFast.packedGroup 6 0x1647088c9095a04aa001c00500221b3c8ed8013003200040568003003900461cf80050d9e006409591db0e9e003c05680090026147c8268000800b02b48ed8019000216640088013000a111c21e80410d9a04ac391800f00e61b12008c0ad0012476c7ac800f0a3e00640328000800b0014006c0ad001a012402d400d8dda1b3c0568599001a1e242128040801b1b3c05686ed0226010a002c0ad0d9e1bb408980050e46012405986c4800b02b435a8d01000a0402001c0190002293c05680090c4200c4001800d002201240428067008a00b40154011801a000c00c8001149e02b40048d010c4217e4017804c801b000c00c8001149e02b400480311a02147c310800d009a004400f8027007e15443a28f1901c62792008c245011e0dfc969400d8032000404280cf0022012cac18046800700640008a4f015a00240188d010c42000c04280cf0022012c00a95830052011a001c0190002293c05686ad0012340428f8621000e013c00b8c0b000600345b7812f003614bc01c903d029e05647fb8ee9021e45ea00dc621149e018c2a8801b0076009c01f83630e8a028200dc5510c420914019807d2b0600d200bc0230036005cac3805c809f020c20b404d800e013402a83cf01023f0c4a48044809b147c2a8804500fa00d41b087452e123c6499686db01c617fc7f28e02808b0d8c0cf9171116222dc47488530e72466c2298066803b293c01b800900ae3404009851f000e1884026804f00fe1d142a88045003a022402c808b06d24752044c013001200dc02b851f147201940074045800e01fc0278c0b001a01145b7812f1891018e03f8081003e0914019405780261884527807b00d601b42fc80511a0201da028c551000e01bcabd9583109a01c447c802f00be3e5c01e4037800e004c3108009149e18ec2b6854f006201bc036812b0112031c1d18393214e28d40078897048a08440f79599004d00c628f84c72abe04ac441904d23be003ca779328805b1b5c018844101f21d8a012c35900c60094005802d025e1afc0c387251c060122016c029004a002c1fd821e804b009436b8a5f005a0a8c522870c805b0c2428b935c804b0064000820700161b5c0148063005a009430b8a5f0c3204ac10f844b105a020c522870d097a0ce401b84d909761354973936d20260c2400483e9047a015c009941b1fb6233446780e30ff220ec900838900b100de27e893d231a19cc336811f0afe3cbc02880370325018e36b8441004900b66808019000211d400380ad0de60cd41f48bcd02560474052904d001d002e36b800b22c21864016400b850a018a001c00b00050006005800080cf002c0334075801601d2006c00b0019022e0058152801f002c0074089801612da042c00b1d55020e005823a8103002c673407f8016313a03ec00b199501ee0058d7c80ef002c64b407180162f42037c00b187501b60058d8280d7002c68740698016289202fc00b16d501760058b0a80b3002c606404f80163002026c00b188d012e0058ca2808f002c5ed403f80162ef201ec00b19c100ee0058baa806b002c635402b80163392013c00b174d008e0058b50803f002c5ef401d80162c8a00dc00b16ed005e0058b36802b002c5ba40138032002c00d8d3900262e14003808b0002005c1228beb088e0d5c0a480ad004e003400a800919e203a40cf961b20ea361200bc00b0002006c69c80070116004c5c280ad1a7e002465d8361004e33c40cf801f001602b40048013170a009c678819f000e022c00d8d391a7e32ec1b08001001a00540748c872392007492a82352c3620c405d867708ae477c41e8db50046005c2a88601256605b2013c00b003634e469f8cbb015a00240008013170a001c045843d08ca2c046da85512d02003464388312566009a00fc00b0816196c00f800f0256114c5f0948d0839009e32d800e80431d4c23791ab10860dd422094ff003200bc9ab80e7009606c200dc0070116009c0108c910016001c045802700262e1465d801b1b4e1134b3d8839112e02b400495ed0016006400084c71b25006e0058007011632ec0138021015a19dc2fc80091b6a154400c802f00022facac1801b1472003a013c00b012500860058007011633c41b1847700262e140568009003a19dc6da8fc301c6340470181350e4a3fb42d4401d801602b400480070116004c5c280271b4d004e00c800b1b26002c00e801319e2001c045800300522fac000824524c620c441e883b0042003400580ad0012001c0458cf106c6293c6da855111ee1a5c65d81ef001d0086005801319e2001c045800300522fac000824524c620e444b8a4f0bce36d46d39531025500760058013005202b41258d38802717ec01784710032002c0568009264636d42a88beb076e34e4003808b0002210c007801b2b06340465d40058da60b3437783e8800700a41c080150006134c22485610ef200045c58049079e04ac2db830d1eb204f2001c381002a000c18d802080070e0400a83d31a0208642fd8a4f015a029c9f38eac80030014001800116fe004c00e8db1015a19dc5258009005633b200ec0130ea600d4006800718b200045bf80e9000a34cc1048003015a0024b0d855119da12042378dc300ce3632009c035001a001c62c800116fe00146998cb5002636c4094833f0b7e04aa009c00718b2) (ReplayFast.packedGroup 3 0x248ed80030016006400080050ada015a006c029015a476c001805f0016001c08e806f001200342298025005a00f40cf80612d6601ea006d1db015a002c001806b0032000400280130c4200243c593232356012403680770bf20142002d1db00320004006800b1a0202ac007861f00a6001c25a8003015a0024037806d0d6a01ac02f80770aa200f41b0957b033e1154a454003815a000c024805b000601248ed8019015a0024009851f149e021400287870bfe17544598889018e557a002d1db015a0024009851f0032000436d86f11a3a00140074003815a00248ed80190002000c36d86f10dda003c009851f1a3a))) (q (ReplayFast.packedGroup 2 0x21a007c0ad0012476c001800d0cee01b42a8800b00e2001c0378019000200140098621138a01acac18c9100ed00368ed80190002000c00291db015a00dc03d400ba3b6006400080050026188400180ad0012001c005802900de0474035805f001a183c036800f009201ec04680b5007a008403b400f815a) (q (ReplayFast.packedGroup 1 0x24003806f00e2003433b806d001e01d4680803d06c6154412280690c4201dc3a2957b2c3201e440f884d106214841778f0b2bb65bb405180bd03fa) (ReplayFast.packedGroup 0 0x2c8ed8019000200140098003015a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39431 : (runProg 6 (evenMask 217) (s39431,get4 s39431 0) p39431).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h64 h69 h79 h84 h104 h108 h112 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u112 (R u104 Z2064 104) 112) 120)
  have u102 := (R u120 (R u112 (R u104 Z2070 104) 112) 120)
  have u100 := (R u120 (R u112 (R u104 Z2073 104) 112) 120)
  have u72 := (R u120 (R u112 (R u104 Z2076 104) 112) 120)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s39431 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3471,(R Z7148 u108 108),(R u1 Z4 1)⟩,⟨(R u7 Z722 7),Z4454,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u84 Z1431 84),Z5325,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2412,Z6138,Z2412,Z2412⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3665,Z7428,(R u7 (R u1 Z205 1) 7)⟩,⟨Z961,Z4780,Z961,Z961⟩,⟨(R u64 Z1615 64),(R Z5444 u100 100),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2660,Z6732,Z2660,Z2660⟩⟩,⟨⟨Z476,Z3858,Z7690,Z476⟩,⟨Z1115,(R Z4926 u102 102),Z1115,Z1115⟩,⟨Z1820,(R Z5596 u100 100),Z1820,Z1820⟩,⟨(R u120 Z2908 120),Z6861,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z578,Z4218,Z578,Z578⟩,⟨Z1288,Z5047,Z1288,Z1288⟩,⟨(R Z2185 u108 108),(R Z5721 u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3255 127),Z6972,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3531,Z7200,(R u65 Z25 65)⟩,⟨Z811,(R Z4535 u102 102),Z811,Z811⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5352 u100 100) u102 102),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2512 57),Z6358,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3721,(R Z7485 u108 108),(R (R Z298 u69 69) u102 102)⟩,⟨(R u84 Z1011 84),Z4803,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u1 Z1663 1),Z5469,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 Z2697 120),Z6757,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨Z493,Z3975,(R Z7750 u108 108),Z493⟩,⟨(R u7 Z1143 7),Z4948,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1885,Z5620,Z1885,Z1885⟩,⟨(R u121 Z2953 121),Z6887,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z620,Z4278,Z620,Z620⟩,⟨Z1341,Z5213,Z1341,Z1341⟩,⟨Z2228,Z5777,Z2228,Z2228⟩,⟨Z3326,Z7002,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3575,Z7256,(R u1 Z44 1)⟩,⟨Z871,Z4602,Z871,Z871⟩,⟨(R u126 Z1535 126),Z5376,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6542,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z340 7),Z3757,(R Z7562 u108 108),(R u7 Z340 7)⟩,⟨Z1041,Z4834,Z1041,Z1041⟩,⟨Z1723,Z5512,Z1723,Z1723⟩,⟨Z2758,Z6795,Z2758,Z2758⟩⟩,⟨⟨Z543,Z4026,(R Z7799 u108 108),Z543⟩,⟨Z1182,(R Z4979 u100 100),Z1182,Z1182⟩,⟨(R u7 Z1992 7),(R (R Z5657 u100 100) u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3032 57),Z6904,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z663,Z4334,Z663,Z663⟩,⟨Z1379,(R Z5248 u100 100),Z1379,Z1379⟩,⟨Z2252,Z5855,Z2252,Z2252⟩,⟨Z3380,Z7046,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3632,Z7322,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z906 84),Z4714,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1580,Z5418,Z1580,Z1580⟩,⟨Z2623,(R Z6690 u108 108),Z2623,Z2623⟩⟩,⟨⟨Z436,Z3805,Z7616,Z436⟩,⟨(R Z1075 u69 69),Z4862,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1765,(R Z5540 u102 102),Z1765,Z1765⟩,⟨(R (R Z2847 u56 56) u63 63),(R Z6835 u108 108),(R (R Z2847 u56 56) u63 63),(R (R Z2847 u56 56) u63 63)⟩⟩,⟨⟨Z559,Z4086,(R Z7849 u108 108),Z559⟩,⟨(R u57 Z1239 57),(R Z5000 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2121 121),(R Z5682 u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 Z3090 64),(R Z6928 u108 108),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z692,Z4403,Z692,Z692⟩,⟨Z1406,Z5288,Z1406,Z1406⟩,⟨Z2325,Z6022,Z2325,Z2325⟩,⟨Z3430,(R Z7091 u108 108),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3498,Z7156,(R u1 Z9 1)⟩,⟨Z770,(R Z4474 u100 100),Z770,Z770⟩,⟨Z1436,Z5335,Z1436,Z1436⟩,⟨(R Z2427 u63 63),Z6194,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨Z262,Z3675,Z7446,Z262⟩,⟨(R u84 Z999 84),(R Z4787 u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u64 Z1626 64),(R Z5449 u100 100),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2664,Z6740,Z2664,Z2664⟩⟩,⟨⟨Z481,Z3862,Z7705,Z481⟩,⟨Z1123,Z4933,Z1123,Z1123⟩,⟨Z1827,(R Z5602 u102 102),Z1827,Z1827⟩,⟨(R u120 (R u104 Z2920 104) 120),Z6867,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩⟩,⟨⟨Z586,Z4246,Z586,Z586⟩,⟨(R (R Z1314 u30 30) u58 58),Z5195,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2189,(R Z5730 u102 102),Z2189,Z2189⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z6978 u108 108),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3546,(R Z7211 u108 108),(R u65 Z32 65)⟩,⟨(R u65 Z840 65),(R Z4547 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1481,(R Z5357 u100 100),Z1481,Z1481⟩,⟨(R u121 Z2538 121),Z6410,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3729,(R Z7508 u108 108),(R u7 Z306 7)⟩,⟨(R u84 Z1015 84),Z4811,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u65 Z1692 65),Z5477,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 (R u84 Z2705 84) 120),Z6762,(R u120 (R u84 Z2705 84) 120),(R u120 (R u84 Z2705 84) 120)⟩⟩,⟨⟨Z503,Z3990,(R Z7755 u108 108),Z503⟩,⟨(R u7 Z1149 7),(R Z4954 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1914,Z5627,Z1914,Z1914⟩,⟨(R u121 Z2961 121),Z6891,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z632,Z4294,Z632,Z632⟩,⟨Z1349,(R Z5223 u100 100),Z1349,Z1349⟩,⟨Z2235,Z5790,Z2235,Z2235⟩,⟨Z3341,(R Z7012 u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3589,(R Z7268 u108 108),(R u65 Z64 65)⟩,⟨(R Z887 u20 20),Z4627,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u126 Z1542 126),Z5382,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6586 u108 108),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u1 Z392 1),Z3778,Z7588,(R u1 Z392 1)⟩,⟨Z1049,(R Z4840 u100 100),Z1049,Z1049⟩,⟨Z1734,Z5517,Z1734,Z1734⟩,⟨(R Z2769 u125 125),Z6810,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z547,Z4042,(R Z7812 u108 108),Z547⟩,⟨(R Z1206 u56 56),Z4983,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u7 Z1997 7),(R Z5663 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3046 121),Z6909,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4350,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1389,(R Z5253 u100 100),Z1389,Z1389⟩,⟨Z2262,Z5958,Z2262,Z2262⟩,⟨Z3386,Z7058,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3641,Z7363,(R u71 (R u65 Z126 65) 71)⟩,⟨Z917,Z4736,Z917,Z917⟩,⟨(R u127 Z1586 127),Z5426,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2634,Z6714,Z2634,Z2634⟩⟩,⟨⟨Z452,Z3818,(R Z7639 u108 108),Z452⟩,⟨Z1082,Z4870,Z1082,Z1082⟩,⟨Z1773,Z5564,Z1773,Z1773⟩,⟨(R Z2851 u63 63),Z6842,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z563,Z4102,Z563,Z563⟩,⟨(R u57 Z1248 57),(R Z5008 u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2128 121),(R Z5694 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3119 u128 128),Z6939,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z700,(R Z4422 u100 100),Z700,Z700⟩,⟨(R Z1418 u20 20),Z5305,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2336,Z6042,Z2336,Z2336⟩,⟨Z3441,Z7107,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3505,Z7172,(R u1 Z15 1)⟩,⟨(R Z782 u48 48),(R Z4498 u100 100),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R u84 Z1440 84),(R Z5341 u102 102),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u127 Z2439 127),Z6234,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨Z268,Z3708,(R Z7457 u108 108),Z268⟩,⟨(R u84 Z1003 84),Z4791,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1640,(R Z5458 u102 102),Z1640,Z1640⟩,⟨Z2669,Z6746,Z2669,Z2669⟩⟩,⟨⟨Z485,Z3868,Z7716,Z485⟩,⟨Z1127,Z4939,Z1127,Z1127⟩,⟨Z1834,Z5608,Z1834,Z1834⟩,⟨(R u57 Z2941 57),(R Z6878 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z595 u108 108),Z4259,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1326,Z5202,Z1326,Z1326⟩,⟨Z2198,(R Z5745 u102 102),Z2198,Z2198⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6985,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3563,(R Z7223 u108 108),(R u1 Z36 1)⟩,⟨(R u65 Z849 65),Z4567,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1490,(R Z5363 u102 102),Z1490,Z1490⟩,⟨(R u121 Z2547 121),Z6454,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3737,Z7524,(R u7 Z316 7)⟩,⟨(R u84 Z1019 84),Z4824,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u65 Z1700 65),Z5494,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6777,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z517,Z3998,Z7767,Z517⟩,⟨(R u71 Z1165 71),Z4958,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z1922 u69 69) u102 102),Z5639,(R (R Z1922 u69 69) u102 102),(R (R Z1922 u69 69) u102 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6895,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z4306,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1363,Z5237,Z1363,Z1363⟩,⟨(R Z2239 u108 108),Z5805,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3355,Z7020,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3595,(R Z7279 u108 108),(R u65 Z68 65)⟩,⟨Z895,Z4635,Z895,Z895⟩,⟨Z1547,Z5393,Z1547,Z1547⟩,⟨Z2608,(R Z6614 u108 108),Z2608,Z2608⟩⟩,⟨⟨(R u65 Z418 65),Z3784,(R Z7593 u108 108),(R u65 Z418 65)⟩,⟨Z1058,(R Z4845 u100 100),Z1058,Z1058⟩,⟨Z1746,(R Z5523 u100 100),Z1746,Z1746⟩,⟨(R u126 Z2803 126),Z6816,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z551,Z4059,Z7821,Z551⟩,⟨(R u84 Z1213 84),Z4989,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 Z2095 57),(R Z5668 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z6915,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z681,Z4370,Z681,Z681⟩,⟨Z1393,(R Z5266 u102 102),Z1393,Z1393⟩,⟨Z2295,Z5974,Z2295,Z2295⟩,⟨Z3413,Z7069,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3647,(R Z7373 u108 108),(R Z162 u20 20)⟩,⟨(R Z940 u20 20),Z4745,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u127 Z1594 127),Z5433,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2646,Z6719,Z2646,Z2646⟩⟩,⟨⟨Z461,Z3830,(R Z7648 u108 108),Z461⟩,⟨(R (R Z1100 u30 30) u54 54),Z4889,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1789,Z5582,Z1789,Z1789⟩,⟨(R u127 (R u120 Z2856 120) 127),Z6847,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨Z569,Z4194,Z569,Z569⟩,⟨(R u121 Z1270 121),Z5016,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5703 u100 100),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3204 126),Z6951,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z704,Z4431,Z704,Z704⟩,⟨Z1423,(R Z5315 u100 100),Z1423,Z1423⟩,⟨(R Z2346 u125 125),Z6074,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3451,(R Z7124 u108 108),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3521,Z7192,(R u65 Z19 65)⟩,⟨(R u112 Z797 112),(R Z4518 u102 102),(R u112 Z797 112),(R u112 Z797 112)⟩,⟨Z1464,Z5346,Z1464,Z1464⟩,⟨(R u112 (R u104 Z2495 104) 112),Z6314,(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3715,Z7466,(R (R Z294 u69 69) u72 72)⟩,⟨(R u84 Z1007 84),Z4797,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1656 u128 128),Z5464,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2690 u20 20),Z6750,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨Z489,(R Z3931 u102 102),(R Z7737 u108 108),Z489⟩,⟨(R u7 Z1135 7),Z4943,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1843 u40 40),Z5613,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6883,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z599,(R Z4267 u100 100),Z599,Z599⟩,⟨Z1337,Z5209,Z1337,Z1337⟩,⟨Z2212,Z5764,Z2212,Z2212⟩,⟨Z3321,Z6993,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3569,(R Z7244 u108 108),(R u1 Z40 1)⟩,⟨(R u65 Z856 65),Z4582,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1498 u125 125),(R Z5369 u102 102),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2556,Z6502,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z335 7),Z3750,(R Z7535 u108 108),(R u7 Z335 7)⟩,⟨Z1023,Z4829,Z1023,Z1023⟩,⟨Z1706,Z5501,Z1706,Z1706⟩,⟨(R Z2745 u61 61),(R Z6789 u108 108),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z529,Z4010,(R Z7778 u108 108),Z529⟩,⟨(R u71 Z1172 71),Z4966,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5648,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z3018,Z6900,Z3018,Z3018⟩⟩,⟨⟨Z652,Z4319,Z652,Z652⟩,⟨Z1370,Z5242,Z1370,Z1370⟩,⟨Z2245,Z5826,Z2245,Z2245⟩,⟨Z3373,(R Z7031 u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z87,Z3610,Z7297,Z87⟩,⟨(R u84 Z902 84),Z4687,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1574,Z5406,Z1574,Z1574⟩,⟨Z2613,(R Z6638 u108 108),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z427 65),Z3799,(R Z7601 u108 108),(R u65 Z427 65)⟩,⟨(R Z1070 u69 69),(R Z4853 u102 102),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5528 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u126 Z2816 126),(R Z6825 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z555,Z4071,Z7830,Z555⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z4994 u100 100),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u121 Z2112 121),(R Z5675 u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3060 121),Z6922,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z687,Z4383,Z687,Z687⟩,⟨Z1398,Z5273,Z1398,Z1398⟩,⟨(R (R Z2319 u46 46) u61 61),Z6002,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3424,(R Z7078 u108 108),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3656,Z7416,(R Z166 u20 20)⟩,⟨(R u84 Z945 84),Z4768,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1611,Z5438,Z1611,Z1611⟩,⟨Z2652,Z6725,Z2652,Z2652⟩⟩,⟨⟨Z469,Z3839,(R Z7663 u108 108),Z469⟩,⟨Z1105,Z4921,Z1105,Z1105⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5590 u100 100),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u127 Z2866 127),Z6853,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z573,Z4203,Z573,Z573⟩,⟨(R u121 Z1277 121),Z5034,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5712 u102 102),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3208 126),Z6961,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4446,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1427,Z5319,Z1427,Z1427⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6122,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3456,(R Z7133 u108 108),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3472,Z7150,(R u1 Z5 1)⟩,⟨(R u7 Z723 7),Z4462,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1432,Z5327,Z1432,Z1432⟩,⟨(R Z2423 u48 48),Z6142,(R Z2423 u48 48),(R Z2423 u48 48)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3671,Z7434,(R u7 (R u1 Z206 1) 7)⟩,⟨Z969,Z4782,Z969,Z969⟩,⟨(R u64 Z1616 64),(R Z5445 u100 100),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2661,Z6733,Z2661,Z2661⟩⟩,⟨⟨Z478,Z3859,(R Z7693 u108 108),Z478⟩,⟨Z1116,Z4927,Z1116,Z1116⟩,⟨Z1821,(R Z5598 u102 102),Z1821,Z1821⟩,⟨(R u120 (R u104 Z2910 104) 120),Z6862,(R u120 (R u104 Z2910 104) 120),(R u120 (R u104 Z2910 104) 120)⟩⟩,⟨⟨Z580,Z4222,Z580,Z580⟩,⟨(R (R Z1310 u30 30) u58 58),Z5049,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2186 u108 108),(R Z5723 u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3256 127),Z6974,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3533,Z7203,(R u65 Z26 65)⟩,⟨(R u1 Z814 1),(R Z4539 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1474,(R Z5353 u100 100),Z1474,Z1474⟩,⟨(R u57 Z2515 57),Z6362,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z302 7),Z3722,Z7491,(R u7 Z302 7)⟩,⟨(R u84 Z1012 84),Z4804,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u1 Z1666 1),Z5471,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u120 (R u84 Z2699 84) 120),Z6758,(R u120 (R u84 Z2699 84) 120),(R u120 (R u84 Z2699 84) 120)⟩⟩,⟨⟨Z497,Z3982,Z7751,Z497⟩,⟨(R u7 Z1145 7),Z4950,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1893,Z5621,Z1893,Z1893⟩,⟨(R u121 Z2955 121),Z6888,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z621,Z4279,Z621,Z621⟩,⟨Z1344,Z5216,Z1344,Z1344⟩,⟨Z2230,Z5779,Z2230,Z2230⟩,⟨Z3327,Z7003,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3579,(R Z7261 u108 108),(R u1 Z45 1)⟩,⟨Z873,Z4603,Z873,Z873⟩,⟨(R u126 Z1536 126),Z5377,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6554 u108 108),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z342 7),Z3763,Z7568,(R u7 Z342 7)⟩,⟨Z1044,Z4836,Z1044,Z1044⟩,⟨Z1724,Z5513,Z1724,Z1724⟩,⟨Z2761,Z6799,Z2761,Z2761⟩⟩,⟨⟨(R Z544 u79 79),Z4027,Z7800,(R Z544 u79 79)⟩,⟨(R Z1203 u20 20),(R Z4980 u102 102),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1993 7),(R (R Z5658 u100 100) u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3033 57),Z6905,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z673 u30 30),Z4339,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1384,(R Z5249 u100 100),Z1384,Z1384⟩,⟨Z2256,Z5858,Z2256,Z2256⟩,⟨Z3382,(R Z7049 u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3633,Z7337,(R u7 (R u1 Z101 1) 7)⟩,⟨Z907,Z4715,Z907,Z907⟩,⟨Z1581,(R Z5419 u100 100),Z1581,Z1581⟩,⟨Z2626,(R Z6694 u108 108),Z2626,Z2626⟩⟩,⟨⟨Z440,Z3806,(R Z7627 u108 108),Z440⟩,⟨Z1076,Z4863,Z1076,Z1076⟩,⟨Z1767,Z5546,Z1767,Z1767⟩,⟨(R Z2848 u56 56),Z6837,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z560,Z4087,(R Z7851 u108 108),Z560⟩,⟨(R u57 Z1242 57),(R Z5002 u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2123 121),(R Z5683 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3091,Z6931,Z3091,Z3091⟩⟩,⟨⟨Z693,Z4407,Z693,Z693⟩,⟨Z1407,Z5290,Z1407,Z1407⟩,⟨Z2330,Z6026,Z2330,Z2330⟩,⟨Z3433,Z7097,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3500,(R Z7167 u108 108),(R u1 Z12 1)⟩,⟨Z775,(R Z4478 u100 100),Z775,Z775⟩,⟨(R u84 Z1437 84),Z5336,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u112 Z2428 112),Z6202,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z263,Z3677,(R Z7449 u108 108),Z263⟩,⟨(R u84 Z1000 84),(R Z4788 u102 102),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1633,(R Z5450 u100 100),Z1633,Z1633⟩,⟨Z2665,Z6741,Z2665,Z2665⟩⟩,⟨⟨Z482,Z3863,Z7706,Z482⟩,⟨Z1124,Z4935,Z1124,Z1124⟩,⟨Z1828,(R Z5603 u102 102),Z1828,Z1828⟩,⟨(R u120 (R u104 Z2923 104) 120),Z6868,(R u120 (R u104 Z2923 104) 120),(R u120 (R u104 Z2923 104) 120)⟩⟩,⟨⟨Z589,Z4247,Z589,Z589⟩,⟨Z1317,(R Z5196 u100 100),Z1317,Z1317⟩,⟨Z2194,(R Z5738 u102 102),Z2194,Z2194⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6980,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3547,Z7215,(R u65 Z33 65)⟩,⟨(R u65 Z843 65),Z4554,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1484,(R Z5358 u100 100),Z1484,Z1484⟩,⟨(R u121 Z2541 121),Z6418,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z308 7),Z3732,Z7510,(R u7 Z308 7)⟩,⟨(R u84 Z1016 84),Z4813,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u65 Z1694 65),Z5479,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 (R u84 Z2710 84) 120),Z6764,(R u120 (R u84 Z2710 84) 120),(R u120 (R u84 Z2710 84) 120)⟩⟩,⟨⟨Z512,Z3991,(R Z7763 u108 108),Z512⟩,⟨(R u71 Z1158 71),(R Z4955 u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),Z5628,(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,⟨(R u121 Z2962 121),Z6892,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z635,Z4297,Z635,Z635⟩,⟨Z1355,Z5233,Z1355,Z1355⟩,⟨(R Z2236 u108 108),Z5791,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3351,Z7014,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3591,(R Z7274 u108 108),(R u65 Z65 65)⟩,⟨(R Z888 u20 20),Z4630,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u126 Z1544 126),Z5385,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2596,Z6594,Z2596,Z2596⟩⟩,⟨⟨(R u1 Z398 1),Z3780,Z7589,(R u1 Z398 1)⟩,⟨Z1051,(R Z4841 u100 100),Z1051,Z1051⟩,⟨Z1735,Z5519,Z1735,Z1735⟩,⟨(R Z2770 u125 125),Z6811,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z548,Z4043,(R Z7813 u108 108),Z548⟩,⟨(R (R Z1207 u20 20) u56 56),Z4985,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2083,(R Z5664 u100 100),Z2083,Z2083⟩,⟨(R u121 Z3047 121),Z6910,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4354,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1390,(R Z5254 u100 100),Z1390,Z1390⟩,⟨(R Z2264 u48 48),Z5962,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3388,Z7060,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3642,Z7364,(R u71 (R u65 Z127 65) 71)⟩,⟨Z928,Z4738,Z928,Z928⟩,⟨(R u127 Z1588 127),Z5429,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2637,Z6715,Z2637,Z2637⟩⟩,⟨⟨Z453,Z3823,Z7641,Z453⟩,⟨Z1088,Z4871,Z1088,Z1088⟩,⟨Z1782,Z5572,Z1782,Z1782⟩,⟨(R u120 Z2852 120),(R Z6844 u108 108),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨Z564,Z4114,Z564,Z564⟩,⟨(R u57 Z1254 57),(R Z5010 u102 102),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2131,(R Z5696 u100 100),Z2131,Z2131⟩,⟨(R (R Z3120 u108 108) u128 128),Z6940,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z701,(R Z4426 u102 102),Z701,Z701⟩,⟨(R Z1419 u20 20),Z5308,(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R Z2342 u125 125),Z6046,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3443,Z7108,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3506,Z7181,(R u1 Z16 1)⟩,⟨(R Z783 u48 48),(R Z4506 u100 100),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1443,Z5342,Z1443,Z1443⟩,⟨(R u112 (R u104 Z2482 104) 112),(R Z6278 u108 108),(R u112 (R u104 Z2482 104) 112),(R u112 (R u104 Z2482 104) 112)⟩⟩,⟨⟨Z269,Z3710,Z7461,Z269⟩,⟨(R u84 Z1004 84),Z4793,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1644,(R Z5459 u102 102),Z1644,Z1644⟩,⟨Z2674,Z6747,Z2674,Z2674⟩⟩,⟨⟨Z486,Z3875,(R Z7727 u108 108),Z486⟩,⟨Z1128,(R Z4940 u100 100),Z1128,Z1128⟩,⟨Z1838,Z5609,Z1838,Z1838⟩,⟨(R u57 Z2945 57),(R Z6879 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z596 u108 108),Z4262,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1328,Z5203,Z1328,Z1328⟩,⟨Z2207,(R Z5748 u102 102),Z2207,Z2207⟩,⟨Z3317,Z6986,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3564,Z7227,(R u1 Z37 1)⟩,⟨(R u65 Z851 65),Z4570,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1495 u125 125),(R Z5364 u102 102),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u121 Z2548 121),Z6462,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3738,(R Z7527 u108 108),(R u7 Z317 7)⟩,⟨(R u84 Z1020 84),(R Z4826 u100 100),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u65 Z1701 65),Z5495,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6783,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z518,Z3999,Z7768,Z518⟩,⟨(R u71 Z1167 71),Z4961,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z1923 u69 69) u103 103),Z5641,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6897 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z4307,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1364,Z5238,Z1364,Z1364⟩,⟨(R Z2240 u108 108),Z5809,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3357,Z7021,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3596,Z7282,(R u65 Z69 65)⟩,⟨Z897,Z4642,Z897,Z897⟩,⟨Z1553,Z5395,Z1553,Z1553⟩,⟨Z2610,Z6618,Z2610,Z2610⟩⟩,⟨⟨(R u65 Z421 65),Z3786,Z7594,(R u65 Z421 65)⟩,⟨Z1062,(R Z4847 u100 100),Z1062,Z1062⟩,⟨Z1758,(R Z5524 u100 100),Z1758,Z1758⟩,⟨(R u126 Z2807 126),Z6818,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z552,Z4062,(R Z7827 u108 108),Z552⟩,⟨(R u120 (R u84 Z1215 84) 120),(R (R Z4991 u100 100) u102 102),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u57 Z2099 57),(R Z5670 u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6916,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z683,Z4371,Z683,Z683⟩,⟨Z1394,Z5268,Z1394,Z1394⟩,⟨Z2310,Z5986,Z2310,Z2310⟩,⟨Z3415,Z7072,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z163,Z3649,(R Z7379 u108 108),Z163⟩,⟨(R Z941 u20 20),Z4746,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u127 Z1597 127),Z5434,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2647,Z6720,Z2647,Z2647⟩⟩,⟨⟨Z462,Z3833,Z7651,Z462⟩,⟨(R (R Z1101 u30 30) u54 54),Z4892,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1790,(R (R Z5587 u100 100) u102 102),Z1790,Z1790⟩,⟨(R u127 (R u120 Z2860 120) 127),Z6848,(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨Z570,Z4195,Z570,Z570⟩,⟨(R u121 Z1271 121),Z5017,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5708 u102 102),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3205 126),Z6953,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4434,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1424,(R Z5316 u102 102),Z1424,Z1424⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z6086 u108 108),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3452,Z7129,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3524,Z7194,(R u65 Z21 65)⟩,⟨(R u112 Z800 112),(R Z4530 u102 102),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5347,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R u112 (R Z2503 u108 108) 112) u128 128),Z6318,(R (R u112 (R Z2503 u108 108) 112) u128 128),(R (R u112 (R Z2503 u108 108) 112) u128 128)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3716,(R Z7470 u108 108),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u84 Z1008 84),Z4800,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1657 u128 128),Z5465,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R Z2691 u20 20) u56 56),Z6753,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨Z490,Z3939,Z7741,Z490⟩,⟨(R u7 Z1137 7),Z4944,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1871,Z5615,Z1871,Z1871⟩,⟨(R u121 Z2949 121),Z6884,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z602,(R Z4271 u102 102),Z602,Z602⟩,⟨Z1338,(R Z5210 u100 100),Z1338,Z1338⟩,⟨Z2213,Z5766,Z2213,Z2213⟩,⟨Z3322,Z6994,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3570,Z7250,(R u1 Z41 1)⟩,⟨Z859,Z4583,Z859,Z859⟩,⟨(R Z1499 u125 125),(R Z5371 u102 102),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2560,(R Z6518 u108 108),Z2560,Z2560⟩⟩,⟨⟨(R u7 Z336 7),Z3752,(R Z7542 u108 108),(R u7 Z336 7)⟩,⟨Z1030,Z4830,Z1030,Z1030⟩,⟨Z1712,Z5504,Z1712,Z1712⟩,⟨Z2748,Z6790,Z2748,Z2748⟩⟩,⟨⟨Z535,Z4011,Z7780,Z535⟩,⟨(R u71 Z1174 71),(R Z4967 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5653 u100 100) u102 102),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3020 57),Z6901,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z653,(R Z4322 u100 100),Z653,Z653⟩,⟨Z1373,Z5243,Z1373,Z1373⟩,⟨Z2246,Z5830,Z2246,Z2246⟩,⟨Z3375,(R Z7032 u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z88,Z3611,Z7299,Z88⟩,⟨(R u84 Z903 84),Z4695,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1577 u63 63),Z5408,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2618,Z6642,Z2618,Z2618⟩⟩,⟨⟨(R u65 Z428 65),Z3800,Z7605,(R u65 Z428 65)⟩,⟨(R Z1072 u69 69),(R Z4857 u102 102),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R Z1762 u100 100),(R Z5530 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2825,Z6827,Z2825,Z2825⟩⟩,⟨⟨Z556,(R Z4074 u100 100),Z7832,Z556⟩,⟨(R u120 Z1223 120),(R Z4996 u100 100),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2115 121),(R Z5676 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3071,Z6924,Z3071,Z3071⟩⟩,⟨⟨Z689,Z4387,Z689,Z689⟩,⟨Z1400,Z5275,Z1400,Z1400⟩,⟨(R (R Z2320 u46 46) u61 61),Z6006,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3425,Z7080,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3658,(R Z7419 u108 108),(R u84 Z181 84)⟩,⟨(R u84 Z948 84),(R Z4772 u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1612,Z5439,Z1612,Z1612⟩,⟨Z2656,(R Z6727 u108 108),Z2656,Z2656⟩⟩,⟨⟨Z470,Z3840,Z7671,Z470⟩,⟨Z1107,Z4922,Z1107,Z1107⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5592 u100 100),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u127 Z2869 127),Z6856,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z574,(R Z4206 u100 100),Z574,Z574⟩,⟨(R u121 Z1279 121),Z5042,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2171,(R Z5713 u102 102),Z2171,Z2171⟩,⟨(R u126 Z3209 126),Z6963,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4447,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u84 Z1428 84),Z5321,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6126,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3458,Z7134,Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3489,(R Z7154 u108 108),(R u1 Z6 1)⟩,⟨(R u7 Z725 7),(R (R Z4470 u100 100) u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u84 Z1434 84),(R Z5328 u100 100),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2425 u48 48) u63 63),(R Z6154 u108 108),(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3672,Z7437,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z997 84),Z4784,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1623,(R Z5446 u100 100),Z1623,Z1623⟩,⟨Z2662,Z6735,Z2662,Z2662⟩⟩,⟨⟨Z479,Z3860,Z7696,Z479⟩,⟨Z1118,Z4928,Z1118,Z1118⟩,⟨Z1822,(R Z5599 u102 102),Z1822,Z1822⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z6865 u108 108),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨Z583,Z4234,Z583,Z583⟩,⟨(R (R Z1311 u30 30) u58 58),Z5052,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2187,(R Z5726 u102 102),Z2187,Z2187⟩,⟨(R u127 Z3257 127),Z6975,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3534,Z7204,(R u65 Z27 65)⟩,⟨(R u1 Z817 1),(R Z4545 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1475,(R Z5354 u100 100),Z1475,Z1475⟩,⟨(R u57 Z2518 57),Z6370,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z304 7),Z3725,Z7502,(R u7 Z304 7)⟩,⟨(R u84 Z1013 84),Z4807,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u1 Z1672 1),Z5473,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u84 Z2701 84),(R Z6760 u108 108),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z499,Z3983,Z7752,Z499⟩,⟨(R u7 Z1146 7),Z4952,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1894,Z5623,Z1894,Z1894⟩,⟨(R u121 Z2956 121),Z6889,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z625,Z4283,Z625,Z625⟩,⟨Z1346,Z5217,Z1346,Z1346⟩,⟨Z2232,Z5781,Z2232,Z2232⟩,⟨Z3337,Z7009,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3581,Z7265,(R u65 Z62 65)⟩,⟨Z882,Z4614,Z882,Z882⟩,⟨(R u126 Z1539 126),Z5378,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2584 u58 58),Z6562,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨Z387,Z3775,Z7578,Z387⟩,⟨Z1046,(R (R Z4838 u100 100) u102 102),Z1046,Z1046⟩,⟨Z1726,Z5515,Z1726,Z1726⟩,⟨(R Z2766 u125 125),(R Z6802 u108 108),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R Z545 u79 79),Z4030,Z7801,(R Z545 u79 79)⟩,⟨(R (R Z1204 u20 20) u56 56),Z4981,(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u7 Z1995 7),(R (R Z5659 u100 100) u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3034 57),Z6906,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4346,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1386,(R Z5250 u100 100),Z1386,Z1386⟩,⟨Z2257,Z5864,Z2257,Z2257⟩,⟨Z3384,Z7051,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3635,(R Z7349 u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨Z910,Z4734,Z910,Z910⟩,⟨(R u127 Z1583 127),(R Z5420 u102 102),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2629,(R Z6698 u108 108),Z2629,Z2629⟩⟩,⟨⟨Z441,Z3808,(R Z7628 u108 108),Z441⟩,⟨Z1077,Z4864,Z1077,Z1077⟩,⟨Z1770,Z5549,Z1770,Z1770⟩,⟨(R (R Z2849 u56 56) u63 63),Z6840,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨Z561,Z4091,Z561,Z561⟩,⟨(R u57 Z1244 57),(R Z5006 u102 102),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2125 121),(R Z5685 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3095 u58 58),Z6936,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z696,Z4414,Z696,Z696⟩,⟨Z1410,Z5298,Z1410,Z1410⟩,⟨Z2332,Z6030,Z2332,Z2332⟩,⟨Z3437,(R Z7103 u108 108),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3501,(R Z7168 u108 108),(R u1 Z13 1)⟩,⟨Z779,(R Z4490 u100 100),Z779,Z779⟩,⟨(R u84 Z1438 84),Z5338,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u127 (R u112 Z2430 112) 127),Z6206,(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩⟩,⟨⟨Z265,Z3679,Z7453,Z265⟩,⟨(R u84 Z1001 84),Z4789,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1635,(R Z5452 u100 100),Z1635,Z1635⟩,⟨Z2666,(R Z6744 u108 108),Z2666,Z2666⟩⟩,⟨⟨Z483,Z3864,(R Z7708 u108 108),Z483⟩,⟨Z1125,Z4937,Z1125,Z1125⟩,⟨Z1832,(R Z5604 u102 102),Z1832,Z1832⟩,⟨(R (R u120 Z2926 120) u128 128),(R Z6870 u108 108),(R (R u120 Z2926 120) u128 128),(R (R u120 Z2926 120) u128 128)⟩⟩,⟨⟨Z593,Z4254,Z593,Z593⟩,⟨Z1320,(R Z5197 u102 102),Z1320,Z1320⟩,⟨Z2195,(R Z5741 u102 102),Z2195,Z2195⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6981,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3548,Z7217,(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z845 65),Z4555,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1485,(R Z5359 u100 100),Z1485,Z1485⟩,⟨(R u121 Z2542 121),(R Z6434 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z309 7),Z3733,(R Z7518 u108 108),(R u7 Z309 7)⟩,⟨(R u84 Z1017 84),(R Z4814 u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u65 Z1695 65),Z5484,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2719,Z6772,Z2719,Z2719⟩⟩,⟨⟨Z514,Z3994,(R Z7764 u108 108),Z514⟩,⟨(R u71 Z1161 71),Z4956,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z1920 u69 69) u102 102) u103 103),Z5630,(R (R (R Z1920 u69 69) u102 102) u103 103),(R (R (R Z1920 u69 69) u102 102) u103 103)⟩,⟨(R u121 Z2963 121),Z6893,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z644,Z4298,Z644,Z644⟩,⟨Z1358,(R Z5235 u100 100),Z1358,Z1358⟩,⟨(R Z2237 u108 108),Z5794,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3352,Z7016,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3593,Z7275,(R u65 Z66 65)⟩,⟨(R u84 Z892 84),Z4631,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u126 Z1545 126),Z5386,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2602,Z6602,Z2602,Z2602⟩⟩,⟨⟨Z410,Z3782,Z7590,Z410⟩,⟨Z1053,(R Z4843 u100 100),Z1053,Z1053⟩,⟨Z1736,(R (R Z5521 u100 100) u102 102),Z1736,Z1736⟩,⟨(R Z2771 u125 125),(R Z6814 u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z549,Z4055,(R Z7814 u108 108),Z549⟩,⟨(R u84 Z1209 84),Z4986,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2086 57),(R Z5666 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3048 121),Z6911,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z679,Z4362,Z679,Z679⟩,⟨Z1391,(R Z5256 u100 100),Z1391,Z1391⟩,⟨Z2266,Z5966,Z2266,Z2266⟩,⟨Z3403,Z7061,Z3403,Z3403⟩⟩⟩,⟨⟨⟨Z141,Z3644,(R Z7366 u108 108),Z141⟩,⟨Z932,(R Z4739 u100 100),Z932,Z932⟩,⟨Z1590,(R Z5431 u100 100),Z1590,Z1590⟩,⟨Z2642,Z6716,Z2642,Z2642⟩⟩,⟨⟨Z456,Z3824,Z7645,Z456⟩,⟨(R Z1097 u30 30),Z4874,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1787,Z5575,Z1787,Z1787⟩,⟨(R u127 (R u120 Z2853 120) 127),Z6845,(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩⟩,⟨⟨Z565,Z4115,Z565,Z565⟩,⟨(R u121 Z1265 121),Z5013,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2136,(R Z5698 u100 100),Z2136,Z2136⟩,⟨(R Z3121 u108 108),(R Z6942 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z702,(R Z4427 u102 102),Z702,Z702⟩,⟨Z1421,Z5313,Z1421,Z1421⟩,⟨(R Z2344 u125 125),Z6054,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3445,Z7112,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3517,(R Z7184 u108 108),(R u1 Z17 1)⟩,⟨(R Z784 u48 48),(R Z4507 u100 100),(R Z784 u48 48),(R Z784 u48 48)⟩,⟨Z1447,Z5343,Z1447,Z1447⟩,⟨(R u112 Z2484 112),Z6294,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z272,Z3712,Z7462,Z272⟩,⟨(R u84 Z1005 84),Z4794,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z1654 u128 128),(R Z5460 u102 102),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2680,Z6748,Z2680,Z2680⟩⟩,⟨⟨Z487,Z3881,(R Z7728 u108 108),Z487⟩,⟨Z1129,(R Z4941 u102 102),Z1129,Z1129⟩,⟨(R Z1839 u40 40),Z5611,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u57 Z2946 57),(R Z6880 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z597 u108 108),Z4263,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1331,Z5204,Z1331,Z1331⟩,⟨Z2208,Z5757,Z2208,Z2208⟩,⟨Z3318,(R Z6988 u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3566,Z7231,(R u1 Z38 1)⟩,⟨(R u65 Z853 65),Z4574,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1496 u125 125),(R Z5365 u102 102),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u121 Z2550 121),Z6494,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z328 71),Z3739,Z7529,(R u71 Z328 71)⟩,⟨(R u84 Z1021 84),(R Z4827 u102 102),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u65 Z1703 65),Z5497,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6785,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z519,(R Z4002 u100 100),Z7769,Z519⟩,⟨(R u71 Z1169 71),Z4962,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1931,Z5643,Z1931,Z1931⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6898,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z650 u69 69),Z4317,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1365,Z5239,Z1365,Z1365⟩,⟨Z2241,Z5812,Z2241,Z2241⟩,⟨Z3359,Z7025,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3606,(R Z7287 u108 108),(R u65 Z70 65)⟩,⟨Z899,Z4643,Z899,Z899⟩,⟨Z1554,Z5403,Z1554,Z1554⟩,⟨Z2611,Z6622,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z422 65),Z3789,Z7595,(R u65 Z422 65)⟩,⟨Z1064,(R Z4849 u102 102),Z1064,Z1064⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5526 u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6822,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z553,Z4063,(R Z7828 u108 108),Z553⟩,⟨(R u120 Z1217 120),(R Z4992 u100 100),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u57 Z2100 57),(R Z5672 u100 100),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3058 121),Z6919,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z684,(R Z4374 u100 100),Z684,Z684⟩,⟨Z1395,Z5269,Z1395,Z1395⟩,⟨(R (R Z2316 u46 46) u61 61),Z5990,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3418,Z7074,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3651,Z7404,(R Z164 u20 20)⟩,⟨(R Z942 u20 20),Z4747,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1600 u79 79),Z5435,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨Z2649,Z6723,Z2649,Z2649⟩⟩,⟨⟨Z464,Z3835,Z7660,Z464⟩,⟨(R (R Z1102 u30 30) u54 54),Z4896,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1791,(R Z5588 u100 100),Z1791,Z1791⟩,⟨(R u127 Z2862 127),Z6849,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z571,Z4201,Z571,Z571⟩,⟨(R u121 Z1274 121),Z5019,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2160 u58 58),(R Z5709 u102 102),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3206 126),(R Z6955 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4438,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u84 Z1425 84),Z5317,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u126 Z2380 126),Z6110,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3454,Z7130,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3527,Z7195,(R u65 Z22 65)⟩,⟨(R u112 Z803 112),(R Z4531 u102 102),(R u112 Z803 112),(R u112 Z803 112)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5348,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2507,(R Z6334 u108 108),Z2507,Z2507⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3718,Z7472,(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u84 Z1009 84),(R Z4801 u100 100),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1658 u128 128),Z5467,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u120 Z2693 120),Z6754,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z491,Z3955,(R Z7744 u108 108),Z491⟩,⟨(R u7 Z1139 7),Z4946,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1874,Z5617,Z1874,Z1874⟩,⟨(R u121 Z2951 121),Z6885,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z605,Z4274,Z605,Z605⟩,⟨Z1339,(R Z5211 u102 102),Z1339,Z1339⟩,⟨Z2214,Z5774,Z2214,Z2214⟩,⟨Z3323,Z7000,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3572,Z7251,(R u1 Z42 1)⟩,⟨Z864,Z4590,Z864,Z864⟩,⟨(R u126 Z1530 126),Z5373,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2563,Z6534,Z2563,Z2563⟩⟩,⟨⟨(R u7 Z337 7),Z3754,(R Z7548 u108 108),(R u7 Z337 7)⟩,⟨Z1032,Z4832,Z1032,Z1032⟩,⟨Z1714,(R Z5509 u100 100),Z1714,Z1714⟩,⟨Z2749,Z6791,Z2749,Z2749⟩⟩,⟨⟨(R Z540 u79 79),Z4014,(R Z7792 u108 108),(R Z540 u79 79)⟩,⟨(R u71 Z1175 71),Z4974,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R Z5654 u100 100) u102 102),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z3021 57),Z6902,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z654,(R Z4326 u102 102),Z654,Z654⟩,⟨Z1375,Z5245,Z1375,Z1375⟩,⟨Z2250,Z5833,Z2250,Z2250⟩,⟨Z3376,Z7038,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3613,Z7300,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z904 84),Z4702,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1578 u63 63),Z5410,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2619,Z6646,Z2619,Z2619⟩⟩,⟨⟨(R u65 Z430 65),Z3801,(R Z7608 u108 108),(R u65 Z430 65)⟩,⟨(R Z1073 u69 69),Z4859,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R Z1763 u102 102),(R Z5536 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2837,Z6831,Z2837,Z2837⟩⟩,⟨⟨Z557,Z4082,(R Z7837 u108 108),Z557⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z4997 u100 100),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u121 Z2117 121),(R Z5678 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 Z3088 64),Z6925,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z690,Z4391,Z690,Z690⟩,⟨Z1401,Z5277,Z1401,Z1401⟩,⟨(R Z2321 u61 61),(R Z6014 u108 108),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3427,Z7083,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z3661,Z7424,(R (R Z189 u72 72) u100 100)⟩,⟨(R u84 Z950 84),Z4774,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u64 Z1613 64),Z5441,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨Z2657,Z6729,Z2657,Z2657⟩⟩,⟨⟨Z472,Z3841,(R Z7683 u108 108),Z472⟩,⟨Z1109,Z4924,Z1109,Z1109⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z5593 u100 100),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u120 Z2905 120),(R Z6859 u108 108),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z575,(R Z4211 u102 102),Z575,Z575⟩,⟨(R u121 Z1280 121),Z5043,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2180,(R Z5715 u102 102),Z2180,Z2180⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z6964,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),Z4450,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u84 Z1429 84),Z5322,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 Z2393 126),Z6130,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3469,(R Z7141 u108 108),Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3491,Z7155,(R u1 Z7 1)⟩,⟨Z758,(R Z4473 u100 100),Z758,Z758⟩,⟨(R u84 Z1435 84),(R Z5329 u102 102),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2426 u48 48) u63 63),Z6162,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩⟩,⟨⟨Z247,Z3674,(R Z7440 u108 108),Z247⟩,⟨(R u84 Z998 84),Z4786,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u64 Z1624 64),(R Z5448 u100 100),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2663,Z6738,Z2663,Z2663⟩⟩,⟨⟨Z480,Z3861,(R Z7701 u108 108),Z480⟩,⟨Z1121,Z4932,Z1121,Z1121⟩,⟨Z1826,(R Z5600 u102 102),Z1826,Z1826⟩,⟨(R u120 (R u104 Z2916 104) 120),Z6866,(R u120 (R u104 Z2916 104) 120),(R u120 (R u104 Z2916 104) 120)⟩⟩,⟨⟨Z584,Z4239,Z584,Z584⟩,⟨(R (R Z1313 u30 30) u58 58),Z5193,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2188 u108 108),(R Z5727 u102 102),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z6976,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3545,Z7208,(R u65 Z31 65)⟩,⟨(R u1 Z823 1),(R Z4546 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1476,(R Z5355 u100 100),Z1476,Z1476⟩,⟨(R u121 Z2535 121),(R Z6386 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3727,Z7506,(R u7 Z305 7)⟩,⟨(R u84 Z1014 84),Z4809,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u65 Z1689 65),Z5476,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 Z2703 120),Z6761,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨Z500,Z3986,Z7753,Z500⟩,⟨(R u7 Z1148 7),Z4953,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1897,Z5626,Z1897,Z1897⟩,⟨(R u121 Z2957 121),Z6890,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z631,Z4291,Z631,Z631⟩,⟨Z1347,Z5220,Z1347,Z1347⟩,⟨Z2233,Z5784,Z2233,Z2233⟩,⟨Z3339,Z7010,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3585,Z7266,(R u65 Z63 65)⟩,⟨(R Z885 u20 20),Z4615,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u126 Z1541 126),Z5380,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6570,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u1 Z389 1),Z3776,Z7587,(R u1 Z389 1)⟩,⟨Z1047,(R Z4839 u100 100),Z1047,Z1047⟩,⟨Z1729,Z5516,Z1729,Z1729⟩,⟨(R Z2767 u125 125),Z6808,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z546,Z4041,Z7802,Z546⟩,⟨(R (R Z1205 u20 20) u56 56),Z4982,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u7 Z1996 7),(R (R Z5661 u100 100) u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6907,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4347,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1388,(R Z5252 u100 100),Z1388,Z1388⟩,⟨Z2258,Z5954,Z2258,Z2258⟩,⟨Z3385,Z7055,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3639,Z7362,(R u71 (R u65 Z125 65) 71)⟩,⟨Z915,Z4735,Z915,Z915⟩,⟨Z1584,Z5421,Z1584,Z1584⟩,⟨Z2632,Z6713,Z2632,Z2632⟩⟩,⟨⟨Z450,Z3809,Z7633,Z450⟩,⟨Z1079,Z4866,Z1079,Z1079⟩,⟨Z1771,Z5557,Z1771,Z1771⟩,⟨(R (R Z2850 u56 56) u63 63),Z6841,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨Z562,Z4099,Z562,Z562⟩,⟨(R u57 Z1245 57),(R Z5007 u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2126 121),(R Z5693 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3118 u108 108) u128 128),Z6938,(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨Z699,Z4415,Z699,Z699⟩,⟨Z1413,Z5301,Z1413,Z1413⟩,⟨Z2334,Z6038,Z2334,Z2334⟩,⟨Z3439,Z7106,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3503,(R Z7169 u108 108),(R u1 Z14 1)⟩,⟨(R Z780 u48 48),(R Z4494 u100 100),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1439,(R Z5340 u100 100),Z1439,Z1439⟩,⟨(R u127 (R u112 Z2433 112) 127),(R Z6218 u108 108),(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩⟩,⟨⟨Z267,Z3707,Z7454,Z267⟩,⟨(R u84 Z1002 84),Z4790,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1638,(R Z5454 u102 102),Z1638,Z1638⟩,⟨Z2668,Z6745,Z2668,Z2668⟩⟩,⟨⟨Z484,Z3866,(R Z7714 u108 108),Z484⟩,⟨Z1126,Z4938,Z1126,Z1126⟩,⟨Z1833,(R Z5606 u102 102),Z1833,Z1833⟩,⟨(R u57 Z2940 57),Z6872,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z594 u108 108),Z4255,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1322,Z5198,Z1322,Z1322⟩,⟨Z2196,(R Z5743 u102 102),Z2196,Z2196⟩,⟨(R u127 (R Z3263 u125 125) 127),Z6982,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨Z35,Z3550,Z7220,Z35⟩,⟨(R u65 Z847 65),Z4559,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1487,(R Z5361 u100 100),Z1487,Z1487⟩,⟨(R u121 Z2544 121),Z6450,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3735,Z7520,(R u7 Z315 7)⟩,⟨(R u84 Z1018 84),Z4820,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u65 Z1698 65),Z5486,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2735,(R Z6775 u108 108),Z2735,Z2735⟩⟩,⟨⟨Z515,Z3995,(R Z7765 u108 108),Z515⟩,⟨(R u71 Z1163 71),Z4957,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z1921 u69 69) u102 102) u103 103),Z5638,(R (R (R Z1921 u69 69) u102 102) u103 103),(R (R (R Z1921 u69 69) u102 102) u103 103)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6894,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z4299,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1362,(R Z5236 u102 102),Z1362,Z1362⟩,⟨(R Z2238 u108 108),Z5802,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3353,(R Z7018 u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3594,Z7276,(R u65 Z67 65)⟩,⟨(R u84 Z894 84),Z4634,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u126 Z1546 126),Z5388,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2607,Z6606,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z415 65),Z3783,Z7591,(R u65 Z415 65)⟩,⟨Z1056,(R Z4844 u100 100),Z1056,Z1056⟩,⟨Z1737,(R Z5522 u100 100),Z1737,Z1737⟩,⟨(R u126 (R u120 Z2800 120) 126),Z6815,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨Z550,Z4058,(R Z7819 u108 108),Z550⟩,⟨(R u120 Z1212 120),Z4987,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2089 57),(R Z5667 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z6913 u108 108),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z680,Z4363,Z680,Z680⟩,⟨Z1392,(R Z5258 u102 102),Z1392,Z1392⟩,⟨(R Z2267 u48 48),Z5970,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3412,(R Z7064 u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z156,Z3645,Z7370,Z156⟩,⟨(R Z938 u20 20),Z4741,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u127 Z1592 127),(R Z5432 u102 102),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2645,Z6717,Z2645,Z2645⟩⟩,⟨⟨Z459,Z3825,Z7646,Z459⟩,⟨(R (R Z1098 u30 30) u54 54),Z4881,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1788,Z5579,Z1788,Z1788⟩,⟨(R u120 Z2855 120),Z6846,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨Z566,Z4191,Z566,Z566⟩,⟨(R u121 Z1268 121),Z5015,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2151,(R Z5700 u100 100),Z2151,Z2151⟩,⟨(R (R Z3123 u108 108) u128 128),Z6944,(R (R Z3123 u108 108) u128 128),(R (R Z3123 u108 108) u128 128)⟩⟩,⟨⟨Z703,Z4430,Z703,Z703⟩,⟨(R u84 Z1422 84),Z5314,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2345 u125 125),Z6058,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3447,(R Z7114 u108 108),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3519,Z7188,(R u1 Z18 1)⟩,⟨Z796,(R Z4514 u102 102),Z796,Z796⟩,⟨Z1461,Z5344,Z1461,Z1461⟩,⟨(R u112 (R u104 Z2489 104) 112),Z6306,(R u112 (R u104 Z2489 104) 112),(R u112 (R u104 Z2489 104) 112)⟩⟩,⟨⟨Z290,Z3713,(R Z7464 u108 108),Z290⟩,⟨(R u84 Z1006 84),Z4795,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1655 u128 128),(R Z5462 u102 102),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R (R Z2689 u20 20) u56 56),Z6749,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨Z488,Z3895,Z7734,Z488⟩,⟨(R u7 Z1132 7),Z4942,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1842,Z5612,Z1842,Z1842⟩,⟨(R u57 Z2947 57),Z6881,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z598 u108 108),(R Z4266 u100 100),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1336,Z5206,Z1336,Z1336⟩,⟨Z2210,Z5759,Z2210,Z2210⟩,⟨Z3319,Z6990,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3568,(R Z7234 u108 108),(R u1 Z39 1)⟩,⟨(R u65 Z854 65),Z4575,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1497 u125 125),(R Z5368 u102 102),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u121 Z2551 121),Z6498,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R (R (R (R u71 (R Z333 u69 69) 71) u72 72) u79 79) u103 103),Z3741,Z7530,(R (R (R (R u71 (R Z333 u69 69) 71) u72 72) u79 79) u103 103)⟩,⟨(R u84 Z1022 84),Z4828,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u65 Z1704 65),Z5499,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6786,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z522,(R Z4006 u102 102),(R Z7772 u108 108),Z522⟩,⟨(R u71 Z1171 71),Z4964,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5645,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6899,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z4318,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1366,Z5241,Z1366,Z1366⟩,⟨Z2244,Z5823,Z2244,Z2244⟩,⟨Z3372,Z7026,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3609,(R Z7288 u108 108),(R u65 Z71 65)⟩,⟨(R u84 Z901 84),Z4679,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1565,Z5404,Z1565,Z1565⟩,⟨Z2612,Z6626,Z2612,Z2612⟩⟩,⟨⟨(R u65 Z424 65),Z3793,Z7596,(R u65 Z424 65)⟩,⟨Z1067,(R Z4850 u102 102),Z1067,Z1067⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5527 u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6823,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z554,Z4067,(R Z7829 u108 108),Z554⟩,⟨(R u84 Z1219 84),(R Z4993 u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2102 57),(R Z5674 u100 100),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3059 121),Z6920,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z686,(R Z4375 u100 100),Z686,Z686⟩,⟨Z1397,Z5272,Z1397,Z1397⟩,⟨(R (R Z2318 u46 46) u61 61),Z5998,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3422,Z7075,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3653,Z7413,(R Z165 u20 20)⟩,⟨Z943,Z4749,Z943,Z943⟩,⟨Z1606,Z5437,Z1606,Z1606⟩,⟨Z2651,Z6724,Z2651,Z2651⟩⟩,⟨⟨Z467,Z3837,Z7661,Z467⟩,⟨Z1103,Z4899,Z1103,Z1103⟩,⟨Z1805,(R Z5589 u100 100),Z1805,Z1805⟩,⟨Z2864,(R Z6852 u108 108),Z2864,Z2864⟩⟩,⟨⟨Z572,Z4202,Z572,Z572⟩,⟨(R u121 Z1276 121),Z5027,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5711 u102 102),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3207 126),Z6957,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4439,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1426,Z5318,Z1426,Z1426⟩,⟨(R u126 Z2384 126),Z6114,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3455,Z7131,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3530,(R Z7198 u108 108),(R u65 Z23 65)⟩,⟨(R (R Z805 u72 72) u79 79),(R Z4534 u102 102),(R (R Z805 u72 72) u79 79),(R (R Z805 u72 72) u79 79)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5350,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),Z6354,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3719,(R Z7484 u108 108),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u84 Z1010 84),(R Z4802 u102 102),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1659,Z5468,Z1659,Z1659⟩,⟨(R u84 Z2696 84),Z6756,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z492,Z3974,Z7747,Z492⟩,⟨(R u7 Z1141 7),Z4947,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1879,Z5619,Z1879,Z1879⟩,⟨(R u121 Z2952 121),Z6886,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z609,Z4275,Z609,Z609⟩,⟨Z1340,Z5212,Z1340,Z1340⟩,⟨Z2226,Z5775,Z2226,Z2226⟩,⟨Z3325,Z7001,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3574,(R Z7253 u108 108),(R u1 Z43 1)⟩,⟨Z869,Z4599,Z869,Z869⟩,⟨(R u126 Z1533 126),Z5374,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2576,Z6538,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z339 7),Z3756,(R Z7561 u108 108),(R u7 Z339 7)⟩,⟨Z1038,Z4833,Z1038,Z1038⟩,⟨Z1715,Z5511,Z1715,Z1715⟩,⟨Z2757,Z6794,Z2757,Z2757⟩⟩,⟨⟨(R Z541 u79 79),Z4018,Z7797,(R Z541 u79 79)⟩,⟨Z1177,Z4977,Z1177,Z1177⟩,⟨(R u7 Z1990 7),(R (R Z5655 u100 100) u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3022 57),Z6903,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z657,Z4331,Z657,Z657⟩,⟨Z1377,(R (R Z5247 u100 100) u102 102),Z1377,Z1377⟩,⟨Z2251,Z5853,Z2251,Z2251⟩,⟨Z3378,Z7043,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3620,(R Z7303 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z905 84),Z4703,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1579 u63 63),Z5413,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2620,(R Z6658 u108 108),Z2620,Z2620⟩⟩,⟨⟨(R u65 Z431 65),Z3803,(R Z7614 u108 108),(R u65 Z431 65)⟩,⟨(R Z1074 u69 69),Z4860,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z5537 u102 102),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨Z2838,Z6832,Z2838,Z2838⟩⟩,⟨⟨Z558,Z4083,(R Z7838 u108 108),Z558⟩,⟨Z1235,(R Z4998 u100 100),Z1235,Z1235⟩,⟨(R u121 Z2119 121),(R Z5681 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 Z3089 64),Z6926,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z691,Z4399,Z691,Z691⟩,⟨Z1404,Z5283,Z1404,Z1404⟩,⟨Z2323,Z6018,Z2323,Z2323⟩,⟨Z3428,Z7084,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3663,Z7427,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z952 84),Z4775,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1614,(R (R Z5443 u100 100) u102 102),Z1614,Z1614⟩,⟨Z2658,Z6731,Z2658,Z2658⟩⟩,⟨⟨Z473,Z3854,Z7689,Z473⟩,⟨Z1114,(R Z4925 u100 100),Z1114,Z1114⟩,⟨(R Z1817 u103 103),(R Z5594 u100 100),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 (R u104 Z2907 104) 120),Z6860,(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩⟩,⟨⟨Z577,Z4215,Z577,Z577⟩,⟨Z1282,Z5045,Z1282,Z1282⟩,⟨(R Z2183 u108 108),(R Z5720 u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3254 127),Z6965,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u7 Z720 7),Z4451,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1430,Z5323,Z1430,Z1430⟩,⟨Z2401,Z6134,Z2401,Z2401⟩,⟨Z3470,Z7145,Z3470,Z3470⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39431 ok39431)
