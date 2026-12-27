import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1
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
private def s33147 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116557561364524) (lf 8781343814799604269076) (lf 90117)) (node (lf 1008894837821472912) (lf 8486457120597125791768) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5436465223) (lf 1035940071326974004) (lf 5436465223) (lf 5436465223)) (node (lf 135255098540210) (lf 8412724220483030745172) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1138699) (lf 1116992772475125814) (lf 8781532967083465801750) (lf 1138699)) (node (lf 26941055082509) (lf 100059450884124) (lf 26941055082509) (lf 26941055082509)) (node (lf 12618104419557713788950) (lf 1035927976699035702) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3195163) (lf 8634112177562782056544) (lf 3195163) (lf 3195163))) (node (node (lf 1204243) (lf 1026940571136852058) (lf 8781532978078582079530) (lf 1204243)) (node (lf 1107989974220062870) (lf 1080983764853276700) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101272273) (lf 981901273039798330) (lf 15101272273) (lf 15101272273)) (node (lf 3342667) (lf 7010483398720960593928) (lf 3342667) (lf 3342667))) (node (node (lf 119307280507029) (lf 1053925882802307096) (lf 119307280507029) (lf 119307280507029)) (node (lf 1026937276495052932) (lf 1053958868151468076) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1630363545429098570) (lf 1080989262411497544) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 9060286475) (lf 8781325796003048243212) (lf 9060286475) (lf 9060286475)))) (node (node (node (lf 1597573) (lf 9060286516) (lf 8781388850795878055956) (lf 1597573)) (node (lf 55528357404707) (lf 9371927857734559154200) (lf 55528357404707) (lf 55528357404707)) (node (lf 62127843434569) (lf 125351037157428) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114783927) (lf 9150639019429028773972) (lf 17114783927) (lf 17114783927))) (node (node (lf 79174300680324) (lf 116557292929096) (lf 7305649328194964455450) (lf 79174300680324)) (node (lf 12819243183) (lf 119852807700508) (lf 12819243183) (lf 12819243183)) (node (lf 48933972287513) (lf 8265096208204882935862) (lf 48933972287513) (lf 48933972287513)) (node (lf 3309863) (lf 9150666049822886068324) (lf 3309863) (lf 3309863))) (node (node (lf 46731190542357) (lf 1117015862219309152) (lf 7969885260326791331908) (lf 46731190542357)) (node (lf 69823216672799) (lf 1117019159478976540) (lf 69823216672799) (lf 69823216672799)) (node (lf 15504007331) (lf 1144037459110920250) (lf 15504007331) (lf 15504007331)) (node (lf 3408225) (lf 7969741112153366380552) (lf 3408225) (lf 3408225))) (node (node (lf 85231410240267290920763402) (lf 1116976278525083672) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 48933166964805) (lf 1080989262411497516) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826572574823) (lf 8486457149184428113996) (lf 69826572574823) (lf 69826572574823)) (node (lf 954846693215076376) (lf 7305631306099873546252) (lf 954846693215076376) (lf 954846693215076376)))) (node (node (node (lf 2483134469) (lf 136348502523956) (lf 8781623037976501747732) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 9150638986443679940632) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 132505178579089) (lf 1080987063388209204) (lf 132505178579089) (lf 132505178579089)) (node (lf 3162371) (lf 1080989262411497558) (lf 3162371) (lf 3162371))) (node (node (lf 1695889) (lf 1026932874287022156) (lf 7969759141945038684196) (lf 1695889)) (node (lf 1450159) (lf 139646433034268) (lf 1450159) (lf 1450159)) (node (lf 1558295504352788506) (lf 8634058111277509328950) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3375413) (lf 7674476113383164837896) (lf 3375413) (lf 3375413))) (node (node (lf 47832447000599) (lf 1117021359777448042) (lf 47832447000599) (lf 47832447000599)) (node (lf 1450145) (lf 131948911951916) (lf 1450145) (lf 1450145)) (node (lf 13208400242012121219142) (lf 1117004865827602504) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3457387) (lf 8781532959386884407304) (lf 3457387) (lf 3457387))) (node (node (lf 1946329101) (lf 954846689523875864) (lf 1946329101) (lf 1946329101)) (node (lf 99740291179273090748661770) (lf 1035927976698888244) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411994799) (lf 9150566957436944203852) (lf 131407411994799) (lf 131407411994799)) (node (lf 9328492572) (lf 8781415867995595816972) (lf 9328492572) (lf 9328492572)))) (node (node (node (lf 581639) (lf 100061329932299) (lf 7969741119849947774998) (lf 581639)) (node (lf 96768164659336) (lf 136347495268380) (lf 96768164659336) (lf 96768164659336)) (node (lf 14698569875) (lf 1144046255204073524) (lf 14698569875) (lf 14698569875)) (node (lf 3244301) (lf 9150593986731289870426) (lf 3244301) (lf 3244301))) (node (node (lf 3288473609) (lf 1080980467862077524) (lf 7969849215037097885734) (lf 3288473609)) (node (lf 1499191) (lf 1053958868151468060) (lf 1499191) (lf 1499191)) (node (lf 15101288655) (lf 9150620988537844842550) (lf 15101288655) (lf 15101288655)) (node (lf 3309887) (lf 5903633718300100444168) (lf 3309887) (lf 3309887))) (node (node (lf 18143619768329) (lf 1026904284635299864) (lf 18143619768329) (lf 18143619768329)) (node (lf 55530236715075) (lf 123151745351724) (lf 55530236715075) (lf 55530236715075)) (node (lf 131407143297191) (lf 131948912230472) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375481) (lf 7231790286609372577804) (lf 3375481) (lf 3375481))) (node (node (lf 1302679) (lf 1116976278525247512) (lf 1302679) (lf 1302679)) (node (lf 44535388921925) (lf 112155286896692) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194321) (lf 9150666036628746534988) (lf 16175194321) (lf 16175194321)) (node (lf 125351036682251) (lf 7010438369321756573716) (lf 125351036682251) (lf 125351036682251))))) (node (node (node (node (lf 155655) (lf 125353654517804) (lf 7231844334202947633172) (lf 155655)) (node (lf 2886000675) (lf 9371900836136794882072) (lf 2886000675) (lf 2886000675)) (node (lf 7449731143) (lf 1144026463994478644) (lf 7449731143) (lf 7449731143)) (node (lf 8121147479) (lf 9150593983432754987092) (lf 8121147479) (lf 8121147479))) (node (node (lf 614411) (lf 123154631229498) (lf 7969930271034297679894) (lf 614411)) (node (lf 1433647) (lf 100061329932316) (lf 1433647) (lf 1433647)) (node (lf 53332287348821) (lf 7822338321638029361206) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178785) (lf 8855491120846208843872) (lf 3178785) (lf 3178785))) (node (node (lf 10134659219) (lf 1117012562409111563) (lf 7305793455477668479024) (lf 10134659219)) (node (lf 8120606745) (lf 1035951066443415580) (lf 8120606745) (lf 8120606745)) (node (lf 123709555343520) (lf 1117009263874179130) (lf 123709555343520) (lf 123709555343520)) (node (lf 3342673) (lf 7969714090555602108424) (lf 3342673) (lf 3342673))) (node (node (lf 88520954912905) (lf 819738698689445912) (lf 88520954912905) (lf 88520954912905)) (node (lf 56630151028807) (lf 126450683002924) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407411962059) (lf 1080990361923141704) (lf 131407411962059) (lf 131407411962059)) (node (lf 83571943768088) (lf 6272586616372495335436) (lf 83571943768088) (lf 83571943768088)))) (node (node (node (lf 1204363) (lf 116553870114827) (lf 7305676346494193844244) (lf 1204363)) (node (lf 55528894275589) (lf 9150593950447406153752) (lf 55528894275589) (lf 55528894275589)) (node (lf 62128917192781) (lf 136347495612468) (lf 62128917192781) (lf 62128917192781)) (node (lf 206716307161176) (lf 9372062998708729348180) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 253969) (lf 123154362794056) (lf 7674737332057157451802) (lf 253969)) (node (lf 16040452267) (lf 136347495383068) (lf 16040452267) (lf 16040452267)) (node (lf 66526426767385) (lf 8855392018564662329398) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244331) (lf 9150639029324633423974) (lf 3244331) (lf 3244331))) (node (node (lf 83418980840616371454885892) (lf 1053967666459263076) (lf 8781623064364780814404) (lf 83418980840616371454885892)) (node (lf 96114251522628260181950494) (lf 1144042956669141020) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1876069) (lf 1080992560946430010) (lf 1876069) (lf 1876069)) (node (lf 3391845) (lf 7231916385199915925512) (lf 3391845) (lf 3391845))) (node (node (lf 981871590588432522) (lf 7527091320773662916632) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 48933166964745) (lf 1117019159478976556) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826438324303) (lf 9371900864724097204300) (lf 69826438324303) (lf 69826438324303)) (node (lf 981868290979348504) (lf 7305649320498383061004) (lf 981868290979348504) (lf 981868290979348504)))) (node (node (node (lf 10000343173) (lf 139646432870411) (lf 6272586621870053474326) (lf 10000343173)) (node (lf 15503646887) (lf 9372062965723380514840) (lf 15503646887) (lf 15503646887)) (node (lf 1080978823360118928) (lf 1053967664244621364) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3252619) (lf 1117019159478976598) (lf 3252619) (lf 3252619))) (node (node (lf 1302663) (lf 1117004865827602443) (lf 7305793448880598712356) (lf 1302663)) (node (lf 1974449) (lf 1008918473160097820) (lf 1974449) (lf 1974449)) (node (lf 120410617757850) (lf 8412724203990356328502) (lf 120410617757850) (lf 120410617757850)) (node (lf 3522869) (lf 6051198663690790535176) (lf 3522869) (lf 3522869))) (node (node (lf 84023517546408279848181766) (lf 1144046255204073483) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 5033746499) (lf 954863182198259756) (lf 5033746499) (lf 5033746499)) (node (lf 16040911075) (lf 1008922871206674504) (lf 16040911075) (lf 16040911075)) (node (lf 3342703) (lf 7674755336560062316552) (lf 3342703) (lf 3342703))) (node (node (lf 4228128799) (lf 1026904284635545624) (lf 4228128799) (lf 4228128799)) (node (lf 120410416455883) (lf 1144014369366392884) (lf 120410416455883) (lf 120410416455883)) (node (lf 9372026984762366017742) (lf 8855446073854818779212) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 100064618266652) (lf 7231979437793722482700) (lf 100064618266652) (lf 100064618266652)))) (node (node (node (lf 1630343) (lf 1008906378532012043) (lf 7305676347593705472022) (lf 1630343)) (node (lf 58827831877675) (lf 4832264220) (lf 58827831877675) (lf 58827831877675)) (node (lf 119311307530437) (lf 100061329965110) (lf 119311307530437) (lf 119311307530437)) (node (lf 3211535) (lf 9150612001129799385178) (lf 3211535) (lf 3211535))) (node (node (lf 5436219409) (lf 1117009265149542484) (lf 7969876236634862157862) (lf 5436219409)) (node (lf 34638307581975) (lf 119852807929884) (lf 34638307581975) (lf 34638307581975)) (node (lf 17114603679) (lf 9371999931821271629878) (lf 17114603679) (lf 17114603679)) (node (lf 3162439) (lf 6493929528659879837704) (lf 3162439) (lf 3162439))) (node (node (lf 48929945346057) (lf 1116976278524887064) (lf 48929945346057) (lf 48929945346057)) (node (lf 55531042086981) (lf 139646433034284) (lf 55531042086981) (lf 55531042086981)) (node (lf 16711999717) (lf 1026940568519524424) (lf 16711999717) (lf 16711999717)) (node (lf 3473785) (lf 7969660049559096819724) (lf 3473785) (lf 3473785))) (node (node (lf 87046200935750735069642768) (lf 8043699234030272217112) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 44535388872717) (lf 123151745351732) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507124760752) (lf 1008922871206690900) (lf 132507124760752) (lf 132507124760752)) (node (lf 128652189450268) (lf 7674521155976508391444) (lf 128652189450268) (lf 128652189450268))))) (node (node (node (node (lf 286739) (lf 131950724382764) (lf 7969714097152671875092) (lf 286739)) (node (lf 15235063971) (lf 1053925882802651160) (lf 15235063971) (lf 15235063971)) (node (lf 16040730831) (lf 1026937269984591924) (lf 16040730831) (lf 16040730831)) (node (lf 8523800631) (lf 8855464092651374805076) (lf 8523800631) (lf 8523800631))) (node (node (lf 1663115) (lf 131948912001035) (lf 6125039693076896153626) (lf 1663115)) (node (lf 7449485359) (lf 1035927976698888220) (lf 7449485359) (lf 7449485359)) (node (lf 53332287348809) (lf 8412634131997808754742) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293473) (lf 9372026976508780085344) (lf 3293473) (lf 3293473))) (node (node (lf 10403111059) (lf 1026943869671735392) (lf 7969885249331675054128) (lf 10403111059)) (node (lf 34638576050203) (lf 1144037459110920220) (lf 34638576050203) (lf 34638576050203)) (node (lf 6778806339) (lf 136347495612474) (lf 6778806339) (lf 6778806339)) (node (lf 3359063) (lf 7305649318299359805448) (lf 3359063) (lf 3359063))) (node (node (lf 720660063086346376) (lf 954846689523826712) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 98531217785703672605851654) (lf 1008926169741606956) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130857656139978) (lf 1117021358502264904) (lf 130857656139978) (lf 130857656139978)) (node (lf 819738698689216523) (lf 7305604284502109274124) (lf 819738698689216523) (lf 819738698689216523)))) (node (node (node (lf 1597587) (lf 123154362794036) (lf 7305793440084505690132) (lf 1597587)) (node (lf 15369281669) (lf 8855464059666025971736) (lf 15369281669) (lf 15369281669)) (node (lf 101553901283135817486237712) (lf 1035947767908483124) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 210015244697710) (lf 1144034160575987798) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 385055) (lf 126452897726536) (lf 8781415878990712094752) (lf 385055)) (node (lf 8781505959783715651750) (lf 5771952156) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 136904298930329) (lf 1008906378532274230) (lf 136904298930329) (lf 136904298930329)) (node (lf 3440941) (lf 9372063010803357253738) (lf 3440941) (lf 3440941))) (node (node (lf 954846693886673028) (lf 1117018061242564708) (lf 8781623065464292442182) (lf 954846693886673028)) (node (lf 17114325167) (lf 4832264236) (lf 17114325167) (lf 17114325167)) (node (lf 1603336999258325028) (lf 954875276826345544) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3539301) (lf 7231979435594699227144) (lf 3539301) (lf 3539301))) (node (node (lf 18143888236565) (lf 8264961083723387158552) (lf 18143888236565) (lf 18143888236565)) (node (lf 48933703852041) (lf 100059450884148) (lf 48933703852041) (lf 48933703852041)) (node (lf 140203907735787) (lf 1053954470104973388) (lf 140203907735787) (lf 140203907735787)) (node (lf 1026904287253135384) (lf 6272640659568023879692) (lf 1026904287253135384) (lf 1026904287253135384)))) (node (node (node (lf 11074117765) (lf 100060390408199) (lf 7305631311597431685142) (lf 11074117765)) (node (lf 11879637157) (lf 112155286667292) (lf 11879637157) (lf 11879637157)) (node (lf 5839167571) (lf 1053968763756265524) (lf 5839167571) (lf 5839167571)) (node (lf 3178761) (lf 1144042956669141078) (lf 3178761) (lf 3178761))) (node (node (lf 1695903) (lf 981901273039798283) (lf 8781541981979301953572) (lf 1695903)) (node (lf 3959857203) (lf 1080976068271767580) (lf 3959857203) (lf 3959857203)) (node (lf 745501) (lf 9150593966940080570422) (lf 745501) (lf 745501)) (node (lf 3277113) (lf 7010429355525432049672) (lf 3277113) (lf 3277113))) (node (node (lf 6715326495144419672198) (lf 819738698689249304) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 15235326147) (lf 1053942375476805676) (lf 15235326147) (lf 15235326147)) (node (lf 16040911015) (lf 1080980466318344264) (lf 16040911015) (lf 16040911015)) (node (lf 3457393) (lf 5534689831825006821388) (lf 3457393) (lf 3457393))) (node (node (lf 10805829787) (lf 918817891968155672) (lf 10805829787) (lf 10805829787)) (node (lf 129207314784459) (lf 5771837492) (lf 129207314784459) (lf 129207314784459)) (node (lf 9372026984762097385646) (lf 8855464088253328293964) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 9060286492) (lf 7969885229540465754124) (lf 9060286492) (lf 9060286492)))) (node (node (node (lf 79791760533807327459983364) (lf 1035927976698888199) (lf 7305766419586253045782) (lf 79791760533807327459983364)) (node (lf 129204361715875) (lf 119852807651356) (lf 129204361715875) (lf 129204361715875)) (node (lf 118761551708356) (lf 1116992771199549494) (lf 118761551708356) (lf 118761551708356)) (node (lf 3326223) (lf 9150639022727563657306) (lf 3326223) (lf 3326223))) (node (node (lf 14026940557) (lf 119856096297046) (lf 8781587019075087368230) (lf 14026940557)) (node (lf 105015642742935) (lf 128649974693916) (lf 105015642742935) (lf 105015642742935)) (node (lf 123159933730974) (lf 116553870278714) (lf 123159933730974) (lf 123159933730974)) (node (lf 3342663) (lf 7453160220494521352200) (lf 3342663) (lf 3342663))) (node (node (lf 1677893641) (lf 83567715909656) (lf 1677893641) (lf 1677893641)) (node (lf 125908377182403) (lf 1035940071326973996) (lf 125908377182403) (lf 125908377182403)) (node (lf 2040039) (lf 1144034160575987784) (lf 2040039) (lf 2040039)) (node (lf 3416479) (lf 6051207673089068548108) (lf 3416479) (lf 3416479))) (node (node (lf 10625756950164750401552) (lf 8633995044390051610648) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 112713566560397) (lf 131948912115764) (lf 112713566560397) (lf 112713566560397)) (node (lf 811059) (lf 1117009263874195540) (lf 811059) (lf 811059)) (node (lf 136347495137291) (lf 6125012668180596998164) (lf 136347495137291) (lf 136347495137291))))) (node (node (node (node (lf 1106053) (lf 100064618266676) (lf 6493992585651732906004) (lf 1106053)) (node (lf 12013887651) (lf 8265123213309972791320) (lf 12013887651) (lf 12013887651)) (node (lf 1695943) (lf 1117009263874179124) (lf 1695943) (lf 1695943)) (node (lf 17114800375) (lf 8855473099850629562452) (lf 17114800375) (lf 17114800375))) (node (node (lf 81000833945388945089052676) (lf 139647305891898) (lf 7305631313796454940698) (lf 81000833945388945089052676)) (node (lf 4228243495) (lf 1144014369366392860) (lf 4228243495) (lf 4228243495)) (node (lf 66526426882073) (lf 9150503894947532996662) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162407) (lf 9150621013826612281444) (lf 3162407) (lf 3162407))) (node (node (lf 14161240211) (lf 1053965465221333003) (lf 7674737351848366751806) (lf 14161240211)) (node (lf 11584834533905444192282) (lf 1117018059967332380) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15369789635) (lf 1026943867054456890) (lf 15369789635) (lf 15369789635)) (node (lf 3391835) (lf 7010510420318724866056) (lf 3391835) (lf 3391835))) (node (node (lf 972865490711117960) (lf 1026904284635496472) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 126457193447558) (lf 1053965465221333036) (lf 126457193447558) (lf 126457193447558)) (node (lf 1071985919098699946) (lf 1144050653250650184) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 83572212432920) (lf 6051252709085342334988) (lf 83572212432920) (lf 83572212432920)))) (node (node (node (lf 1409359877) (lf 128651921014836) (lf 7674737328758622568468) (lf 1409359877)) (node (lf 10846928735012479320070) (lf 8855473066865280729112) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 132505178595533) (lf 1144034160575987764) (lf 132505178595533) (lf 132505178595533)) (node (lf 140204310388927) (lf 1117015860944044118) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1187979) (lf 131950455947336) (lf 8781541979780278698016) (lf 1187979)) (node (lf 1369121227842879504) (lf 126450682888220) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 136354476007576) (lf 1116992771199778870) (lf 136354476007576) (lf 136354476007576)) (node (lf 3211569) (lf 6272523563778688778248) (lf 3211569) (lf 3211569))) (node (node (lf 116558434312324) (lf 1080990363466727526) (lf 116558434312324) (lf 116558434312324)) (node (lf 1144019320927797406) (lf 119852807651372) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15369543845) (lf 1026932871938015304) (lf 15369543845) (lf 15369543845)) (node (lf 3457383) (lf 7305793433487435923464) (lf 3457383) (lf 3457383))) (node (node (lf 1946378261) (lf 8855256894083166552088) (lf 1946378261) (lf 1946378261)) (node (lf 1663051) (lf 100061329932340) (lf 1663051) (lf 1663051)) (node (lf 140203907735759) (lf 8412697194487219961932) (lf 140203907735759) (lf 140203907735759)) (node (lf 1116976279800709144) (lf 8781397853597086302220) (lf 1116976279800709144) (lf 1116976279800709144)))) (node (node (node (lf 13221798021) (lf 954863185621057590) (lf 6493992586751244533782) (lf 13221798021)) (node (lf 1368201) (lf 125351036813340) (lf 1368201) (lf 1368201)) (node (lf 14698586323) (lf 1080992560946430004) (lf 14698586323) (lf 14698586323)) (node (lf 3293449) (lf 8412724223781565628506) (lf 3293449) (lf 3293449))) (node (node (lf 1140957193) (lf 1026937272601968724) (lf 7674611237864660615206) (lf 1140957193)) (node (lf 100067571941522) (lf 981901273039798300) (lf 100067571941522) (lf 100067571941522)) (node (lf 696397) (lf 9150611981338590085174) (lf 696397) (lf 696397)) (node (lf 3473723) (lf 7674512142180183867400) (lf 3473723) (lf 3473723))) (node (node (lf 819742003734659206) (lf 954846689523630104) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 14161633475) (lf 136347495383084) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526567) (lf 123151745466440) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424627) (lf 6124985642184786214924) (lf 3424627) (lf 3424627))) (node (node (lf 10671579287) (lf 1008889885857742872) (lf 10671579287) (lf 10671579287)) (node (lf 8634004080183119200394) (lf 126450682773556) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 202317723713616) (lf 9150621000632472748108) (lf 202317723713616) (lf 202317723713616)) (node (lf 9328836636) (lf 5903633724897170210836) (lf 9328836636) (lf 9328836636)))) (node (node (node (lf 9731907717) (lf 1053942377691824182) (lf 7305793441184017317910) (lf 9731907717)) (node (lf 128654337392778) (lf 128649974415388) (lf 128654337392778) (lf 128654337392778)) (node (lf 118761551593620) (lf 100061330079798) (lf 118761551593620) (lf 118761551593620)) (node (lf 3211543) (lf 8634103170363527299168) (lf 3211543) (lf 3211543))) (node (node (lf 11879587985) (lf 128649974693899) (lf 8781505956480817807402) (lf 11879587985)) (node (lf 855784546461073558) (lf 1008926169741606940) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 139652608147614) (lf 1008918473160097850) (lf 139652608147614) (lf 139652608147614)) (node (lf 3490121) (lf 6493947543058389352456) (lf 3490121) (lf 3490121))) (node (node (lf 5972959257) (lf 981868287690637336) (lf 5972959257) (lf 5972959257)) (node (lf 125908377182341) (lf 981901273039798316) (lf 125908377182341) (lf 125908377182341)) (node (lf 2040049) (lf 1080987063388209224) (lf 2040049) (lf 2040049)) (node (lf 3441023) (lf 7305586270103599759372) (lf 3441023) (lf 3441023))) (node (node (lf 10805780625) (lf 954846689658306584) (lf 10805780625) (lf 10805780625)) (node (lf 112713499443340) (lf 112155958018100) (lf 112713499443340) (lf 112713499443340)) (node (lf 2023603) (lf 8486484175180238897236) (lf 2023603) (lf 2023603)) (node (lf 9328558124) (lf 7231817312605183361044) (lf 9328558124) (lf 9328558124)))))) (node (node (node (node (node (lf 155653) (lf 9328836652) (lf 6051252713483388846100) (lf 155653)) (node (lf 1335331) (lf 8634031073187070640152) (lf 1335331) (lf 1335331)) (node (lf 7449747535) (lf 1053954470104891444) (lf 7449747535) (lf 7449747535)) (node (lf 2023543) (lf 8486511196778003169364) (lf 2023543) (lf 2023543))) (node (node (lf 106507) (lf 9328721978) (lf 7674737329858134196246) (lf 106507)) (node (lf 1351106279510458404) (lf 100060390408220) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 103367511405016791359471638) (lf 1080963973643829302) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3244315) (lf 8855473106447699329120) (lf 3244315) (lf 3244315))) (node (node (lf 1543675923) (lf 1035947767908483083) (lf 7674737340853250474026) (lf 1543675923)) (node (lf 3691421721) (lf 1117012562409111580) (lf 3691421721) (lf 3691421721)) (node (lf 15101272225) (lf 1008922871206674490) (lf 15101272225) (lf 15101272225)) (node (lf 3178833) (lf 7231844327605877866504) (lf 3178833) (lf 3178833))) (node (node (lf 88520954929289) (lf 1080947480969183256) (lf 88520954929289) (lf 88520954929289)) (node (lf 8412670172895966150788) (lf 1080980466318344236) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1630363545429098538) (lf 1117018059967332424) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 83571943637016) (lf 5903651734897633214476) (lf 83571943637016) (lf 83571943637016)))) (node (node (node (lf 1204359) (lf 4832264203) (lf 7305658332095684329492) (lf 1204359)) (node (lf 55528894275619) (lf 8412724187497681911832) (lf 55528894275619) (lf 55528894275619)) (node (lf 62128917192783) (lf 126450683002932) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577781943) (lf 9371999948313946046548) (lf 16577781943) (lf 16577781943))) (node (node (lf 918813498284261508) (lf 116557561364552) (lf 7453232287984164061210) (lf 918813498284261508)) (node (lf 16040468655) (lf 123151745237020) (lf 16040468655) (lf 16040468655)) (node (lf 66526426865689) (lf 8412670160794827784246) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326247) (lf 9372026978707803340900) (lf 3326247) (lf 3326247))) (node (node (lf 46732801155093) (lf 1144037459110920203) (lf 8781541999571487998020) (lf 46732801155093)) (node (lf 11732412989545260630046) (lf 1144040757645852700) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15772442819) (lf 1117018059967332410) (lf 15772442819) (lf 15772442819)) (node (lf 3490145) (lf 6494019600652427411464) (lf 3490145) (lf 3490145))) (node (node (lf 85232590831888008332066826) (lf 1143997876691959832) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 40136939708425) (lf 1117018059967332396) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856897071) (lf 8634031101774372962380) (lf 62129856897071) (lf 62129856897071)) (node (lf 83571944112152) (lf 7674566187574735667212) (lf 83571944112152) (lf 83571944112152)))) (node (node (node (lf 4630618117) (lf 136347495333899) (lf 5903651740395191353366) (lf 4630618117)) (node (lf 11745419427) (lf 9371999915328597213208) (lf 11745419427) (lf 11745419427)) (node (lf 132506252353681) (lf 1117015860944044084) (lf 132506252353681) (lf 132506252353681)) (node (lf 3187075) (lf 1117018059967332438) (lf 3187075) (lf 3187075))) (node (node (lf 1302667) (lf 1026932874555457612) (lf 7305703376888051138596) (lf 1302667)) (node (lf 16174686383) (lf 954875276826345500) (lf 16174686383) (lf 16174686383)) (node (lf 14698569931) (lf 8855419040162426601526) (lf 14698569931) (lf 14698569931)) (node (lf 3391797) (lf 5534689829625983565832) (lf 3391797) (lf 3391797))) (node (node (lf 84022336846697872777953286) (lf 1144042956669141003) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12752126112) (lf 136347495333932) (lf 12752126112) (lf 12752126112)) (node (lf 13208400242012121219110) (lf 1144026463994478664) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3539307) (lf 7674737322161552801800) (lf 3539307) (lf 3539307))) (node (node (lf 1302559) (lf 83568655548440) (lf 1302559) (lf 1302559)) (node (lf 99740291233317385855918090) (lf 1053942375476805684) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 140203773485263) (lf 8412724216084984234060) (lf 140203773485263) (lf 140203773485263)) (node (lf 9060122652) (lf 7305703363693911605260) (lf 9060122652) (lf 9060122652)))) (node (node (node (lf 1122439) (lf 981884780365135883) (lf 8781397859094644441110) (lf 1122439)) (node (lf 1400875) (lf 139646432804892) (lf 1400875) (lf 1400875)) (node (lf 1744981) (lf 1144050653250650164) (lf 1744981) (lf 1744981)) (node (lf 3260685) (lf 9371954915616207143002) (lf 3260685) (lf 3260685))) (node (node (lf 5435957257) (lf 1080980468130512980) (lf 8781505954281794551846) (lf 5435957257)) (node (lf 4228309031) (lf 1080980466318344220) (lf 4228309031) (lf 4228309031)) (node (lf 17114603739) (lf 9371981917422762115126) (lf 17114603739) (lf 17114603739)) (node (lf 3350935) (lf 6051207670890045292552) (lf 3350935) (lf 3350935))) (node (node (lf 2214797335) (lf 1035911484024258584) (lf 2214797335) (lf 2214797335)) (node (lf 46734412161093) (lf 126450682888236) (lf 46734412161093) (lf 46734412161093)) (node (lf 135805189808295) (lf 136347495612488) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408249) (lf 7305577262904345001996) (lf 3408249) (lf 3408249))) (node (node (lf 1564831) (lf 1143997876692123672) (lf 1564831) (lf 1564831)) (node (lf 5436448843) (lf 116553870278708) (lf 5436448843) (lf 5436448843)) (node (lf 16175194289) (lf 9372026965513663807564) (lf 16175194289) (lf 16175194289)) (node (lf 125353654517788) (lf 7231799298206673846292) (lf 125353654517788) (lf 125353654517788))))) (node (node (node (node (lf 155659) (lf 126450682658827) (lf 7305631310497920057364) (lf 155659)) (node (lf 11208532131) (lf 981868287690981400) (lf 11208532131) (lf 11208532131)) (node (lf 14027448523) (lf 116554004594740) (lf 14027448523) (lf 14027448523)) (node (lf 8121147447) (lf 9371954912317672259668) (lf 8121147447) (lf 8121147447))) (node (node (lf 1155211) (lf 126450682773515) (lf 8781587010278994346006) (lf 1155211)) (node (lf 3288719403) (lf 981884780365135900) (lf 3288719403) (lf 3288719403)) (node (lf 48934106603593) (lf 918834385313693750) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211553) (lf 9150639026026098540640) (lf 3211553) (lf 3211553))) (node (node (lf 10403094675) (lf 1117012563684425818) (lf 7674728336952530599984) (lf 10403094675)) (node (lf 171527438237720) (lf 1053965465221333020) (lf 171527438237720) (lf 171527438237720)) (node (lf 1859683) (lf 1144030862041055290) (lf 1859683) (lf 1859683)) (node (lf 3375445) (lf 6272631650169745866760) (lf 3375445) (lf 3375445))) (node (node (lf 119307817394325) (lf 83566776451096) (lf 119307817394325) (lf 119307817394325)) (node (lf 56630687899719) (lf 131948912230444) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407411962027) (lf 1117019159478976584) (lf 131407411962027) (lf 131407411962027)) (node (lf 83571943833624) (lf 6493947545257412608012) (lf 83571943833624) (lf 83571943833624)))) (node (node (node (lf 1335435) (lf 116557561364532) (lf 7969759133148945661972) (lf 1335435)) (node (lf 10773132750418740527108) (lf 9371954879332323426328) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 62128917192777) (lf 139646433148980) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712130777) (lf 1008926169741606998) (lf 16712130777) (lf 16712130777))) (node (node (lf 385041) (lf 123154631229512) (lf 8781541976481743814682) (lf 385041)) (node (lf 12819226791) (lf 139646432919580) (lf 12819226791) (lf 12819226791)) (node (lf 136904298930389) (lf 9150539923744552026166) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260715) (lf 9150666050922397696102) (lf 3260715) (lf 3260715))) (node (node (lf 117108257235091) (lf 1080989263955099748) (lf 7674755370644922777670) (lf 117108257235091)) (node (lf 12819292335) (lf 1117024657037197340) (lf 12819292335) (lf 12819292335)) (node (lf 195719848542276) (lf 1117024657037197370) (lf 195719848542276) (lf 195719848542276)) (node (lf 3424613) (lf 7305703361494888349704) (lf 3424613) (lf 3424613))) (node (node (lf 119857371897994) (lf 7822239225953552613400) (lf 119857371897994) (lf 119857371897994)) (node (lf 48933703852101) (lf 1144040757645852716) (lf 48933703852101) (lf 48933703852101)) (node (lf 110620845065368920025317422) (lf 981896874993303628) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 1008889888475185176) (lf 7453223273088327909388) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 11074084997) (lf 139647305891892) (lf 6493947550754970746902) (lf 11074084997)) (node (lf 127005875298467) (lf 3490021404) (lf 127005875298467) (lf 127005875298467)) (node (lf 1080987069898670224) (lf 1080989262411497524) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3318163) (lf 1144040757645852758) (lf 3318163) (lf 3318163))) (node (node (lf 1433735) (lf 1117004867103031372) (lf 7969876235535350530084) (lf 1433735)) (node (lf 16174686353) (lf 1026932871938015260) (lf 16174686353) (lf 16174686353)) (node (lf 794715) (lf 8486511180285328752694) (lf 794715) (lf 794715)) (node (lf 3178809) (lf 6124985639985762959368) (lf 3178809) (lf 3178809))) (node (node (lf 84023517546408279781031942) (lf 1144050654123114616) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 13356277955) (lf 100061329932332) (lf 13356277955) (lf 13356277955)) (node (lf 15504007367) (lf 1026937269984591944) (lf 15504007367) (lf 15504007367)) (node (lf 3375473) (lf 7969930263337716285448) (lf 3375473) (lf 3375473))) (node (node (lf 2080595991) (lf 1053925882802421784) (lf 2080595991) (lf 2080595991)) (node (lf 129206509478091) (lf 4832313396) (lf 129206509478091) (lf 129206509478091)) (node (lf 9372026984762366017710) (lf 9150593979034708475980) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 100064886702108) (lf 7674728317161321299980) (lf 100064886702108) (lf 100064886702108)))) (node (node (node (lf 1122313) (lf 1008906381418037302) (lf 7305703369191469744150) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 112155286732828) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119311307530389) (lf 1008906378532044854) (lf 119311307530389) (lf 119311307530389)) (node (lf 3244303) (lf 9371972930014716657754) (lf 3244303) (lf 3244303))) (node (node (lf 9731940489) (lf 1144030862645379156) (lf 7674737338654227218470) (lf 9731940489)) (node (lf 105015642841255) (lf 123151745466396) (lf 105015642841255) (lf 105015642841255)) (node (lf 17114554575) (lf 9150666024534118629430) (lf 17114554575) (lf 17114554575)) (node (lf 3211591) (lf 7010438362724686807048) (lf 3211591) (lf 3211591))) (node (node (lf 5972893719) (lf 1143997876691763224) (lf 5972893719) (lf 5972893719)) (node (lf 97926090784102505085681668) (lf 954875276826345516) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892581) (lf 1035947767908483144) (lf 1892581) (lf 1892581)) (node (lf 3506553) (lf 8781316788803793485836) (lf 3506553) (lf 3506553))) (node (node (lf 10625756950164884652056) (lf 8265060162915189489688) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 5167947789) (lf 125351037042740) (lf 5167947789) (lf 5167947789)) (node (lf 974947) (lf 1026937269984608340) (lf 974947) (lf 974947)) (node (lf 131950724382748) (lf 7969669061156398088212) (lf 131950724382748) (lf 131950724382748))))) (node (node (node (node (lf 548883) (lf 136347495268363) (lf 8781370836397368541204) (lf 548883)) (node (lf 11476983971) (lf 1080947480969527320) (lf 11476983971) (lf 11476983971)) (node (lf 13893198023) (lf 1035944469373550644) (lf 13893198023) (lf 13893198023)) (node (lf 7986798679) (lf 9150611997831264501844) (lf 7986798679) (lf 7986798679))) (node (node (lf 1155085) (lf 131950724382778) (lf 6272613645666841002010) (lf 1155085)) (node (lf 3154468903) (lf 1053942375476805660) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769431) (lf 8486421108292781178934) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326241) (lf 9372063005305799114848) (lf 3326241) (lf 3326241))) (node (node (lf 12013723795) (lf 1035951068658057312) (lf 7305793463174249873470) (lf 12013723795)) (node (lf 1414164371814629418) (lf 1035953265466703900) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 7181492323) (lf 139646433148986) (lf 7181492323) (lf 7181492323)) (node (lf 3408215) (lf 7674584199774221926408) (lf 3408215) (lf 3408215))) (node (node (lf 972865490711134356) (lf 83568655499288) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 98531217821735768159698950) (lf 1035947767908483116) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130857656139946) (lf 1144042956669141064) (lf 130857656139946) (lf 130857656139946)) (node (lf 819738704393715736) (lf 7674539165976971395084) (lf 819738704393715736) (lf 819738704393715736)))) (node (node (node (lf 1597603) (lf 125351036878859) (lf 7674728321559367811092) (lf 1597603)) (node (lf 125355399856260) (lf 9150611964845915668504) (lf 125355399856260) (lf 125355399856260)) (node (lf 101553901350691461298487312) (lf 1053962166686400564) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1720444884563640382) (lf 1026943867054456918) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 647199) (lf 126450682888203) (lf 7305703374689027883040) (lf 647199)) (node (lf 1450033) (lf 119852807815196) (lf 1450033) (lf 1450033)) (node (lf 136354476007636) (lf 1026920777310191670) (lf 136354476007636) (lf 136354476007636)) (node (lf 3457325) (lf 9372063014101892137072) (lf 3457325) (lf 3457325))) (node (node (lf 116558434312338) (lf 1144039658134208523) (lf 8781623070961850581072) (lf 116558434312338)) (node (lf 17114325151) (lf 112155286732844) (lf 17114325151) (lf 17114325151)) (node (lf 195719848296484) (lf 112155958018120) (lf 195719848296484) (lf 195719848296484)) (node (lf 3359079) (lf 7305766411889671651336) (lf 3359079) (lf 3359079))) (node (node (lf 18143888236557) (lf 8412535036313332006936) (lf 18143888236557) (lf 18143888236557)) (node (lf 12101460473106039095364) (lf 100060390408244) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 132507192090831) (lf 1080976068271849548) (lf 132507192090831) (lf 132507192090831)) (node (lf 1035911486239457304) (lf 6494001588452941152268) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 13221601413) (lf 100064618414134) (lf 7674566193072293806102) (lf 13221601413)) (node (lf 1368229) (lf 116553870049308) (lf 1368229) (lf 1368229)) (node (lf 6107603027) (lf 1080990361923141684) (lf 6107603027) (lf 6107603027)) (node (lf 3211529) (lf 1117024657037197398) (lf 3211529) (lf 3211529))) (node (node (lf 1695919) (lf 981901276328181844) (lf 7969930278730879074340) (lf 1695919)) (node (lf 3959873587) (lf 1117004865827602460) (lf 3959873587) (lf 3959873587)) (node (lf 794709) (lf 9371954895824997842998) (lf 794709) (lf 794709)) (node (lf 3359035) (lf 7231790284410349322248) (lf 3359035) (lf 3359035))) (node (node (lf 711652314142883974) (lf 83566776254488) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 13624729795) (lf 1080963973643681836) (lf 13624729795) (lf 13624729795)) (node (lf 16577781959) (lf 1117009263874179144) (lf 16577781959) (lf 16577781959)) (node (lf 3482023) (lf 5682263784414951669772) (lf 3482023) (lf 3482023))) (node (node (lf 10805829783) (lf 954846689523990552) (lf 10805829783) (lf 10805829783)) (node (lf 129207314800843) (lf 119852807700532) (lf 129207314800843) (lf 129207314800843)) (node (lf 9372022478413690945710) (lf 9150611993433217990732) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 9328721948) (lf 8781541968785162420236) (lf 9328721948) (lf 9328721948)))) (node (node (node (lf 9740205138888510980100) (lf 1035927978913873974) (lf 7674701301061115166742) (lf 9740205138888510980100)) (node (lf 95668988559498) (lf 123151745187868) (lf 95668988559498) (lf 95668988559498)) (node (lf 118761551708308) (lf 1144014369366425654) (lf 118761551708308) (lf 118761551708308)) (node (lf 3195157) (lf 9150666044325327929434) (lf 3195157) (lf 3195157))) (node (node (lf 10805715081) (lf 123154362794070) (lf 7305703380186586021930) (lf 10805715081)) (node (lf 135802505322663) (lf 131948912230428) (lf 135802505322663) (lf 135802505322663)) (node (lf 139653010899102) (lf 5771952186) (lf 139653010899102) (lf 139653010899102)) (node (lf 3408201) (lf 7674521149379438624776) (lf 3408201) (lf 3408201))) (node (node (lf 5972893717) (lf 918817891967926296) (lf 5972893717) (lf 5972893717)) (node (lf 125908377247941) (lf 1080976068271767596) (lf 125908377247941) (lf 125908377247941)) (node (lf 16712081637) (lf 1026943867054456904) (lf 16712081637) (lf 16712081637)) (node (lf 3359103) (lf 6272568601973985820684) (lf 3359103) (lf 3359103))) (node (node (lf 10805829785) (lf 8855355973274968883224) (lf 10805829785) (lf 10805829785)) (node (lf 114362968260804) (lf 136347495497780) (lf 114362968260804) (lf 114362968260804)) (node (lf 1666396739890462770) (lf 1144030862041071700) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 136348770959388) (lf 6272586620770541846548) (lf 136348770959388) (lf 136348770959388))))) (node (node (node (node (lf 1138821) (lf 100059182432267) (lf 7010501419716539875348) (lf 1138821)) (node (lf 15235113123) (lf 8412697165899917639704) (lf 15235113123) (lf 15235113123)) (node (lf 16040714439) (lf 1144030862041055284) (lf 16040714439) (lf 16040714439)) (node (lf 16712130791) (lf 9150621005030519259220) (lf 16712130791) (lf 16712130791))) (node (node (lf 81000834017446539126980612) (lf 112155286896647) (lf 7674566195271317061658) (lf 81000834017446539126980612)) (node (lf 7449468967) (lf 4832313372) (lf 7449468967) (lf 7449468967)) (node (lf 53332287332425) (lf 9371864823832450269238) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211559) (lf 9371981942711529554020) (lf 3211559) (lf 3211559))) (node (node (lf 7748434236364146507923) (lf 1080987064931844192) (lf 7969885257028256448574) (lf 7748434236364146507923)) (node (lf 1564735) (lf 1144039658134208540) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 1035951066443415610) (lf 15369789603) (lf 15369789603)) (node (lf 3539291) (lf 7231871349203642138632) (lf 3539291) (lf 3539291))) (node (node (lf 1269787) (lf 1035911484024455192) (lf 1269787) (lf 1269787)) (node (lf 126457663250566) (lf 1080987063388209196) (lf 126457663250566) (lf 126457663250566)) (node (lf 1957999) (lf 8043735291414593568844) (lf 1957999) (lf 1957999)) (node (lf 918817891967762443) (lf 6272613637970259607564) (lf 918817891967762443) (lf 918817891967762443)))) (node (node (node (lf 2483101701) (lf 128652189450292) (lf 7969885233938512265236) (lf 2483101701)) (node (lf 10847144907794593103878) (lf 9150620972045170425880) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 132506252353743) (lf 1026943867054456884) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114783935) (lf 1144037459110920278) (lf 17114783935) (lf 17114783935))) (node (node (lf 1187975) (lf 139647037456456) (lf 7674593222366639472676) (lf 1187975)) (node (lf 1369155862660497452) (lf 128649974579228) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1117015867454554264) (lf 1144014369366655030) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3244337) (lf 6493884492663606050824) (lf 3244337) (lf 3244337))) (node (node (lf 1237015) (lf 1117019159478976523) (lf 1237015) (lf 1237015)) (node (lf 1564849) (lf 123151745187884) (lf 1564849) (lf 1564849)) (node (lf 125909249589412) (lf 1035940071326974024) (lf 125909249589412) (lf 125909249589412)) (node (lf 3359083) (lf 7453367386077380771848) (lf 3359083) (lf 3359083))) (node (node (lf 18143888187405) (lf 9150404799263056248856) (lf 18143888187405) (lf 18143888187405)) (node (lf 50033081294923) (lf 981884780365135924) (lf 50033081294923) (lf 50033081294923)) (node (lf 140203907735727) (lf 8486484170782192386124) (lf 140203907735727) (lf 140203907735727)) (node (lf 1143997877296545816) (lf 7010528436916257636364) (lf 1143997877296545816) (lf 1143997877296545816)))) (node (node (node (lf 73735) (lf 954863182198259723) (lf 7969732112650693017622) (lf 73735)) (node (lf 1450149) (lf 126450682658844) (lf 1450149) (lf 1450149)) (node (lf 14295916739) (lf 1117021358502264884) (lf 14295916739) (lf 14295916739)) (node (lf 3326217) (lf 8486511200076538052698) (lf 3326217) (lf 3326217))) (node (node (lf 2214731789) (lf 1035944469373550603) (lf 7674638259462424887334) (lf 2214731789)) (node (lf 3557187621) (lf 1008922871206674460) (lf 3557187621) (lf 3557187621)) (node (lf 696349) (lf 9371972910223507357750) (lf 696349) (lf 696349)) (node (lf 3522875) (lf 7969660047360073564168) (lf 3522875) (lf 3522875))) (node (node (lf 1253401) (lf 83568655302680) (lf 1253401) (lf 1253401)) (node (lf 15235375299) (lf 112155286896684) (lf 15235375299) (lf 15235375299)) (node (lf 127008828350631) (lf 125351037157448) (lf 127008828350631) (lf 127008828350631)) (node (lf 3473779) (lf 6272559594774731063308) (lf 3473779) (lf 3473779))) (node (node (lf 12819095707) (lf 1026904284635660312) (lf 12819095707) (lf 12819095707)) (node (lf 8634058124478226456714) (lf 131948912001076) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 202317723713584) (lf 8855491109851092566092) (lf 202317723713584) (lf 202317723713584)) (node (lf 119852807454731) (lf 6124994653782087483412) (lf 119852807454731) (lf 119852807454731)))) (node (node (node (lf 10268778629) (lf 1080963975187660854) (lf 7453367393773962166294) (lf 10268778629)) (node (lf 26941055131685) (lf 131948911951900) (lf 26941055131685) (lf 26941055131685)) (node (lf 48934106587207) (lf 981884780365283382) (lf 48934106587207) (lf 48934106587207)) (node (lf 3227927) (lf 8855464099248444571744) (lf 3227927) (lf 3227927))) (node (node (lf 14027071633) (lf 128652189450326) (lf 7305793452179133595690) (lf 14027071633)) (node (lf 1107989974220161190) (lf 1026940568519524380) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1843297) (lf 1080976068271767610) (lf 1843297) (lf 1843297)) (node (lf 3162443) (lf 7674539163777948139528) (lf 3162443) (lf 3162443))) (node (node (lf 5972893705) (lf 1008889885857513496) (lf 5972893705) (lf 5972893705)) (node (lf 1026937276964839618) (lf 1008922871206674476) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 136355549855972) (lf 1117015860944044104) (lf 136355549855972) (lf 136355549855972)) (node (lf 3473791) (lf 7453160222693544607756) (lf 3473791) (lf 3473791))) (node (node (lf 123705863905425) (lf 8043735262827291246616) (lf 123705863905425) (lf 123705863905425)) (node (lf 114362968211596) (lf 981896874993221684) (lf 114362968211596) (lf 114362968211596)) (node (lf 1859795) (lf 8855419056655101018196) (lf 1859795) (lf 1859795)) (node (lf 100064886702124) (lf 7305604288900155785236) (lf 100064886702124) (lf 100064886702124)))))) (node (node (node (node (node (lf 286725) (lf 119856096297004) (lf 6272613642368306118676) (lf 286725)) (node (lf 2617548835) (lf 8855392002071987912728) (lf 2617548835) (lf 2617548835)) (node (lf 5302214727) (lf 1080976068271767604) (lf 5302214727) (lf 5302214727)) (node (lf 8523817079) (lf 8634085149367948017748) (lf 8523817079) (lf 8523817079))) (node (node (lf 221195) (lf 116557561364538) (lf 7969885235038023893014) (lf 221195)) (node (lf 1351104630041640972) (lf 918834384642424860) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12618104419007622332438) (lf 1116992771199664182) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3277083) (lf 9150621011627589025888) (lf 3277083) (lf 3277083))) (node (node (lf 1812111379) (lf 1053962168901124186) (lf 7969885246033140170794) (lf 1812111379)) (node (lf 8120623157) (lf 1144034160575987740) (lf 8120623157) (lf 8120623157)) (node (lf 15101206689) (lf 1035944469373550650) (lf 15101206689) (lf 15101206689)) (node (lf 3211601) (lf 7305631303900850290696) (lf 3211601) (lf 3211601))) (node (node (lf 119307817394327) (lf 1116976278525018136) (lf 119307817394327) (lf 119307817394327)) (node (lf 1026937276964839556) (lf 1117009263874179116) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1630363545428901930) (lf 1144039658134208584) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 83564762955787) (lf 6051225687487578062860) (lf 83564762955787) (lf 83564762955787)))) (node (node (node (lf 1335431) (lf 9328721972) (lf 7969741118750436147220) (lf 1335431)) (node (lf 55528894341157) (lf 8486511163792654336024) (lf 55528894341157) (lf 55528894341157)) (node (lf 53331750395977) (lf 128649974693940) (lf 53331750395977) (lf 53331750395977)) (node (lf 1144050661371723958) (lf 9150666041026793046100) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 112159850864778) (lf 9060401224) (lf 7231916395095520575514) (lf 112159850864778)) (node (lf 11745452199) (lf 125351036928028) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769417) (lf 8486457137089800208438) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162411) (lf 9372063007504822370404) (lf 3162411) (lf 3162411))) (node (node (lf 46732801187861) (lf 1035953265466703883) (lf 7969930296323065118788) (lf 46732801187861)) (node (lf 11732696719070832476190) (lf 1080992560946429980) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15772442787) (lf 1080990361923141690) (lf 15772442787) (lf 15772442787)) (node (lf 3514795) (lf 7305676339897124077576) (lf 3514795) (lf 3514795))) (node (node (lf 85232590957989897410068490) (lf 819738698957897752) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 48933703852103) (lf 1053968763756265516) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826572574799) (lf 8855392030659290234956) (lf 69826572574799) (lf 69826572574799)) (node (lf 83572212547608) (lf 7969714092754625363980) (lf 83572212547608) (lf 83572212547608)))) (node (node (node (lf 2483200005) (lf 136348770959412) (lf 6051225692985136201750) (lf 2483200005)) (node (lf 12282290339) (lf 9150666008041444212760) (lf 12282290339) (lf 12282290339)) (node (lf 1080987069898670284) (lf 1144037459110920244) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3195139) (lf 1144039658134208598) (lf 3195139) (lf 3195139))) (node (node (lf 1433739) (lf 1035940071326973963) (lf 7674638258362913259556) (lf 1433739)) (node (lf 16174686383) (lf 112155958018076) (lf 16174686383) (lf 16174686383)) (node (lf 14698569883) (lf 9150566945342316298294) (lf 14698569883) (lf 14698569883)) (node (lf 3424565) (lf 5682263782215928414216) (lf 3424565) (lf 3424565))) (node (node (lf 84023517438318590189256710) (lf 1144042957541720170) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4765294659) (lf 139646432870444) (lf 4765294659) (lf 4765294659)) (node (lf 13208400238163494748198) (lf 116554004594760) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3285391) (lf 7969885227341442498568) (lf 3285391) (lf 3285391))) (node (node (lf 2214846491) (lf 981868287690752024) (lf 2214846491) (lf 2214846491)) (node (lf 99740291233317385788735498) (lf 1080963973643681844) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140203773485231) (lf 8486511192379956658252) (lf 140203773485231) (lf 140203773485231)) (node (lf 3489890315) (lf 7969786150348663422988) (lf 3489890315) (lf 3489890315)))) (node (node (node (lf 1237127) (lf 981884783653765174) (lf 6494019608349008805910) (lf 1237127)) (node (lf 25841543503907) (lf 100059182432284) (lf 25841543503907) (lf 25841543503907)) (node (lf 5704818709) (lf 918834384642457654) (lf 5704818709) (lf 5704818709)) (node (lf 3293453) (lf 8486529214475047567450) (lf 3293453) (lf 3293453))) (node (node (lf 3288604689) (lf 1117009264881107028) (lf 7305793449980110340134) (lf 3288604689)) (node (lf 4228309015) (lf 1117009263874179100) (lf 4228309015) (lf 4228309015)) (node (lf 15101288607) (lf 8855491097756464660534) (lf 15101288607) (lf 15101288607)) (node (lf 3547567) (lf 6124994647185017716744) (lf 3547567) (lf 3547567))) (node (node (lf 48930482233367) (lf 1053925882802176024) (lf 48930482233367) (lf 48930482233367)) (node (lf 55530505183301) (lf 128649974579244) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870067985174806694) (lf 139646433149000) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424633) (lf 7453151215494289850380) (lf 3424633) (lf 3424633))) (node (node (lf 1318945) (lf 7822338305145354944536) (lf 1318945) (lf 1318945)) (node (lf 44535388921869) (lf 5771952180) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507191877809) (lf 9372062994310682837068) (lf 132507191877809) (lf 132507191877809)) (node (lf 126450682527755) (lf 7305586274501646270484) (lf 126450682527755) (lf 126450682527755))))) (node (node (node (node (lf 286731) (lf 126453166161964) (lf 7453205263087864905748) (lf 286731)) (node (lf 11476967587) (lf 1008889885857857560) (lf 11476967587) (lf 11476967587)) (node (lf 14027448519) (lf 981901273039798324) (lf 14027448519) (lf 14027448519)) (node (lf 8523800679) (lf 8486529211176512684116) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269899) (lf 126453166161978) (lf 8781623039076013375510) (lf 1269899)) (node (lf 3288719399) (lf 1008906378532012060) (lf 3288719399) (lf 3288719399)) (node (lf 66526426882133) (lf 8043699250522946633782) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244321) (lf 9371999954911015813216) (lf 3244321) (lf 3244321))) (node (node (lf 12013707411) (lf 1144034161448697946) (lf 7969876242132420296752) (lf 12013707411)) (node (lf 171531867439128) (lf 1080987063388209180) (lf 171531867439128) (lf 171531867439128)) (node (lf 6913040483) (lf 123151745466426) (lf 6913040483) (lf 6913040483)) (node (lf 3473749) (lf 6493992579054663139336) (lf 3473749) (lf 3473749))) (node (node (lf 119307280490633) (lf 83567715975192) (lf 119307280490633) (lf 119307280490633)) (node (lf 56630687883331) (lf 136347495612460) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407411765419) (lf 1144040757645852744) (lf 131407411765419) (lf 131407411765419)) (node (lf 83572212269080) (lf 7010456379322219577356) (lf 83572212269080) (lf 83572212269080)))) (node (node (node (lf 1597579) (lf 9328836660) (lf 7305703368091958116372) (lf 1597579)) (node (lf 10773348923200854310916) (lf 8486529178191163850776) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 62128917192721) (lf 1008926169741606964) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712122584) (lf 1026940568519524438) (lf 16712122584) (lf 16712122584))) (node (node (lf 647185) (lf 125353386082376) (lf 7305649331493499338784) (lf 647185)) (node (lf 16040452263) (lf 112155286896668) (lf 16040452263) (lf 16040452263)) (node (lf 123709622493337) (lf 9371900852629469298742) (lf 123709622493337) (lf 123709622493337)) (node (lf 3309867) (lf 9372063008604333998182) (lf 3309867) (lf 3309867))) (node (node (lf 117108257235077) (lf 1080989264223535204) (lf 7969930297422576746566) (lf 117108257235077)) (node (lf 12819292319) (lf 1144046255204073500) (lf 12819292319) (lf 12819292319)) (node (lf 195719848542244) (lf 1144046255204073530) (lf 195719848542244) (lf 195719848542244)) (node (lf 3457381) (lf 7453277314084833198088) (lf 3457381) (lf 3457381))) (node (node (lf 119857170497674) (lf 819738700836945944) (lf 119857170497674) (lf 119857170497674)) (node (lf 44535120437257) (lf 1117024657037197356) (lf 44535120437257) (lf 44535120437257)) (node (lf 110621361578709332299202606) (lf 1008918473160179788) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 1008889885857349643) (lf 7674584201973245181964) (lf 1008889885857349643) (lf 1008889885857349643)))) (node (node (node (lf 13221568645) (lf 100059450884107) (lf 7305604289999667413014) (lf 13221568645)) (node (lf 127005875364007) (lf 100059182366748) (lf 127005875364007) (lf 127005875364007)) (node (lf 1080987069898653840) (lf 1117018059967332404) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3350935) (lf 1080992560946430038) (lf 3350935) (lf 3350935))) (node (node (lf 1695879) (lf 1144026463994478603) (lf 7674737337554715590692) (lf 1695879)) (node (lf 16174686353) (lf 1035940071326973980) (lf 16174686353) (lf 16174686353)) (node (lf 745557) (lf 8634085132875273601078) (lf 745557) (lf 745557)) (node (lf 3211577) (lf 6272559592575707807752) (lf 3211577) (lf 3211577))) (node (node (lf 100615582834835) (lf 83565836730392) (lf 100615582834835) (lf 100615582834835)) (node (lf 13624713411) (lf 1008906378532012076) (lf 13624713411) (lf 13624713411)) (node (lf 16577847527) (lf 1035944469373550664) (lf 16577847527) (lf 16577847527)) (node (lf 3408241) (lf 8781587002582412951560) (lf 3408241) (lf 3408241))) (node (node (lf 4228112411) (lf 1116976278525132824) (lf 4228112411) (lf 4228112411)) (node (lf 120410282221763) (lf 112155286782004) (lf 120410282221763) (lf 120410282221763)) (node (lf 8855513644349823500462) (lf 9371954907919625748556) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3892543499) (lf 7969876222341210996748) (lf 3892543499) (lf 3892543499)))) (node (node (node (lf 40133852209157) (lf 1026920779659116598) (lf 7969786155846221561878) (lf 40133852209157)) (node (lf 90068884478223274941366282) (lf 116553870114844) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 117112149942421) (lf 1053942375476838454) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260687) (lf 9150621008329054142554) (lf 3260687) (lf 3260687))) (node (node (lf 10805715085) (lf 1144030862041055243) (lf 7969885243834116915238) (lf 10805715085)) (node (lf 105015642841239) (lf 125351037157404) (lf 105015642841239) (lf 105015642841239)) (node (lf 17114554527) (lf 9372026953419035902006) (lf 17114554527) (lf 17114554527)) (node (lf 3227975) (lf 7231799291609604079624) (lf 3227975) (lf 3227975))) (node (node (lf 18143619751945) (lf 83566373732376) (lf 18143619751945) (lf 18143619751945)) (node (lf 117111747289283) (lf 981896874993221676) (lf 117111747289283) (lf 117111747289283)) (node (lf 16712081639) (lf 1080983764853276744) (lf 16712081639) (lf 16712081639)) (node (lf 3187075) (lf 5682272791614206427148) (lf 3187075) (lf 3187075))) (node (node (lf 10625756950164884652048) (lf 8412634115505134338072) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 114912724082885) (lf 126450682888244) (lf 114912724082885) (lf 114912724082885)) (node (lf 974899) (lf 1053958868151484500) (lf 974899) (lf 974899)) (node (lf 136347495137287) (lf 8781325800401094754324) (lf 136347495137287) (lf 136347495137287))))) (node (node (node (node (lf 548899) (lf 136348770959404) (lf 6125057704176870785044) (lf 548899)) (node (lf 12013854883) (lf 1116976278525362200) (lf 12013854883) (lf 12013854883)) (node (lf 1695947) (lf 1053958868151468084) (lf 1695947) (lf 1695947)) (node (lf 7986798647) (lf 9371972926716181774420) (lf 7986798647) (lf 7986798647))) (node (node (lf 42334217805837) (lf 136347495383051) (lf 7010483408616565243930) (lf 42334217805837)) (node (lf 4228243499) (lf 1080963973643681820) (lf 4228243499) (lf 4228243499)) (node (lf 66526426882121) (lf 8633995060882726027318) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195173) (lf 8634112179761805312100) (lf 3195173) (lf 3195173))) (node (node (lf 14161207443) (lf 1035951066443415563) (lf 7674728344649111994430) (lf 14161207443)) (node (lf 1414164371814629402) (lf 1053967664244621340) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15504023779) (lf 1008926169741606970) (lf 15504023779) (lf 15504023779)) (node (lf 3424599) (lf 7969732104954111623176) (lf 3424599) (lf 3424599))) (node (node (lf 972861642219094152) (lf 981868287690702872) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 113263053914246) (lf 1117012562409111596) (lf 113263053914246) (lf 113263053914246)) (node (lf 130857655943338) (lf 1117024657037197384) (lf 130857655943338) (lf 130857655943338)) (node (lf 83572212318232) (lf 7969687071156861091852) (lf 83572212318232) (lf 83572212318232)))) (node (node (node (lf 7158066364012550996100) (lf 125353654517812) (lf 7969876226739257507860) (lf 7158066364012550996100)) (node (lf 1368103) (lf 9371972893730832941080) (lf 1368103) (lf 1368103)) (node (lf 101553901350691461298454544) (lf 1080983764853276724) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 210015244697662) (lf 1035951066443415638) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 647215) (lf 128651921014856) (lf 7674737335355692335136) (lf 647215)) (node (lf 62125695688749) (lf 123151745351708) (lf 62125695688749) (lf 62125695688749)) (node (lf 123159866671256) (lf 1035927976699150390) (lf 123159866671256) (lf 123159866671256)) (node (lf 3522861) (lf 5460866824533992112136) (lf 3522861) (lf 3522861))) (node (node (lf 954846693886673028) (lf 1144039659006836836) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 140200551833775) (lf 116553870114860) (lf 140200551833775) (lf 140200551833775)) (node (lf 15369789637) (lf 981896874993221704) (lf 15369789637) (lf 15369789637)) (node (lf 3408231) (lf 7674701293364533772296) (lf 3408231) (lf 3408231))) (node (node (lf 2214830107) (lf 8486322012608304431128) (lf 2214830107) (lf 2214830107)) (node (lf 12101460469257547055112) (lf 918834384642424884) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 132507192090799) (lf 1117004865827684428) (lf 132507192090799) (lf 132507192090799)) (node (lf 1080947482513244184) (lf 7305658327697637818380) (lf 1080947482513244184) (lf 1080947482513244184)))) (node (node (node (lf 11074183301) (lf 100060390408203) (lf 7969714098252183502870) (lf 11074183301)) (node (lf 11879637129) (lf 119852807585820) (lf 11879637129) (lf 11879637129)) (node (lf 6107619411) (lf 1117019159478976564) (lf 6107619411) (lf 6107619411)) (node (lf 3227913) (lf 1144046255204073558) (lf 3227913) (lf 3227913))) (node (node (lf 7600842271574581133446) (lf 1008922873824018516) (lf 7010528451209908797478) (lf 7600842271574581133446)) (node (lf 12282388643) (lf 1144026463994478620) (lf 12282388643) (lf 12282388643)) (node (lf 794701) (lf 8486529194683838267446) (lf 794701) (lf 794701)) (node (lf 3391803) (lf 7305577260705321746440) (lf 3391803) (lf 3391803))) (node (node (lf 819738705199775878) (lf 83567715778584) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 14161600707) (lf 1116992771199516716) (lf 14161600707) (lf 14161600707)) (node (lf 15503777959) (lf 1144030862041055304) (lf 15503777959) (lf 15503777959)) (node (lf 3359091) (lf 5903624713299868942348) (lf 3359091) (lf 3359091))) (node (node (lf 12819112095) (lf 83568655663128) (lf 12819112095) (lf 12819112095)) (node (lf 129207314768067) (lf 123151745237044) (lf 129207314768067) (lf 129207314768067)) (node (lf 1974385) (lf 8634112166567665778764) (lf 1974385) (lf 1974385)) (node (lf 116557292929052) (lf 8781587004781436207116) (lf 116557292929052) (lf 116557292929052)))) (node (node (node (lf 9740205143286557491204) (lf 1053942377423388726) (lf 7969849206241004863510) (lf 9740205143286557491204)) (node (lf 1053937981793255562) (lf 125351036878876) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 972894631594852500) (lf 918834384642572342) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3227925) (lf 9372063002007264231514) (lf 3227925) (lf 3227925))) (node (node (lf 11879456905) (lf 125353654517846) (lf 7969786166841337839658) (lf 11879456905)) (node (lf 135802505322647) (lf 136347495612444) (lf 135802505322647) (lf 135802505322647)) (node (lf 1144037465285836958) (lf 123151745351738) (lf 1144037465285836958) (lf 1144037465285836958)) (node (lf 3424585) (lf 7969669054559328321544) (lf 3424585) (lf 3424585))) (node (node (lf 2214797321) (lf 954846689523761176) (lf 2214797321) (lf 2214797321)) (node (lf 117111747289221) (lf 1117004865827602476) (lf 117111747289221) (lf 117111747289221)) (node (lf 1974501) (lf 1035951066443415624) (lf 1974501) (lf 1974501)) (node (lf 3383707) (lf 6493929530858903093260) (lf 3383707) (lf 3383707))) (node (node (lf 123705863954585) (lf 9150503878454858579992) (lf 123705863954585) (lf 123705863954585)) (node (lf 936861435992506508) (lf 139646433034292) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023651) (lf 8265123246295321624660) (lf 2023651) (lf 2023651)) (node (lf 139647037456412) (lf 6493947549655459119124) (lf 139647037456412) (lf 139647037456412))))) (node (node (node (node (lf 1204357) (lf 3892740107) (lf 7305649324896429572116) (lf 1204357)) (node (lf 8338730055520019054755) (lf 8855419023669752184856) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1958095) (lf 119852807929908) (lf 1958095) (lf 1958095)) (node (lf 16712130743) (lf 9371981933915436531796) (lf 16712130743) (lf 16712130743))) (node (node (lf 81000834017453136398098442) (lf 112159246352456) (lf 7969714100451206758426) (lf 81000834017453136398098442)) (node (lf 11879702699) (lf 112155286781980) (lf 11879702699) (lf 11879702699)) (node (lf 66526963769429) (lf 954863182332723254) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227943) (lf 8855491123045232099428) (lf 3227943) (lf 3227943))) (node (node (lf 1220629) (lf 1117015861950873696) (lf 7969930293024530235454) (lf 1220629)) (node (lf 34638576148527) (lf 1053968763756265500) (lf 34638576148527) (lf 34638576148527)) (node (lf 15772475619) (lf 1080987063388209210) (lf 15772475619) (lf 15772475619)) (node (lf 3178845) (lf 7305658325498614562824) (lf 3178845) (lf 3178845))) (node (node (lf 50031738724379) (lf 1053925882802372632) (lf 50031738724379) (lf 50031738724379)) (node (lf 1035941177349128326) (lf 1117015860944044076) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129856929895) (lf 8265096220299510841420) (lf 62129856929895) (lf 62129856929895)) (node (lf 954846692946640920) (lf 7010483400919983849484) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 4630585349) (lf 131948911951883) (lf 8781541973183208931348) (lf 4630585349)) (node (lf 10847144912192639614982) (lf 9371981900930087698456) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 132506252353741) (lf 1035951066443415604) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114718399) (lf 1035953265466703958) (lf 17114718399) (lf 17114718399))) (node (node (lf 1302673) (lf 954875280517398604) (lf 7305676355290286866468) (lf 1302673)) (node (lf 11216124826914795126800) (lf 131948912115740) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1794139) (lf 8265123229802647207990) (lf 1794139) (lf 1794139)) (node (lf 3260721) (lf 7231754255613330292744) (lf 3260721) (lf 3260721))) (node (node (lf 30238650343447) (lf 1144040757645852683) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564833) (lf 125351036878892) (lf 1564833) (lf 1564833)) (node (lf 1892455) (lf 1053954470104891464) (lf 1892455) (lf 1892455)) (node (lf 3391851) (lf 7674728314962298044424) (lf 3391851) (lf 3391851))) (node (node (lf 2214830101) (lf 9371765728147973521432) (lf 2214830101) (lf 2214830101)) (node (lf 50032947060803) (lf 1008906378532012084) (lf 50032947060803) (lf 50032947060803)) (node (lf 140203773485287) (lf 8634058123372137234508) (lf 140203773485287) (lf 140203773485287)) (node (lf 1143997877564981272) (lf 7674611223571009454092) (lf 1143997877564981272) (lf 1143997877564981272)))) (node (node (node (lf 188423) (lf 954863185889493046) (lf 7305658333195195957270) (lf 188423)) (node (lf 1351817) (lf 128649974349852) (lf 1351817) (lf 1351817)) (node (lf 14295916691) (lf 1144042956669141044) (lf 14295916691) (lf 14295916691)) (node (lf 3178765) (lf 8634085152666482901082) (lf 3178765) (lf 3178765))) (node (node (lf 3288473613) (lf 1053958868151468043) (lf 7305766428382346068006) (lf 3288473613)) (node (lf 3557072917) (lf 1026937269984591900) (lf 3557072917) (lf 3557072917)) (node (lf 630813) (lf 8634112154473037873206) (lf 630813) (lf 630813)) (node (lf 3244351) (lf 8781316786604770230280) (lf 3244351) (lf 3244351))) (node (node (lf 18143619768341) (lf 981868287690506264) (lf 18143619768341) (lf 18143619768341)) (node (lf 8338874188302428700867) (lf 116553870278700) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726941383) (lf 126450683002952) (lf 135805726941383) (lf 135805726941383)) (node (lf 3506547) (lf 6493920523659648335884) (lf 3506547) (lf 3506547))) (node (node (lf 1302683) (lf 1035911484024619032) (lf 1302683) (lf 1302683)) (node (lf 8634058124478159274122) (lf 136347495383092) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657386792661942320) (lf 9150639015030982262860) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 119856096296988) (lf 6272568606372032331796) (lf 119856096296988) (lf 119856096296988)))) (node (node (node (lf 10268844169) (lf 1080963973643681803) (lf 7674728322658879438870) (lf 10268844169)) (node (lf 26941055131661) (lf 136347495333916) (lf 26941055131661) (lf 26941055131661)) (node (lf 48934106488855) (lf 1008906378532159542) (lf 48934106488855) (lf 48934106488855)) (node (lf 3277079) (lf 9150612004428334268512) (lf 3277079) (lf 3277079))) (node (node (lf 14027202705) (lf 131950455947350) (lf 7674728333653995716650) (lf 14027202705)) (node (lf 1107989974220161174) (lf 1035947767908483100) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332287299617) (lf 1117004865827602490) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195211) (lf 6051252706886319079432) (lf 3195211) (lf 3195211))) (node (node (lf 88520954929301) (lf 1026904284635430936) (lf 88520954929301) (lf 88520954929301)) (node (lf 954875284410613892) (lf 1026937269984591916) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1925227) (lf 1144037459110920264) (lf 1925227) (lf 1925227)) (node (lf 3506559) (lf 7674521151578461880332) (lf 3506559) (lf 3506559))) (node (node (lf 15100813465) (lf 8265096191712208519192) (lf 15100813465) (lf 15100813465)) (node (lf 1695823) (lf 1008918473160097844) (lf 1695823) (lf 1695823)) (node (lf 1859763) (lf 9150566961834990714964) (lf 1859763) (lf 1859763)) (node (lf 9328607276) (lf 7674539170375017906196) (lf 9328607276) (lf 9328607276)))))) (node (node (node (node (node (lf 548869) (lf 123154631229484) (lf 7010483405318030360596) (lf 548869)) (node (lf 2885984291) (lf 9150539907251877609496) (lf 2885984291) (lf 2885984291)) (node (lf 7449731147) (lf 1117004865827602484) (lf 7449731147) (lf 7449731147)) (node (lf 8121147495) (lf 8855446078252865290324) (lf 8121147495) (lf 8121147495))) (node (node (lf 352267) (lf 9328836666) (lf 7674755344256643710998) (lf 352267)) (node (lf 1351106279510409228) (lf 954863182198259740) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1777753) (lf 1144014369366540342) (lf 1777753) (lf 1777753)) (node (lf 3293467) (lf 9371981940512506298464) (lf 3293467) (lf 3293467))) (node (node (lf 1812127763) (lf 1080983766665396314) (lf 8781541985277836836906) (lf 1812127763)) (node (lf 8120623129) (lf 1026943867054456860) (lf 8120623129) (lf 8120623129)) (node (lf 123709622460577) (lf 1053958868151468090) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244369) (lf 7674566185375712411656) (lf 3244369) (lf 3244369))) (node (node (lf 119307280507017) (lf 1143997876691894296) (lf 119307280507017) (lf 119307280507017)) (node (lf 1630279) (lf 1144030862041055276) (lf 1630279) (lf 1630279)) (node (lf 1630361895557480490) (lf 1053968763756265544) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 83572212072472) (lf 6125012663782550487052) (lf 83572212072472) (lf 83572212072472)))) (node (node (node (lf 1597575) (lf 116557292929076) (lf 8781397857995132813332) (lf 1597575)) (node (lf 55528357404677) (lf 8855446045267516456984) (lf 55528357404677) (lf 55528357404677)) (node (lf 62127843418185) (lf 131948912230452) (lf 62127843418185) (lf 62127843418185)) (node (lf 2039929) (lf 9372026969911710318676) (lf 2039929) (lf 2039929))) (node (node (lf 112159649513604) (lf 119856096297032) (lf 7969786158045244817434) (lf 112159649513604)) (node (lf 12819226795) (lf 128649974464540) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769369) (lf 8634031089679745056822) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195179) (lf 8855491124144743727206) (lf 3195179) (lf 3195179))) (node (node (lf 83418980732527781374738436) (lf 1035953267949748324) (lf 8781587035567761784900) (lf 83418980732527781374738436)) (node (lf 11732696719070564040734) (lf 1117021358502264860) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 8634112179769926238370) (lf 1117019159478976570) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3375461) (lf 7674611221371986198536) (lf 3375461) (lf 3375461))) (node (node (lf 86871821664394) (lf 819738699897421848) (lf 86871821664394) (lf 86871821664394)) (node (lf 44535120453641) (lf 1080990361923141676) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438324327) (lf 9150539935839179931724) (lf 69826438324327) (lf 69826438324327)) (node (lf 981868287690473483) (lf 7231862344203410636812) (lf 981868287690473483) (lf 981868287690473483)))) (node (node (node (lf 9463472261) (lf 139647037456436) (lf 6125012669280108625942) (lf 9463472261)) (node (lf 12282355879) (lf 9372026936926361485336) (lf 12282355879) (lf 12282355879)) (node (lf 1008921229322190992) (lf 1035953265466703924) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3227907) (lf 1080990361923141718) (lf 3227907) (lf 3227907))) (node (node (lf 1695883) (lf 1080976070084001868) (lf 7969786163542802956324) (lf 1695883)) (node (lf 1450129) (lf 981896874993221660) (lf 1450129) (lf 1450129)) (node (lf 14698504347) (lf 9371927874227233570870) (lf 14698504347) (lf 14698504347)) (node (lf 3473717) (lf 5903624711100845686792) (lf 3473717) (lf 3473717))) (node (node (lf 84023517546404981246148614) (lf 1117024658312331376) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 5033730115) (lf 918834384642424876) (lf 5033730115) (lf 5033730115)) (node (lf 13208400242012120989734) (lf 981901273039798344) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3309935) (lf 8781541966586139164680) (lf 3309935) (lf 3309935))) (node (node (lf 2214846487) (lf 1008889885857628184) (lf 2214846487) (lf 2214846487)) (node (lf 113813212455107) (lf 1116992771199516724) (lf 113813212455107) (lf 113813212455107)) (node (lf 140203773452463) (lf 8634085144969901506636) (lf 140203773452463) (lf 140203773452463)) (node (lf 9328558108) (lf 8781442889593360089100) (lf 9328558108) (lf 9328558108)))) (node (node (node (lf 1368199) (lf 1008906381149601846) (lf 7010528442413815775254) (lf 1368199)) (node (lf 32438747504683) (lf 3892740124) (lf 32438747504683) (lf 32438747504683)) (node (lf 12544182333624451366932) (lf 954863182198292534) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3162383) (lf 8855464095949909688410) (lf 3162383) (lf 3162383))) (node (node (lf 5436088337) (lf 1117009263874179083) (lf 7674728331454972461094) (lf 5436088337)) (node (lf 3691307031) (lf 1144030862041055260) (lf 3691307031) (lf 3691307031)) (node (lf 17114603727) (lf 9150639002936354357302) (lf 17114603727) (lf 17114603727)) (node (lf 3293509) (lf 6272568599774962565128) (lf 3293509) (lf 3293509))) (node (node (lf 1677910025) (lf 1080947480969052184) (lf 1677910025) (lf 1677910025)) (node (lf 55531042054213) (lf 131948912115756) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175128805) (lf 1008926169741606984) (lf 16175128805) (lf 16175128805)) (node (lf 3449251) (lf 7674512144379207122956) (lf 3449251) (lf 3449251))) (node (node (lf 10625473221738958618640) (lf 918817892639277080) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 42336231399437) (lf 119852807815220) (lf 42336231399437) (lf 42336231399437)) (node (lf 16174948529) (lf 981901273039814740) (lf 16174948529) (lf 16174948529)) (node (lf 126453166161948) (lf 7453160227091591118868) (lf 126453166161948) (lf 126453166161948))))) (node (node (node (node (lf 548875) (lf 128652189450284) (lf 7674566191972782178324) (lf 548875)) (node (lf 12013838499) (lf 1026904284635775000) (lf 12013838499) (lf 12013838499)) (node (lf 1712335) (lf 1008922871206674484) (lf 1712335) (lf 1712335)) (node (lf 8523800663) (lf 8634103163766457532500) (lf 8523800663) (lf 8523800663))) (node (node (lf 1400971) (lf 128652189450298) (lf 6051252716781923729434) (lf 1400971)) (node (lf 4228259887) (lf 1026920777309929500) (lf 4228259887) (lf 4228259887)) (node (lf 48934106603545) (lf 8265060179407863906358) (lf 48934106603545) (lf 48934106603545)) (node (lf 3277089) (lf 9150666047623862812768) (lf 3277089) (lf 3277089))) (node (node (lf 14161191059) (lf 1026943869403299936) (lf 7674737344151785357360) (lf 14161191059)) (node (lf 171531867422744) (lf 1117015860944044060) (lf 171531867422744) (lf 171531867422744)) (node (lf 7181475939) (lf 131948912230458) (lf 7181475939) (lf 7181475939)) (node (lf 3490133) (lf 7231862342004387381256) (lf 3490133) (lf 3490133))) (node (node (lf 119307817394313) (lf 918817891967991832) (lf 119307817394313) (lf 119307817394313)) (node (lf 98530627489893313900199942) (lf 139646433148972) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 129207851638955) (lf 1080992560946430024) (lf 129207851638955) (lf 129207851638955)) (node (lf 819738704125280280) (lf 7231817308207136849932) (lf 819738704125280280) (lf 819738704125280280)))) (node (node (node (lf 1335443) (lf 119856096297012) (lf 7969786154746709934100) (lf 1335443)) (node (lf 15369281699) (lf 8634103130781108699160) (lf 15369281699) (lf 15369281699)) (node (lf 101553310987325458780586000) (lf 1026940568519524404) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2089087) (lf 1080983764853276758) (lf 2089087) (lf 2089087))) (node (node (lf 253963) (lf 125353654517832) (lf 7453223284083444187168) (lf 253963)) (node (lf 16040583343) (lf 116553870278684) (lf 16040583343) (lf 16040583343)) (node (lf 136903762026649) (lf 981884780365398070) (lf 136903762026649) (lf 136903762026649)) (node (lf 3391789) (lf 9150666053121420951658) (lf 3391789) (lf 3391789))) (node (node (lf 83572884127876) (lf 1117018059967332363) (lf 8781587036667273412678) (lf 83572884127876)) (node (lf 17114325175) (lf 1144050653250650140) (lf 17114325175) (lf 17114325175)) (node (lf 1603336999258325028) (lf 1144050653250650170) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3506533) (lf 7674638242969750470664) (lf 3506533) (lf 3506533))) (node (node (lf 981871590588432522) (lf 8043600154838469885976) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 48933166948361) (lf 1144050653250650156) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507192090855) (lf 1035940071327055948) (lf 132507192090855) (lf 132507192090855)) (node (lf 1026904286984699928) (lf 7969732107153134878732) (lf 1026904286984699928) (lf 1026904286984699928)))) (node (node (node (lf 10000375941) (lf 100064886734902) (lf 6272613643467817746454) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 4832198684) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1728595) (lf 1144039658134208564) (lf 1728595) (lf 1728595)) (node (lf 3482023) (lf 1117021358502264918) (lf 3482023) (lf 3482023))) (node (node (lf 1433759) (lf 116557292945492) (lf 7969885242734605287460) (lf 1433759)) (node (lf 3691421747) (lf 1053954470104891420) (lf 3691421747) (lf 3691421747)) (node (lf 745549) (lf 8855446061760190873654) (lf 745549) (lf 745549)) (node (lf 3227961) (lf 6493920521460625080328) (lf 3227961) (lf 3227961))) (node (node (lf 100615985504407) (lf 83566373601304) (lf 100615985504407) (lf 100615985504407)) (node (lf 14161584323) (lf 1035927976698888236) (lf 14161584323) (lf 14161584323)) (node (lf 16040911047) (lf 1053958868151468104) (lf 16040911047) (lf 16040911047)) (node (lf 3441009) (lf 8781623031379431981064) (lf 3441009) (lf 3441009))) (node (node (lf 4228112407) (lf 1143997876692008984) (lf 4228112407) (lf 4228112407)) (node (lf 129206375243971) (lf 116553870164020) (lf 129206375243971) (lf 129206375243971)) (node (lf 9372026984762365821102) (lf 8486529206778466173004) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 9328607260) (lf 7674737324360576057356) (lf 9328607260) (lf 9328607260)))) (node (node (node (lf 9739988966106397196292) (lf 1026920777309929483) (lf 7231979443291280621590) (lf 9739988966106397196292)) (node (lf 90068884532267569981440010) (lf 5771788316) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 119311307415701) (lf 1080963973643714614) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293455) (lf 9371981937213971415130) (lf 3293455) (lf 3293455))) (node (node (lf 11879456909) (lf 1144030862913814612) (lf 7969930279830390702118) (lf 11879456909)) (node (lf 100617327796375) (lf 126450683002908) (lf 100617327796375) (lf 100617327796375)) (node (lf 139653010899150) (lf 9372062982216054931510) (lf 139653010899150) (lf 139653010899150)) (node (lf 3293511) (lf 7305586267904576503816) (lf 3293511) (lf 3293511))) (node (node (lf 2214797333) (lf 819738698689380376) (lf 2214797333) (lf 2214797333)) (node (lf 125907840311491) (lf 1008918473160097836) (lf 125907840311491) (lf 125907840311491)) (node (lf 1974503) (lf 1117012562409111624) (lf 1974503) (lf 1974503)) (node (lf 3219847) (lf 5903633720499123699724) (lf 3219847) (lf 3219847))) (node (node (lf 10625756950164884619280) (lf 8486421091800106762264) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 114912724082829) (lf 128649974579252) (lf 114912724082829) (lf 114912724082829)) (node (lf 811091) (lf 1080980466318360660) (lf 811091) (lf 811091)) (node (lf 136348502523932) (lf 6051225691885624573972) (lf 136348502523932) (lf 136348502523932))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139647305891884) (lf 6272631656766815633428) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 1143997876692238360) (lf 15235080355) (lf 15235080355)) (node (lf 16040714443) (lf 1080980466318344244) (lf 16040714443) (lf 16040714443)) (node (lf 7986667575) (lf 8634112170965712289876) (lf 7986667575) (lf 7986667575))) (node (node (lf 80999653353768227677749252) (lf 136348770959418) (lf 7231844337501482516506) (lf 80999653353768227677749252)) (node (lf 7449468971) (lf 1116992771199516700) (lf 7449468971) (lf 7449468971)) (node (lf 48934106505241) (lf 8855355989767643299894) (lf 48934106505241) (lf 48934106505241)) (node (lf 3309861) (lf 8855473108646722584676) (lf 3309861) (lf 3309861))) (node (node (lf 12013756563) (lf 1053965467167572064) (lf 7969876249829001691198) (lf 12013756563)) (node (lf 1414162721943142426) (lf 1080989262411497500) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15772459235) (lf 1117012562409111610) (lf 15772459235) (lf 15772459235)) (node (lf 3490135) (lf 6494001586253917896712) (lf 3490135) (lf 3490135))) (node (node (lf 972865490711134344) (lf 1008889885857579032) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1035941177349128326) (lf 1035951066443415596) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 129207784521898) (lf 1144046255204073544) (lf 129207784521898) (lf 129207784521898)) (node (lf 83571943997464) (lf 8781343810401557757964) (lf 83571943997464) (lf 83571943997464)))) (node (node (node (lf 872488965) (lf 126450682724363) (lf 7453376399873705295892) (lf 872488965)) (node (lf 56628540203047) (lf 8634112137980363456536) (lf 56628540203047) (lf 56628540203047)) (node (lf 123709085573325) (lf 1117012562409111604) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114783983) (lf 1080987063388209238) (lf 17114783983) (lf 17114783983))) (node (node (lf 81605370723245044590002182) (lf 128652189450312) (lf 7969885240535582031904) (lf 81605370723245044590002182)) (node (lf 62125695672337) (lf 125351037042716) (lf 62125695672337) (lf 62125695672337)) (node (lf 136354006204568) (lf 1080963973643943990) (lf 136354006204568) (lf 136354006204568)) (node (lf 3178801) (lf 6051162634893771505672) (lf 3178801) (lf 3178801))) (node (node (lf 116558232961156) (lf 1053968763756265483) (lf 116558232961156) (lf 116558232961156)) (node (lf 140200551833759) (lf 5771788332) (lf 140200551833759) (lf 140200551833759)) (node (lf 125909316706469) (lf 1008918473160097864) (lf 125909316706469) (lf 125909316706469)) (node (lf 3424615) (lf 7969849198544423469064) (lf 3424615) (lf 3424615))) (node (node (lf 15944730714125) (lf 8633895965198249279512) (lf 15944730714125) (lf 15944730714125)) (node (lf 12101460473106039078920) (lf 954863182198259764) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 140203907735783) (lf 8265123241897275113548) (lf 140203907735783) (lf 140203907735783)) (node (lf 1116976279532273688) (lf 7674593209172499939340) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 13221666949) (lf 918834384642424843) (lf 6272631657866327261206) (lf 13221666949)) (node (lf 1450151) (lf 123151745122332) (lf 1450151) (lf 1450151)) (node (lf 5839151123) (lf 1144040757645852724) (lf 5839151123) (lf 5839151123)) (node (lf 3260681) (lf 1144050653250650198) (lf 3260681) (lf 3260681))) (node (node (lf 1187857) (lf 1008922874092453972) (lf 7305676356389798494246) (lf 1187857)) (node (lf 12282388627) (lf 116554004594716) (lf 12282388627) (lf 12282388627)) (node (lf 794653) (lf 8855464076158700388406) (lf 794653) (lf 794653)) (node (lf 3440955) (lf 7453151213295266594824) (lf 3440955) (lf 3440955))) (node (node (lf 819742003801809030) (lf 918817891967795224) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 15235342531) (lf 1144014369366392876) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526599) (lf 119852807929928) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391859) (lf 6051198665889813790732) (lf 3391859) (lf 3391859))) (node (node (lf 1319071) (lf 981868287690866712) (lf 1319071) (lf 1319071)) (node (lf 8043708269824413548682) (lf 125351036928052) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856716849) (lf 8855473095452583051340) (lf 62129856716849) (lf 62129856716849)) (node (lf 116557561364508) (lf 5682272796012252938260) (lf 116557561364508) (lf 116557561364508)))) (node (node (node (lf 9740205143287027277830) (lf 1053942375476805643) (lf 8781505945485701529622) (lf 9740205143287027277830)) (node (lf 128654538793098) (lf 126450682724380) (lf 128654538793098) (lf 128654538793098)) (node (lf 117112082825364) (lf 954863182198407222) (lf 117112082825364) (lf 117112082825364)) (node (lf 3162391) (lf 8486529217773582450784) (lf 3162391) (lf 3162391))) (node (node (lf 14026940553) (lf 126450683002891) (lf 7305766430581369323562) (lf 14026940553)) (node (lf 135801968320663) (lf 139646433148956) (lf 135801968320663) (lf 135801968320663)) (node (lf 139653010800798) (lf 954875276826345530) (lf 139653010800798) (lf 139653010800798)) (node (lf 3457353) (lf 8781325793804024987656) (lf 3457353) (lf 3457353))) (node (node (lf 48930482233353) (lf 83568655433752) (lf 48930482233353) (lf 48930482233353)) (node (lf 125907840311429) (lf 116554004594732) (lf 125907840311429) (lf 125907840311429)) (node (lf 2040037) (lf 1053965465221333064) (lf 2040037) (lf 2040037)) (node (lf 3408255) (lf 7231799293808627335180) (lf 3408255) (lf 3408255))) (node (node (lf 15100813471) (lf 9371864807339775852568) (lf 15100813471) (lf 15100813471)) (node (lf 114362968260748) (lf 954875276826345524) (lf 114362968260748) (lf 114362968260748)) (node (lf 2023635) (lf 8412697198885266473044) (lf 2023635) (lf 2023635)) (node (lf 139647305891868) (lf 7010456383720266088468) (lf 139647305891868) (lf 139647305891868))))) (node (node (node (node (lf 1335429) (lf 9328607284) (lf 7674584206371291693076) (lf 1335429)) (node (lf 1351717) (lf 9150566928849641881624) (lf 1351717) (lf 1351717)) (node (lf 1712209) (lf 123151745466420) (lf 1712209) (lf 1712209)) (node (lf 17114783975) (lf 8855491114249139077204) (lf 17114783975) (lf 17114783975))) (node (node (lf 112709673787525) (lf 112159514787912) (lf 6272631660065350516762) (lf 112709673787525)) (node (lf 11879702695) (lf 116553870163996) (lf 11879702695) (lf 11879702695)) (node (lf 66526426865737) (lf 8043735279319965663286) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260711) (lf 9150639028225121796196) (lf 3260711) (lf 3260711))) (node (node (lf 29139004497941) (lf 1117015860944044043) (lf 7674737355146901635140) (lf 29139004497941)) (node (lf 69823216705591) (lf 1080990361923141660) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504007363) (lf 1117015860944044090) (lf 15504007363) (lf 15504007363)) (node (lf 3318163) (lf 7674593206973476683784) (lf 3318163) (lf 3318163))) (node (node (lf 50031738740763) (lf 1080947480969248792) (lf 50031738740763) (lf 50031738740763)) (node (lf 44535120453701) (lf 1144037459110920236) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826572574827) (lf 8412670172889455689804) (lf 69826572574827) (lf 69826572574827)) (node (lf 954846689523597323) (lf 7231844329804901122060) (lf 954846689523597323) (lf 954846689523597323)))) (node (node (node (lf 1409392645) (lf 136347495333895) (lf 7674755343157132083220) (lf 1409392645)) (node (lf 10847144912193109417990) (lf 8855491081263790243864) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 123709085556881) (lf 1053965465221333044) (lf 123709085556881) (lf 123709085556881)) (node (lf 140204243271870) (lf 1053967664244621398) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1433745) (lf 981896878281670732) (lf 7674611236765148987428) (lf 1433745)) (node (lf 1369155862660497424) (lf 136347495497756) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 6107521051) (lf 8412697182392592056374) (lf 6107521051) (lf 6107521051)) (node (lf 3309873) (lf 7453115184498247565320) (lf 3309873) (lf 3309873))) (node (node (lf 47830836387863) (lf 1117021358502264843) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819243169) (lf 126450682724396) (lf 12819243169) (lf 12819243169)) (node (lf 61029808136231) (lf 1080976068271767624) (lf 61029808136231) (lf 61029808136231)) (node (lf 3441003) (lf 7969876220142187741192) (lf 3441003) (lf 3441003))) (node (node (lf 2214830093) (lf 918817891968040984) (lf 2214830093) (lf 2214830093)) (node (lf 99739700883462732043010058) (lf 1026920777309929524) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411994831) (lf 8855419052257054507084) (lf 131407411994831) (lf 131407411994831)) (node (lf 2953019403) (lf 7969759128750899150860) (lf 2953019403) (lf 2953019403)))) (node (node (node (lf 319495) (lf 100064618528822) (lf 7674593214670058078230) (lf 319495)) (node (lf 1450121) (lf 131948911886364) (lf 1450121) (lf 1450121)) (node (lf 14698569923) (lf 1117024657037197364) (lf 14698569923) (lf 14698569923)) (node (lf 3195149) (lf 8855446081551400173658) (lf 3195149) (lf 3195149))) (node (node (lf 2214731785) (lf 1053958870366240852) (lf 7674701309857208188966) (lf 2214731785)) (node (lf 1387137825643986964) (lf 1035944469373550620) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12839366270349736509468) (lf 8855473083357955145782) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3277119) (lf 5682272789415183171592) (lf 3277119) (lf 3277119))) (node (node (lf 1677910037) (lf 1008889885857382424) (lf 1677910037) (lf 1677910037)) (node (lf 1613893) (lf 5771952172) (lf 1613893) (lf 1613893)) (node (lf 135805726941351) (lf 128649974693960) (lf 135805726941351) (lf 135805726941351)) (node (lf 3252619) (lf 7010429357724455305228) (lf 3252619) (lf 3252619))) (node (node (lf 12819095703) (lf 1080947480969412632) (lf 12819095703) (lf 12819095703)) (node (lf 1679437) (lf 139646432919604) (lf 1679437) (lf 1679437)) (node (lf 202317723467824) (lf 9371999943915899535436) (lf 202317723467824) (lf 202317723467824)) (node (lf 123154631229468) (lf 6493929535256949604372) (lf 123154631229468) (lf 123154631229468)))) (node (node (node (lf 684626317392527492) (lf 1116992772206690358) (lf 7969876227838769135638) (lf 684626317392527492)) (node (lf 24741897609229) (lf 139646432870428) (lf 24741897609229) (lf 24741897609229)) (node (lf 12618104419557713788998) (lf 1026920777310076982) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3293463) (lf 9371972933313251541088) (lf 3293463) (lf 3293463))) (node (node (lf 7674638256168252833928) (lf 131948912230411) (lf 7969876238833885413418) (lf 7674638256168252833928)) (node (lf 1107986125593821334) (lf 1053962166686400540) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1585320401054597152) (lf 116554004594746) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3244363) (lf 6125039683181291503624) (lf 3244363) (lf 3244363))) (node (node (lf 84122774184073) (lf 1035911484024389656) (lf 84122774184073) (lf 84122774184073)) (node (lf 1026932878448541828) (lf 1035944469373550636) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 61030076604459) (lf 1053967664244621384) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539327) (lf 7969669056758351577100) (lf 3539327) (lf 3539327))) (node (node (lf 15100813457) (lf 8412670144302153367576) (lf 15100813457) (lf 15100813457)) (node (lf 5436465227) (lf 1026932871938015284) (lf 5436465227) (lf 5436465227)) (node (lf 1728691) (lf 9371927890719907987540) (lf 1728691) (lf 1728691)) (node (lf 112159514787884) (lf 7969687075554907602964) (lf 112159514787884) (lf 112159514787884)))))))
set_option maxRecDepth 524288 in
private def p33147 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9ca13ac08f04e909de0478276a293023c8a44279811e09e20a8c06502a1055e032815682b301940ac40a38116028a052c08b01490556032815482a701940a941a9811a06a20d3c08d034d06b604681ac873301a41cc439b80d20e6a1cac069072945be1a9916ea4cb01348b1513b80ce44ea931c04701d601fa910d22100dd498629180348d671d4c359525f81da028604580a0a4bb01940e9818302a1496e07282b88d4b1a9413651dd85c61a72353d1dd0d4d48760e6805f05d248721cbc02300620e5a92cc507089548a60eb850304010e76034839ca36f075c27c46e18e3e1b823abc0e10ead1a7614c805f039a48a434e91b6a38f0b9c8e3469d8d3a1d7c36e47018dc61c02332c28d01ba46dc13e8664a4af020c06e82810082025a92ac08d03ba4932929c031003a0e028e4d1c904dd452e047914aa4a301348a8466d8552174a05bc66d016d493e07e840d01a9493607e924b881e0352924c05b2361491e2eb8430a48b021c8fd52438dd21942325c05b0112192c919521780ce485a90cd21903dd48be1a4922ea483016c0ba806f000a08e28ead1d5016d475e14991b68dfb03f433546eb8dd61bb63b786fc8cd7023c14e80d487b702441ed4145816e475c0a24667816e199c335876d0ebe19443768071000e0e3a1eec09107b948fe033829f01a948f620784f8a4770ba48e3523985d247ea91bc59d1b25026e01b809aa4670ffc02d8349246548d602d9233874e0e42918d231016d47068e080b6a46319ac32a80728ce319c405b522f8afe0f12916c667016d46ee8dd823a8eaf059c8e346a18ee21d5c2f94665812e1994350522b80b600ec037522986220c8a913c6550d7548960b080df051a471e02d91df0e3e1a8411c8011000a471a8efc05b0cb219fc8ef51d5a3aa08fa36fc7450dbd1ab638f86aca44701940f081528de31b8c37846698cd202da910d1fd03cd487e32a8660a43b041c0a1426b810e09aa90dc7770dab1dc436a5219a3b21a32332c71f0cc9485e2aa839aa2eb07f42844a039406047c0918ae09407280c09289648e331dc438c47658ece1d92337c66f016d1df638b87250ef91a9635291750571485612382faa427092417d5211887a17a2907c60f0c6948364db920b86122f0a904c2d3063e0c52903c0ed239d1dce3ba8773233d481620880d494b703ac52d51af817a030c8d751c9816e472435352038eda1a92900c2090a7e09028ffc75f0d3947f634686558ebe19528fdc05d016e475c0a551f98d6e0afa369c7750da547de0688338a3eb1a9c8ee82bc8cbf1dbc32f51f3a3660af28f8d1410e4d47be29691b98be646e439351e3810e017c10491e304da1a6c8f6c76f0d4d47568ea869ca3a3017c8f1465d838a06cc05b80990cce1db432e4a5b8116011c050469994b629dc1128b128c9b167c591464b8de202dc32686708c871a6435086430c96194437791d0a3d719ac05b51d1a3a201ca8f4c75f0dd9479e350871f0ddd479620a84f8a3c7082411d51e18afe0f944f8467b82ce46c20c4c0490311192602e80e102ce02dc333866b0c861924328867b23bf01bc0018142a3bb1dbc35c51db8122102c06a51d3a3a602da8ecc75f0cf5475e33d91d58ebe19aa8e9c66d0aa6050a35fc64b0d7d47460038390a39f022c8d746cb8d9619de3b68676a36301bc05b91b10ca11a163a28684a387470c34c51cd8396050a03fc06300fd472e3b686988d031dbc34046e98eda1ba28e4c76f0cd147068e0866e835702340d5467d8cfa1d1434f51c7828601bc8e2c67723871db432846738d161dbc33951b98eea1d528b6c08f237108ae048916c808b0b74022822aa38308e48dfc64b0d4146f63bb873d8ee21cf28ddc6a1016e192c33751b9854e09da0d7c08d035d46de1048238835f04440d751b5857246ce05b86b723631db433351af809e02823a8c0bd017e0ce2327c64f0ea146b630286332287450c31451ab883e0fca8d4c08d035d469e20c84f8842f16dc31f4215842a085c30051a5870e142c2b251a380fa065a8d0c6070c51467e3028634a33b1d8c361c7710d85466e309838b08fd466630e862ca32f084401a51958c2218d28c9c5a1071644ba3acc7590be5464622085e8a31f186431f518d8e161c463ba8710a317461c30046c58ece1b128c4c2cd058a03528c3c02f0062149a8c2c2a704e5460e1528274a3030dcc1f9517f87a20fca226c6310bb21dcc3ba874a888b1114060844ca2fb0074018837c9f9b3f34140910ca2f7083413951798122104c1a983dca2ef1a648bac76d0d6d45ce06080d10401062603180f3031201fa2a9c7450cf9152e1cb854b0aa618028b8c0c7019a00d2108c20f042218028b7c06908260e528b6c41507b945ae30c84eea2d3107406a516783ae13c28b2c0f303a6060c100516381e6018c0c7807ea2c31864316515f8a0a4576207844aa2b7186c31651598c32187c2bd5157854617428a7c091069a453a8aac40d09e701a41a5839689df13cc06884eea2a7075c282840f09e9454603180f700fd453e1f6840b07ad45362068394a2970aa413b5149842609ca8a3c7630e531dc439451458ac244ea8a1c76122831dd43b9513f896218b20d4c119035144f622d845d006944ee10982a5049d44e62488425226932c689b8c79094a32c289bc493092a31f289ac38b0765) (ReplayFast.packedGroup 6 0x22b61b4836311594b761f283e11ec14b6e2ed92d78c9e1da2888d111071d4b567b481691ea14b4e07d80ed1ecd409e1468291204d41fe1d883ad20fd3ec6145828d1f61198e342866301314b3604782a701a947be08181071ea5051602e8144a1f3188c30046a7818202fc31e85ce84d70a2c15c86a704d509b6145820704f609b2830c5d7057d24f60ec811102b122ce20988b2927709a42cf90f8926f0b9483049158a1a14b246dc5430fcb1ccc39341398a1a47ba099c139003a04ca260c59f0c650e163f284c11276136c26b891511b612ac1c2492588b211c2481c2a922f523de255871a91670d4c1ce4385870a22cc2fb847125dd202e23885f70c590e161c2880a918b14ac41bc7250e7d0e1646292db25de0d7c08e8373124a20dc0418087044a0a1435886c50e4a0b7c2f8853086f70dec0108384918b4bbc23985f711671304316893a8983130447b88b28e37116423944c189821d8c38d893d0e33181431444c1a5a6249439e84c1259224da260d2d712064b3448a871925aa1c6c49e86050fca137426d92dd118a236c8bf83d109820dd41fb8473090e028431480ef0ec217a48a092f092074b4c313857a89830214044844f08b2130448152d3a5aa4b4c46287e509a2136c48192f511b54be622c8476a5ef181428b83d125e2164297ac45925e70dcc23b52f18b3618c296ad2d525df236c26d87e4a5d70f4426452d5a5aa1c6c49e8605116618a447bc49511ed4b563f284dd118a4b5448184590112020c04387630d5e1cf44058285043e4bac1e889372592161c492850b25db0dcc29d52eb8fca135c48a92d51206132427292e98216069a973c43d0a114b962cf8584a5c7145c2c852d986be11c2445c51b0a3200d238dd2d90e361b6c042808711154b860ed81a6a5bf16ec06a52d9a59a4b6448a52dd887a137446252dba5a6231296cc0850112138c48188f708aa130296bc90325ab13443f252d389ba1f92968c6b505094b3e1af83f2a59b135c3f2488b911620dc965c2d1062d4b26044808725854b1e3b2873ea58b103c22180d4a587143c2c352c185a60c7c18c52bf80be1bbc8f491bf23d6003411d52bd8112101c37d52bb811603b406a52b98a864ade39c871c8147014c051432986220ca295ac3db07ba0d341fd52438722490c03952b383ae03ec92552b18376025a957c51d0b210c8e147866f0dc20c8a956c03d07460e44888d24300e144368869111075e4422886c3a307524432023c04701454aae15185e508221732954c1d90222069a0d4c4c503514a9e1728142a54b14e41bf5261821607440d351f584f6081c8fa51c1810a017c14c81cd2381157629292608aaf155c2ae8600a5470ba4933435786ae0d5430051c9810e0a5418891c8a54310341ce529f840a48ac8e18238a53b106c1ce529b81de473a94cc06503be035294bc5d50b554a562d88594a5270b8c8eb52918bce1122947c04104fe025c331868f03cd4a3615081e3249949d60f19274a51717442e792898a3a165a943c5b301a94a160848158a507054c940c031072949fe237927da3c60e0293dc01d00fd49c620e9270a4f31064935527785ea0bb43005275855e45a2939c419073547f628b85968cc319d433041e9a3fa07a2938c63d248149be17391cca4db0b44189526b86960e52934c03306fd493e37d86710ca21bc40398007071d490615785d0a46b00bc119522f842208ca916c65500e547d614591f504d9489617391d70cfa473238bc539070117ce38b85f2a40307140d8803924411a96043827b040e1a928f1c351069e18028eac06f238a47328ddc0fb088d1dd60b091cc8ee303c4050476f80a2497a17cc2f90bf20c023b6d1e707211a9614586a48ccb020c332476780be46ea3afc05f23a9197606d865c8a9701a42a5475d809201fa3adc0df2481192e202864a8c8701843214759811248ba3aac06124011d4e034924e8e93071c9124747880248d204dc08301351d1614991e280e7016c039406f80b601ba03ac05b00e901c602d807080ef016c03b41a1810a068211cc05f047109b6043826c834702140d141a5810a06921c8c0610721025e0418096878302241e0438f80c20e3a1c9c061072508f602f823c8483017c120423b80be08ea11fc05f047d052e02e814a828f01740a3414980ba05220a1c05d02850efe04483be878702241e140998106026204ec083013909be043826e878b02241e247378ece1d62395c7670e6d1c563b387148deb1d9c37a47258ece1caa357c7710d5d005e3af80168d9f1d7c36746758ebe19d237dc76d245919063b686408dcb1db437d46db8dca1b6a364c6e50d911ad637286b48e471c9439147178e4a1c5a387c7250e1d1be639286f88e831d4c3a047398ea61ce237bc7530ded1cb63a9872c8c8f1dd4323473b8eea1cea399c7750e651b8e37187488e131b8c384471f8e3e1d1a34bc71f0d2d1b463a286d08d1f1d1434746458ede191234ac76f0d2917ce3ae85f28e3b1d6c2f946478eaa17ca26fc71d09bd005e32380168c8b191400b46418c82005a910c0df00b64882933c311039a0a5419151d780be475a8e6c10700ba473290bc40d242d460e0479182a30b023c8c2517b811e45ea8a6c0692299457e07d915e87af02441eb40a78116029a8a2c06722890f6604883d8849f019c1274273811e)) (q (ReplayFast.packedGroup 6 0x343c5798b8b033a4c2a446c88d111e25840918adc911f047c09289fe911b266453a81211821209e3c1879d024a1e2a3eac8270f86048c3ea48278242047c413488980ca054c01480d4910f25bc04a8950910b1ca4295488386ce21ae287852a90bb0d94295484f83aa4b3240fc51723fa240c2c8481787a20fe2407c59f0a1e23142c0480d8b3a144c2c04807895a1c6a400c053014d1ff6048808f25111fe615985da8f2b1c943a74793895e18b21c1c3830f26225c986884e8f270e0c427885d0f261e542bc87fd1126222406380b90116023c441844b08560b9c86c8fb704fa09fc86d825b21751f2e06380c309ed1f0638884808f2b0e0c3c980c701861e5499384f08f2b0e0c3e7884f10ba1ff498e80290036221409b808b011e1e543e08fdb1ea23f74171827d1fc20cfc7ef47c1824a207a3cac08b011a3dbc46b47938f9e1e4c25584db11091e4e443885d109e4c7406380c5018618b430d8619120a22342e983391132223c2d3879302821e540fe886506851e4e83b82e320c50e0e3c98807070621743e587c10c5a24143fc880e8f831f0425584db10011fe62be931d018e0314061861b0c3220342e98339102e169c18f907705ce438a3e5c85d263a0314061808f0f961f6443587e904d2232c316861906721fdc18f87f8919702e4014801b011e12ac25881310f0e01fc0a08fdd02e23b9a435c7d90172024401680290036023c8fe89050fc618b425584b10fae04c43c387d300fe0e040a083671fc605c477647cb90ba4c7406380c310d612f40ce87cb0052006c25584b10262140c46b486b90ba4c7443588cb04d2237c482862d09564cf447749058122023c99a48efa63a022c014801b096204c447788f111a622fc3d48095024205047a848efa63a031406184e30672140c7cd48df920a4c9c26d88de90d70c7c486886b09c6136c477490da64e12ac8b0890c90d70c6c42e890d0c3221ac281862c9197217498e80c50186023c3fc83390c32138c31684ab09b6234a3fcd0d505ce419a1c1c8070f261fe406380c50186023c40a87f307064cbc4a388cb12164c9c271933d0672252c2e7933b1281232e26887f287074c7406280c30122022c047802b011a232c04a8fbb04d225048fe83831216067499c8f6d049e0b9428e8f8d0b3216f419c43839262232c06280c3011600b400d932709c623a41c1833912960da418f8fc89f774c7406280c30116023c0468f891ee60674172890b1f76138c19c48078ff2201c4909043264e132c48550438ff2201c4908fbd89a623a210bc61f042d3dde87382e720f924ee99380c7018613c246bc08d01164ce484882e720863f5a451c4270bb122064408f7d07c23dda440c3e507ce41f2403c0c70186201c278486b8052006c1a18f9b026e04bc257886584be065a42ec0c5005615c41274807a64e217440384d31001217643280c701720244045802d0036023c223837d10ba1f5c46b88bd114602542128fbd1f9609a41b2933690bb134c42e48658122022c016801b264a031c05c8091011615cc98b485d89b61f7a3fdc2b3050d1e4e3c9886b0ff6219499384d310b91fee265886a8f271fe444087fb263a031c061893b097a1e4c25587cb8c5a186427c479390ba1f2c0ce80b90052006c04693150c3218b42588793026201fc0908ec502ce3f5a98ac4bd128b031c06184f892771f2c06380c3012200a400d808f011a219499384e3099217dc2fd862d09624c14098859712891fe63fc87cb1276136c42e493ba64e134443247f98ff24c9c98a84d12631238e0fe81928ff31fe498d9315018a030c9a084db11ae134446984e3067223bc18f88e309ba4cbc45e48e391de15f406380c5011e238c2e7893aa6834c549a088df267a137445e534189b64c5299fd1410c654cf6048808f23fa022c016801b26494cee18f893aa6733db41738f86a637135c98d533791be47f446c53358bea165a994c59b0c651fe63fd83050ff14c961c083f89f3b137426888be9f373e6c7ce831126491b1e39686c69edf4ca40d881b71edd4af695e91f8a66708947c25331a00606cc7ab5325811602349928f9ca08706ec821532f8122022c21e83f6a65b143c29649459f3609a44a2509384d23e6a4a2c0c5018624142718339128a3e727cdc08f21263e6c0d981b720093e6e849808b011e3d6c0d88f9aa64f02440469326a6574cac996878d024a1e82996c121023e20aa995c7870f8e048c3eb53299fae3d440d98fd8a64f11642645325a1220ba47eb904303763db2991c4d112154c8601b806ea63f15243005091811602348488ff103763e1a98ec0c300520562985c269062e160c84ac7410db1424e045808f011a3e2484981bb1fe5251643c831f12892436486831f10c93fde048808f25293e76045808d1fee4c2c80381b71f393fde7fb9094a6374c543e55319860a20ba98bc44b07ed4c5618287c6a62706ec0d88f92a623024404583f6a61f16c42f4530d860a207a7fbcff703763e32985c1b103663d7a7d2c1b71f4911fe2f585ef08fd4c2610c821b0c014c1e20e863d0ba11bae202834907261bac1e253058a0613da981c05f040a1902980c407069214fc1c952ff8c1a18ca97ec0f903aa035297dc0f925e3075c06a52ef88360e6a460c5e7081a11223b9c7730ec122b62878530913b22b444e83671181) (ReplayFast.packedGroup 6 0x184c304860f1d594ab64fd84d112b105ce0b98ec2a46f361c91b8d8c9b0f16842cf8d86a51f1e542ed52898f7646b43db5243840a0a6411c404781d6011a098c049021205fc098523b83ba4ba2916c60123c647462908034a28718148a18630a38f0d2c8a649bd937a268c1828a48a31b0d1c1f083bea30702c405581b3251d45c62a7929c8427084c8c150f185320b8c3af50e382ea037c03750df882a131c27a50db8a460f3c2c845cb8416093a2e4c5c901a6172a46dc50d122a168446d50d980a6028234acedb02ce3faa022c0450d2a0ae286ac04d00fd3f2629f8fc8a177081482150998a02424625e84f0a0e7131c8d4506f838e03940a24f95837606c47ca505f87da453c38d837c9fb306ec06d80989f2300fc0db81268d0719d43414f498192008c0d34f19807e036c2b64f078bf611da77fc5bd0ac93bde7818f07073e3c12775c39f1de53b960118019026e12b40974ed385d21d220f4c16103d201ba765c205047124e62d08540913b22741d9491b81c20a3437d81450ca2000c037491784121d9a489c6c70a65243e14991d08d2b1a5435c401380260e4a479c27d05023c2a470c27f1e4523567a483e71d8122a629c8ec8913b1be43b5465d810a197243dc6ed0d3521b6286852a90b30a6491d4717804e006438b456d837615b23d5c7ab213206dc7d047ab837606c47c8470d8c0a18c2385c3d10b2119861a483be8ae70894299456d81321984093430f802a0014921430190f6417c180830f095e1eaa187c89d0ada15cc2b4830f023a0c04385870d11aa10ac470470da0be121c180885908561c32385c301075a21b22b6c30f023a1c2c2b684d30af223822b6d05f090e22a446a890f12360d9c2b6870d91e6244c228919b231a119a385c30120be0c3c08e862b090e01a4033893911522354487836711e61144233870d0e161cb438888830a56466c48b850b122615942de8826927310ac848430f861e0c040138019113a41dc47e485989a6246a187c87b060221641878939060201a4033802700320e9c1d6907721c90c3e01c80e30c4e01a40328027003201bc32b86d1061e0c34173857707023b2c1d383ad20f13b2e45081250fa11eae2bc87ab0f2d216642c893991421f44092882090b321ec18088590af21eaa42cc06500c60644436806500c6009c00c882710b241dc7764859a0ce019c031885905ce0b9419e8f1890b31f2442c8125103121b618080cd019201a4033806500c60e7c7778f1d05ce13dc83388590aee21b247ec06911fa24ae1d383ad206123f6034806311633b541cf8ed2914b01940318fd890f721ec833882690f7417c180806900ca24ac43d9073074e0eb40b881671fca11bc83c487b82b6032405d806700ca018c43d8ee502c6080477f487b90f6214c45289390ae2175486a88b090f70c04765842b11fa24e42bc887a9273050449c48fd8af223f249cc0cd019201a403280631dde13dc1718eeb0ae218f477b853f0af224e2765c06900ca018c43388f302823bbc1c58571122524ae0328063004e0064765857720de0e0449588671152235485d890e9257009c00c83010aee0e042b8892b10a622c42bc90d5819601a4032806305c60b9c7758eef260e14fc77b492b885615e4032806311c221ec49590bb86ce0b9c776506f86023b2c837889ca123134c450506f875a009c00c906f20ef15dc1c0506f82ce032c034806520f20e9c42982e30ae215e483788b1260e14fc8404ecb82b6019c032802300323b2c0b8816702623f6a765c06700c6056c032802300323b940af81351d9541ce429830310411eae3d5842b0f69418e1a292ac86030c0482fc0cd019218b430c84f69dc305ac7704fd9916a3f640b7905382c63b0a7ecc065116a018c45ccee102be3b1a45ac17502e2059c7ec4873848219f40a5485f86720d0a180c301104f033406484f68fab1f5441343018602033405d806900ce01942b885790896217c43990eb21060b9c831878e90bf033405d844b0192080442f48738f661e5c1c587a290db0d9c436485f80ca018c42f8ef302c63c1a42fc17502ce414a180c4af019a02ec180857908950c0606680c909e20c048c78873065e217a44ec8a109a622a22f9c6130be6466a439c06710e643c403380631e3e01a48758027003215c42bc85770702439c1d188b1114222e444e859d22fe22d2439c06900ca018c013801905ce3bcc841908b0a7e15dc1c0907d074615c4458485f90a6217c82f838b0ae221ca82fc85910a601a401380190aee21b41c0907286031864034806700ca009c00c863d0602417c429885f10b215c42bb887310da0e041c5907386ce447a82fc06720be0b9417390dea0bf019c032905f05c641ca833c06700ca418e19782f8a0870a343b34fe382ce471a321c64304753f861028fc9853608ea7ddc47102693e6e91687069f1b45c41ce4f6f869a0f5a726c105036e068a717c6210c7d343e0e581070295251e1ad8600928302ec05c834d00ae00d2486c17d02a5241614982408e8b015c1bf42b78a7e02242bf82090ece08ec3a286a3056e1b8c2d5490386f2015429d48ef882e16241ad83d891bf237c26684d115c5237e6fd84db16012266304889909c638ba46bcdef09b62bca44cc6090bd6180c2f6860b0c0e2262465d2b507ed22667238cb7065e18fc2cd85bd1c9a))) (q (q (ReplayFast.packedGroup 6 0xdb423b5487860e267aa42c13b05f11f063e08760a7ab4f545a2548398c20c1467651f381d2175c14891f2a90318a48a3932ca8ff1c443b0547d86d20d9c69f547b86d251ea99fd33f0e9551ee1b38d36a85b50b465e54798a1e114432387270d8222b423282dea8ef0c0c515546b8c8e1c9c996536fa8d613c2743d36f1d0e3a42a3ac303195151ce37c872ea8e314343505353a6a651be2878582a8db1ad43984dfb89a6132c6fd47958f2a177aa35c41d231d51a61ab839ca8cf030427b546581a613c2a31c11502a946ae1dc91aaa59f0ee496754618e661d2a743c59d1d0d517620a83d8a6d350a496b91a0a1f3007c019837c9c73145487c4e098a3608bc29d4d59882a13da244cd5909124da4a2e4d599c12356471c4e099bd2382424a8d489ab3123424f8d58a8bf11041fb4e399af6122c71c545d9be212446a9545b8c0a182c3038ce2a8b3054c17c545789262f92a2ac5130b3a160aa29c31b068551461598342a89f12e4238544d8b3e450aa25c41d22cd51262538493094a2752a23d447093212a46ac544793b212545065445818213c29c7d38f07f1363e0498d8ea88721fc18187b6a8830c1418489b6a87f0dcca1ec34d07b150ee1818cd0a873167c3865421860a5082a1bc309130d26f618489bca86b0c244fb54338c0a50c62d0844ca85f0c1466152138c46484aa16c303143150ae2278470a85316842ec5427860a331aa12c309135d464e2139192a8470c146695421861226c2a0fc38b1271507626b84d5159d4f7626b93dc987f29e426b8c3e9b8f371c26e8b0a85870b0c130541b89ae29faa0cc5f105bd505e31185210c01505607785e8a827504473084d1161d504626584d71605231628788c52751092e2fd85f70495503e61784cb187547de06991f6a81b503453984d11859503626584d714e1502e18489b2a813451c314424b84961592298c6c50e4a0b7c9fa8530a80f0c0c64c54058e561502a01c30912a14fde22c93f6a8030c1464753ff89ae1fba9fec4d516114fee90383faa7f312945f053f788e21c6c1a68744a7eb0d7c08e8476a7e7310c26b8a7c9b97372c56984d5161d372e26e84d71b954fc69f884d509ae2b2a9f8cdc309ba2c1a916c623245937369f88dcd09ba2c429f8c4d509ae2b529f7c2e30e7e1cac2a153eda7da2ff426e8a72a7db135426b8a6aa7d72ffc26e8a74a7d311649f3c05927cb015423b53e389a230328dec5a7275246f497f4df59bea132c2688ada9beb37d426b8ad8893b12749d453e1a75246f49eb53d989b64f629efc30713314f762658afea7b7047416f53d9899a134c57c53d78b4e183431853d5860a2d5a9e9c12113454f4685d8f58a79f187417d53cd89a62a329e5c7690e7215029e4c2cf0c2a191a9e3c5130b4e4d7a9e2c4d71c114f0e26b8c0ea783135c70553bf848e0be29dec62305fd4eee0918954a7730c1454653b789a629ca9dac2c90bd1367e26e8d9ea76713745fb53b189b22b2a9d7c4d914d54eb620f859b0bd14eae02880a6928f0d644a353a98a26169c2c053a7859e0b7a9d2c41701a936769d28d9d1586135456d4d9d89ae13746ce53a589b2134c26d8ac8a7472b9426e8da6a7431b1c16f539fa28e1c629cec35b0a4d404e800901303663daa9b1c40b26c5357e246849f1abd4e6e1f6840b08e2116c22c83dca733125431453978816112a9cac0c107b94e4e24e880ca723268c1838bc8a71f0f7420583faa687024401a812f26854e361828cd6a717042c097538981a60f729c3c031004204d29c2c35b07b94e0e31082faa703187c2b2537f8b4246b20d7c1d9035d4df610f853aa6f703ec22553798e7a4dde3a685d8a6eb18342d08630a6e7387c2d08e16a6e3167c2d38d88a6df167c2d38e82a6db167c2d38e18a6d70494091896aa6d3124c2528d44a6cf01641c0536588724d8e20b85e8a6334c640cb53618b3a38729afc38b0a814d7639f8586a6b71c6431486091855363e20f83fa9b0f361c6c753598b4240f61c5903c890304ec24053578b3e46b29aac48b1b214d4e3a0877b0c654d462d092fea69f0c14664449da58e468224dc1e50685122624d849d0912358a9a6c7650c514d2e24d849d17e507a606f81e8856f0a2c15b52a580b24a92986c1e102b147260e691c88ccb017c332506187464c3249cc60d12710ca60749060852b0a541944757851a1d5a9a4c0f70eb9192e071864a9f2304147c848c181fa230297ec2a125f94c160eb9304a56300fc95852a7839e4a9a900c16d24011d6620287588eab0a5c3aa518d87fe463286fc1dd21bd41ce0ee90729fb300fc7ec490d83a6243204dc0d901354d1e153917a835307740d45149854a452287ed10321fa0e8c793534580a208ca1edc3db07b211649a1c34d08ed4d0629f86428e874b241128742a677021404392caa673107415480d4a5a308941424743a5a21d0a99bc4ab0c59444630486288ccf0cbc717430f8cce00040079110847b0c3c11e533581c2190a986c345007a0b9c98686510dd2472c1c880b5047d4c9611f91c300dd4c6e2ff82fea633055c9428198a62f03c40525315882e0aa42c685cc8c870c3c321530d82ce01d227ac41d03c618f427a49058412241284ec055026d3e9626684db09b22b1a7cac95912aa127c4b447a59f2a3e9484e47a18f721e8424687a4a60f) (ReplayFast.packedGroup 6 0x49f4546527f8b42150c39c9524a4fb092458482350a16181455a94050e321da439c952f0a890d4630285a70a861cd4394932d044a295a0bec5f50bfa17ec5838b0f0fbe20c41af835129422c34164856f24fa0914293927f048e0bf41a1814d030a05f423980350912295c13980531f5d49fe12c82c906560cb4178927f03f203549b185b32292165293fc191032e015c93f527d85920bfc130818702fe0134239927ca94317d42fe850b0c0a14aca9087271612450428e82491616528417d553383e654c61968342aa431684295872722821ccc9a8854328530c6c11a82faa5ef1ce43bd51278c5e15d458695212a462c3c2b58b0925ee142c28b853516161724893940526d246ae8d59392a80b54b455a5127956a2c345878605088a2b24213942926d2449c3a783a128094bde2b58b09156a2c3497b95311592109ca969368aa6318149768adb093e18a43b48739127254be1c58aeaa5ef15ac5848ab50c0a144c585952d0c521da43b0864f228250a497b8ac8a853109ca1452f7a5da2b6c26692f715f154b624a8aeaaa572a34a94c30514e5227644e8628aa4f12548a15523aa4615dc5835523aa4615e458655238ae22c24a9195258ef64dd2a91c5a10a1a1cb439c864f0a5624e42ec839f156954862d0856b1611547e9a891f11229547602c8fbea66b0a3499a524781d2491a918c05b2461546e2aa84f2aa0f0b9c8eb524b81ee018c0f1924aa7ff023c15280d484ef10141a4838e843709dc139821b0b21429e0889072a14b03dc28094bc82634aa477c8ff5214e42942378130904f145c2c9430190620c0441393feaa0b019c0318019004a0b2413085750465209e413950510620c14a8355158b62164aa83d0672a0d542e257916090ff209c43f950b20ce2062a85c82710fe1e2c183950a90ff419ca87887f0606545243fc30110fd54660708072aa2f0c0c43f551586021edaa89c023003204ba3b6c409040a1db2a88c31b0ee5543e18283090f1d54361688314aa170c0442050dd85ca4372241c2e70905542636a8312aa0f135c3e455059062135c3e155038ed218a2a80c06700ca24762fe85f505fd219e168864690630c0448e8867060a20c2433c06700ca219c17c8867019a032419784f6a9ff008c00c8136a7b3450431a466d8b1a107401982d504360f742618601282e18dc33648db8c1a236a194c29106510a560e682948eaf0b9c3ab4df5a7b237d2958c0db25612436084890ca9fb187489f51d380ba474a191c1c9064515b601f856ca5bf0b8c921520d8a7e4c048f3823e8edb14fc3b68fc899830eb401e807090f3012c8cb487590ea21e4906850909563302905c609093218a243cc8750a02458243acce7241621d22e3c61f0b8e18fa43ad2df0a0226dc90692df10f221d427394fd06860b04274924ca9fb0ccca7980f726314b7e96f89b6a9f746242f454f980ae0df296fd20d0a1212b4660cca709c61334660520581f64812906d20d0a064b7c31654f7895a11ca96fc619241b339c0fe920c8b7316e496f54f585464beaa79c33306620352a78c2c106851dce3b98718a9df033c06885cea9db164c8a48564a9d7022c04883f8a9d3023404884c8a9cf22cc95083f2a9cb053417f54e38bee17e408d54e19f7e132245fc4cd09b222faa69c14f032d43d62fe85f505f9157e2af8600a18f116422e91a89c974c1c725428384d20a0a339c673024d43061b983fa9f8b0dc422d84769f7f0244a694faf9f5e43d47e2827f218d3ebe7d7827b05023efa7d7cfaf04fa4302a6fc40f09ed53765ef8c5718ba2d1428982690b0d536e14e82a30b25536614e8272a9af09a418941d983b2054aa6ac20d04f11a5634a817102be3bd20edc1db2351534e1a6803488a7114c2288caea98b53145a154d186b20f5a105c47708f217dc2ff845d227a12b410594cf85fe0bec0ef8152a92b02f4a4a4d599ab21322a61c2af0ba5443ea618baea2170f341f94f2f9e5e442c1d1910ea99b517426454cb8c4652fc3005449a61a0642a23d449288d532617f94c7822a1802a62cbdd04d2316aa61ceb104d234baa5fc2d5297d53060f08196a8ff02fc06085d2a33751fc8cd54bf85ae00d2a5ec40f088d246e02f891aa97711548cd54b98bfe0beaa5bd45b0c5152d603f8260a967127c67954b1884e44d2a55c2d90c010c3e030830e89eb13d4a5554af8c3a52b2086c10d021e1802a4bc605292d52b616b82faa957078417c54a984124722725c6071c95529ea5494a70942122c50b54a99be6282424b8d54a94f359424789e2a94b167c22654a3984e12545f854a18636130283ed4a120fa12842478d62878f0fdc95a83c7045537b624f84a913f1357e6af849f091a2d7a6afcb77092a2d726a7cd5f1a9e12546f654a19be2281c24b8d52a0fb27842458a149ddb41f477683a720f1527e1828c749cab18143048e5499db18143058ceca93b0ee42c3549b86960e622c0c50f0b014b6e2cf92db0e3152461b49490a9331154323535f8b3a4d7a9bbc72926ed3f367e690caa8db51b414354978c1e184465c546b8a1e0894167946aa92b030427c5493a3722452a48c3671a81502e21f843701a94d3e9a78c3aa7bf4f7ca058bbea7bf0c149ef548f997e0c14617548d823a11ca456c225274222b28e8c51f23a150ae1af942aa917307c24a8be8a913)) (q (ReplayFast.packedGroup 6 0x3f0c7e38fb3010a0714204829b0ebd04c609881c5056f06cc0f681a30d021a2a098c13102de15b2135c537256d086614891b306510576103827b04d504a67ae8f570d4a3d6a082c10302b90026018837e8007079498e80f70a1212b402680eb08de11a4255927901ea02f405f84fb08c60d0c7f38003001218f4336833905ae046a004c5e90012071c0b191ef03de478434886bf020a04a47ae8f6706523daa094c1b1043104167c98f8b06523e5a004cf7d1eda3d447ba8f81036205bc2eb89668007118c026931d01ee03ac07a81e50a1249e4234846f095a3f9c1a184ab018202f405f806309f6000c170833909c618ec31e85e90012041413986731ede0adc5b981bb007e04a40b781f082531a3433a81290606049a15bc05d038e0574332808303ca06cc8098ff51ffa3fcc201953a820b079427d8463040608541089309020a071c0ae86731ede19940d990131fe23fd47fe8ff31ff6428c20182b68ce70fdca9c83c68ccb058c10cc969060a253a0aec1c702ba06ec01f867303dd04160418fd7037600fc43c81c503da1a3433a816f024d002604181e5068604040088665042a084400440038106118c026931d01ee03ac07a81e50a1249e4234846f095a3f9c1a184ab00c6086408080110cda17a4332800322920834004c0091fae041443cd5292089002600480831fb9199605c9343006a1324a4a863b065e0b648f1400380120404041804d01ea03dc05c80630066199431d8879042a000c7eec1c70206041c7fa8ffd20023fbc201828123e5199606080bd017e525419c84c905aa505ca9c943f0af5000e008800301063f5c0dd81052092412c33290468cdb02f405f80b9009a018c31e9495067213241a68fbf297e091433682ff0bea3f7210cc463009a4c7407b80eb01ea0794284927908d211bc2568fe70686030405e80bf0172018ca9a834d043218f419c94bf02363efc91682450cda530c2c48fdd84ba087210cd31d01ee03ac07a81e50a1211a42378463009a49e42568fe72a6a020c1a180c1017a02fc05c806309f617a47ee91852292086410193090c760ce4a0b952b2a6e3f5e7f48fe51fbe3f5c7f68fdb0802409c0e2853f0ecd3f761a684fb08c654e495a84e3067252fc08d922d2a56020ca9b8fe91fca3f7c7eb8fdd1fda018420081c52a7709f48f9553782de54daa9cc5930bfa149408d9342aa6b07941a180bf09f60fdc26494950c7a0cbc2f4821b2a562dcc0dd92199516133c5424fe783ca0d0c05e80bf09f606ac0d384e3098e00bc0188101022e0ce41fb827306fe0b8471c91fd28fe17a4a9a952b1fcd47860e392189fcf47840b78b739fd23f9c7ef8fdd1fda0f942eb827d16e54786a9b8fe91fce3f748f08fecaa6f15b40dd895512ce256c4b5919312c554d6a958f7d1ea23dec7ba8f731f02175c0b7857f147d54ae0e38163243348640a1531d83ca435498e92a9247654aaa97d3a10ae54c760f290d5095a142412f931caa5b010404c531d80c60d0c98e81e32a5a54bc195845d02b2064a98ec40f00c60d0c0f1952d2a5e492c22c8193263a0cbc27c552f88da078c974952d83c6103ca9683ed2a5d54b60f1840f2a5a54be26484f929e618f43338382aa5b103c8a784490aea4fda851c2e72145437617390dcaa5712b40c941d982220762a94c2dd02de06ec4a7552582ae055405e927aaa474afc1c8800f801e00543b35521869a5172a76ce23148612b474654a18bb246342c0547b8b4a18c2a02c10902a94d8e15985de8c8b115c322443187fe10c295bc05904654a3e30385a70c610d6e2fd84c906b6517293fc41507ad05f60be8a72a4fb0d9c24f9165a81214ca893c5a1251e24521f5c8db05c6547a1a8c24905f105f60be8351161a0fac2bc8b0e88eb4adc2a043eb8aea2c1c10f856f156a2c2448a8aeb0e5a12543b491a086a30d445878305151a087c12983eb161215ac3118b07156a11d42cd859f16162b6e28e92af22de159223ac6050c621ddc3bc877b0e521d9432785330c520eac2ec43eba6ea1de43b2940523410d4610f8571161215dc583817f922a1c9c8a0937482fb449c583817d02fe0d4415982c708ea2a345398a57161a0fac3a685db0b3616842cf8b091616188c95787dfa2de53b21f5c2250e521abc2b9932d050e0d7c585809307d62b2423dc3fb08960f2c1fc4351a24e2c1ca918b0f02fa05fc586847b2a560984583817f2a460d4418d8aa314e62c3c5868605156a54b43149357235a1d8c585859b0daa164c131926c88f72c3c302823508f60924584850d24fd11eea958b0e88eb548ca948b0e82ff29cc1649523161e18143ef8831060a0c24546895f0ade2c24a99817f04c201f41a8831b06562a8c06a84751616169c9a9826914ad0d4617c9165068505fe16495330ade2c2428687df106208d4123824504b20d44585817f06360bc423a80d503f2065c8c284870b26166c8d64475a6c616cc2c8417f868607e406a91490b66164a0bed127160e548c58787df106217ec2fe85f514e60c141848a8d12be05f493e82ff05f6053c1958aeb15460b4423d8b0d0592098403e818702fe2ad406a8475092a4d8c52b8a5b15b63f341fc947a88f717f457585f505f60c6c285847b161214745859357092a2ad223dc60526a24dfc3bb87790d421cac23d8938a4fb548c5878a73060a) (q (ReplayFast.packedGroup 6 0x3f764c9895b024a27e210cc0e904313f5e1688fd584d20c5a7e3c51d0b253f0e76786669f7314742de85929f6b0be47cfd4ad24450d661ac84c307b93e3e08680349f170bec17f81df2992054a50cca1909a2257a7c4c45908e63cb691d84c89e2f3c4c1d490cc9df3007c9344ef1809e029a774d421132d3b7e07982009db70dcc2384ecf883a53d23cac7950a653b1620e8415255d244e02d891297b32cfc5ec826918a1244e02e80611ddd23ce7c5922a91c354cc1978e2f068607e42dc48a9a51a463a3f3c883093e50223eec05708e11f3e18f82d306251e0e2d0860d08991ae621e83f28d2717dca5c468b88124d0233ac41d0b9919ce15482748b5f10341cd443383c215b427c832b1c5d0ef61de81b703623e7a1decf8f0376425a04bc0971ec50eee3f987f70fd650cc3f342b79abe2052135c0f7229a00b406a832b29e1099e7b48fff03664042082cff90366402204bd00b03663fea00bc931102a0894422400381b6000c00b846f020a041c04b41ed855e173a083c16302ea05e477a409783ca036c00181bf002e041427d81f10d1a1a2c32f81ed04ce09ac2378509081e1a2432a923b012e041c02b82b7032e04bc4a6802f1f62024c7d783bb1e1a0ea486143bb84fa23cc1d490bc856f079406d8003037e005c08284fb03e21a34345865f03da099c135846f0a12103c34486552476025c0838057056d0e2603083890df50ade0cb8343025e0ad6017918483d300bc097410788de142407e840f023a0d7c083844906e6065c4a9894f12c20b4448982de820f179c2844097808202641ef809701fa4a4204bc04124ae020c15a81e9012e3be47968f2b2292041c1a493031e2d0ad68368ee9075241aa135c1e5002e11bc8e3850884cf036c08281e5002e11bc0018197037e25520f6c1bf03ca005c237850908da015c04883ed229e0d3476684e509c607b43c1837f081e099c2fc812f005e06841a19185104e49d41578443067238e492041a18a2e0682133c51704cb043409741ed83ca005c23780db020a000c0cb41e9808201ba093c5c104e2164a082c1e5002e11bc284846d00ae06fc06d800309f6019408481e1020a07c4345865f024e02441f6834d1f7e3b342929285297e180417a83430343536c926412783c211b4093816da5d21322093c46f0a1207840848065083e015c08e812706860acc09781a102da166c151924d0fba1f1c3e787eb05a217743a686c305be133ca96416d83c2103c0b6931883430784032840f231217941c1816d9c5e13e2093c46f0a120784084840f00ae04bc093816d06564a1204bc04124ae238404b416d83c20194284840f01aa4c641979494824f02e41358382820b04240f0809d82b6054a01fd30904e5005e00b816f01b6000c0df8017007e118c27d8105013a07947be81f10d1a1a2c33a865f024e3e4404c810102da14049118ef31dbe0f948398ef082db14247c48fb91dbd027627d80db002e00fc0df816d03e21a3432a806e802f079406d80031efa06fc00b81e9013a49e401b81a102ea48820d0c1c5038e1ae40ec88791fd1027606d8003037e07947be801703d213ec04e8ec304ca0adc4ad409d9db249e476a840100c2036c04181d924461ae4017801d006204040e281ed0d161a24340865f0df60684133809d012e0f7c02088a906fd099e14482670ce5099606d8003037e07947be801703d249e476a838b1db21004030808309f6071c0f6868b0d121a4c32f86fb0e1209944b183bb0866026404e8041056a3b2412d8ece87771e1c3c18ed907be0f942138ed712ce0d3420a945d1ede16bc27294fa84cb04ec15b41e989f625540ba8ed9056e49e476a840101b607649118ec5020207140f6868b0d261a0438481a3085e12f41ef83e51dae05de20a8f6e802f036c00181bf03ca3df400b817702ea25520bbc5011f723b6c761816512a9005e00b85011f11005e8e381e501b6000c7be81bf010613ec7da81c503da1a3434586890cbe07a476a80370132025c1ef805b038a14042078fb908e61c6c81d8fe529a205dc083903712ba0ef41dd80170df6080c132828904e640a20f4c0db037e000c0f28f7d03d214047dc8fc283d3036c0018fb5038a036c0df84fb006e0ea400181e51efa14047dc81e91fd53f0e76d8ec302ca11f44ad4fb98a020784239845d02a53ed68e38ec51ff60ea42808ffe9f671afc15c4fb18a724ada7cbd30923093e2e91382b89f1306a42394f878d1e07ba135c1e1065e0cac135929889370c6c24d4f81817a03442244f7d895a06627b6c11502b13b36205943c96e702544c24879874e3f92004c01d00111ae67fd8ffd074e3b12339c2731d9919b60ee81a68adb07840ab454982de0ade0f288b520a509ae0638131a64e13e2022c2f10685000e0f2835f09f6118c035804d263a02f407b80eb01ea142493c848708d211bc256800303b254940a982e105ae00bc018810106860cbc17a82f1230a5254a6484bd099209ac29a837f07be0f449ce853d0a9204c4022866d056e19cc145856c8cdb07143368673a13e54a47f9466d838a02c42b6c27d05721aec35c91ff0cbe243c9588ff0808b3ec4332856d038a3e147c48f531f0e081413d80448ccb021c0428f888adb15b47dc8fd51fa610043af456d8ada1d7c7db8fb500c208622b6c40308123f3a098c1311f16) (ReplayFast.packedGroup 6 0xd5c7b1840508123d947b585010d3a024427b84f11eb2188426182ef055a180406a88ef0b121564220867486af0b8493585af072a3d8429e862306ae00f417793251eb10bb60c382ec8dbb449434ec06b016602d41fe841f029a053c0ad82e10d3a3d7c9e88f550332140427b862f064e1b7432a91ff0eb54f46032870725a641cc7b446fd851a0a4c7ae86fd1eb51a760a7806507fa10142048f651ed6024431e927509ee14048c742ed830642ec7b3869d1ebe0bb417a93d11ec6102492b82af1ed54f461ab914ca31f463c0cc80f721763d9a8e1d16f1ec9463e96990bb88020ffc2018f631eca3dac2a788b28d3b1a7407b81988d3b1a740cc5073815a02d41fe83a9080a10247b28f6b012203541548f5b041208e48e180768d3b05340a7806505c20ff41358f63080a10247b28f6b0122035415682a91eb23d6c34e90731ea51c1e0c29222831f063c0799228835f01841ff808901ce06bc1d28f6904be3d748f386b723d61bec8ff90ba8d6f070c0e381c51ea23d4c0c3811102a506be073834900c20ffc044806304be3d748f386b70dfe1c1c8f581c9038e07147af8f511ea604440d7918f26d73da40c39222835f02341ff85d50bae3dac93a86a70afa0f1425e81ae8d6f479c8ff86b70392071c0e28f5f1ea23d4c49e82e105e23d648d9cecb04ba3d5a35bd1e700c202241ff80e70df61adc159834923d20e4429e81e504320afc7b5936b068542ee1ff808904ba3d5c8d990bb1ec546ce939853d0aaa4f4285dc25d1eae0ffc04486b723ce09648d98f591ed64b7c85d82bf1ebe14f49b5c5d524e1479e1469026886b061c7b4438fa3e6051e20e8f6a809709ec7ad40138b364dac1c78f5104be3d74025815b204e0a44204853f05ce08fc34f86a30aa61bc400981468097012c8a893dc809703cc86a8f6126d6012c7ab8435204f09647ac4435a0b214fc37791bf1fc10e3e7b5936b01e6060c86a8f61071e3d9c12e91511eae007412f825924ba3d747ac902705c241648f38eca871f4e747b5840926d603cc0c190d51ec20d1490f838f23d21c1c0e985d701d210d427d8200a6d74dac9e98f50a6d74dac12f840f1eba4f768d98f66a7a7074c0c18153003a45447b391b3273b097c7ae51c1883a4dac7a881d323814dae23e8f69031e4994281916725f212d28e0c0f30306054c0ec8157111200747a982e105460abc15482ad22a23d747af8f5b1eb23d9c074820923814d06079806325e14cc60718072a63f0cfc7af521f874e0e941cf8eb51ed249947b051b3a366487a15ec27b05794c760a782fca24b45bc7b14917810e245a262c059038607240e381c51ebe3d447a9840f0a020194046811109ee13c449e863b098a0bb410891249fe308fc3af91cb00023fc200ac53f081247a48ff8391002a3f22981d2b1256b097475a52b181d20a6c945c3a70d153b361f68ecca4d3078c207806301ee4b34157863d24ea02442f0928aa4af10142008f651ece0244925524787da3d82916c1cd098e3d4a3abc7571ea1429e8538f52a44f0cf47af81cd039e3d4c8538f50a4433d7c19e8f54a43f478475a51f39eba478614880e9074e1a2c7ac85d70802094c7ab803b00e6196c384924709aa10d28d9c2910bae03a412c825d1eb23d5c29f8fe123fe1aec15f438983be055c042819b03be01948d98eb5030e060c7b48f55074a07147b380f704ba103c12f92cd1eae09647ae8f5b04f63d6414680e524b6243c1c486b6a367077c1d483a3074e3da47b08f67081e140498684f709e200740188113022a18ec300853506fe0fb42645125a3c600d282cc53f068a10241c9454d8a9a4c7a7bad2e908e53d2e06a85b91e7f103c2f44f099e123cfc1d391249e130e7c1d18f4a9b7313446dc4ee19dc23c240b390549dc305ec7704f719ee209fc13d8f749ee33dc413e9058a07f428c504496d92da40fc5298123149540fe08f8121166925b64ba894d024a25b27cdcf9b207e0f9c7b34f9b87d20f847b2443181c63e6c218518f880213f41d28434a28f015c09b443187c210c2861c96315be048c53b50a3a6d64f4c53f509f977a2d341128cc8a12f045c0d348b996ba136c52748b5916a34dc26e8ab4916b135c26a8aac8a9322d42a488b8a0270d044524da189b613746d048d383fa0d0a416c4bd1f3a1f4a415c82b091a20b23ebd3270fae12343ec47a5824a404a133c7a504cd22fe1b994ea82bb03a40ae48bd917e234c26788bca11f09fc13e90189e1b4cc47f74ebb9f32423c0db90028f57031c0619327095613c204bc7ab012d3ae675c8f0d1d6e09ec75d4f0d84fa09fc7864f238122023c2cb4f0b88de0e0275cceb91e160a047914f07806600c416c4d0386e63c1c9764aa39a062a8c2698a9e9a07135c26d8d02a0d700c422f90538cda1322825d40910d52c3e57284d3161d340626b84d315b92a8655084d1099a2a7a550caa109b6340268ad04b1a2a135c550504b89a2132c5514e63960a135c731504987f60fdc1af83b9101d411e26a84dd15454116047809123f939769ee8b0b09a2397281bc4172481026e90f809aa05308d41304989931226ac0928950a0230f2c2c85009849215ea7ffc309142d3fee8a389149ff3131c8b343ef87de03c420584489feb46e42954ff382fa2c427f8c65100dd3f9e4d0822514653f7e572812314f9))))) (q (q (q (ReplayFast.packedGroup 6 0x55a055c289214a3dac01782b50156154412742f38386050c0a5847d09ee3da428191de81570b5c17090a51ed6157c15a80ab04ae3d74145828f1eb63d7c2c582f105e618047a881191ea6458c8b4c2591d69458e0b391d5226f00ec38150a585223d7412b82b4a0e7059c8ea455f856a157c7b5829704263d6a2afc41d056a0a240118029005e070c06a82751eb60a2c7ae8551059617322acc5590abd0ad67ac82991ebe0a4c15a8f5a913718e42c586008e0b4c547ad46dd85aa092ca0b46579eaa035c0b081c705c2070c36e81430aa6195c915870384a63d5a36ec101034e47ba35bc15b03a109ae135835384ae3d62135c25f1d6a14f420080e300c2070c29f8f6b083a0a8c2e692710afa3d7c135866b01aa3d6c046820923923d4a135c29900ca3d440e78fe283a34e7412e8f5701ee103c0ed8f6300263d5407291e704b23d641358f6b24d217847af844b03924b7c27d81d084d7004c7aa820501ca018c0e18fc90d3e47fc34786bb24b60afc7ad9433259a13ec7af81c903dd076e009806303861064839803100420d2c1a981db22a24294135819283b7097c7ae91e700263d5407283531eca02241a58f6100623d9c1fa8f9b07fe1adc7b484fd075610bc44d87050e061bb437d86dd231a07147af84bd03b63d4a35bd1e700263d5407292730d6e153c2aa8f6b1eb2175c02f86fb23f109ae1358158a14b0fe4852507388320e52073d1bf1209038e07180e728d13e1e010807e8cfb09cc7ad41d19f0e1a7a0e1c1c31d6a41cc7ac825f1eba0a340e18eb500263d540e8816322d107468b481dd1ea6078c7af90731eb20ba490e867d20e63d640e191b31d69070e8b19169226e41cc7ac82e90532070ca7881d11eaa037c7f154f18cfe46fc8398f5905d2070c42c924301c23d5c12d8f5c8bcb1794225534185da3d92839d34129e23d5400981d320e63ad2a78d34103ca53c475a825502c63d440ef8342a9e305d49a0d34124f5531e06880bd089552e607280e128d33d540098eb4a68309640f18f5f04a63ad40f38f56a4b70a2c13d925aa5070384915527b84ae3d720e8c1d303a23d448e68f5283cf038414788f304f6079a92ec39b1ec5477e0b18f54a38300ec7ab516983c23d428b1c1e31ebd44de0ba8f5503a641ce0b38f50a04f102420391c31ec5213e12b83429007079412883428da349ac7b043598b260d622d2c1df02b1075612c825704a6154475a8f5d1eae00ec0ea8f63074e4cc43289203083a3d7415685cd0afa09b40f3d1491eb5075601d8551083e106c27981d51ec215f41d693310ca2480c372826d1eb64c547b28f9b07fe0d1c1e041d5855a106c2e6418f83de135c0f3414984aa0d0a074c2e51ea1004e0a48f63002603a47af4149a04e03cc12e8f57046a16947af829904be3d7417192df0d3e47fc2a986d10d76063c7b5880322e23d6c010827b00fe458c15c81831ed241cc0a48f50831f09747ab85a51ebe4b7c8ff86bb0d3e1b442a9825f1eba0b8c11a83291ece07547a8818f02923da20eac25d1eae16947af92df23fe1aec12f8f5d06523d9c20681d303064a0a0a4cf5f027605ac0e782f9061a0524282913681d309640748f588027004c7b582591eb210740ea45a5883207520c7c1cf051e063c75a80e11fc6059c7ac91df0dc21afc19382bf0c5e17548a48f5b010e19241fe85a51ed60ab42b085d09007106c0798063011e0aa497842bba2f63d5a074c25d1eae4b7c8ff86bb04be3d7414c80131ed603a47ad808f05520aec068934085770aa404780f300c645a2074c25d1eae09ec15d82b90baa03a48af8f6683ab03cc12e8f5700c607544278f5b04be3d7413d925d1ec6004c7b582af24ae03548e08802a4bb018c079884f1eb609747ab825f1eba0a4c102823503aa497411c869b23da09b493d8f6b0afe470a93dc2af22e2106c01680d4a4bb0b840798f5905ce3d4492e818324f5491e9238448a87b034c067862f09ee13ec28285011eaa3da40b281ee90e70a947ad8087053e3d741568f6b00ba0a2406980cf01d2100c2eb86710cd21b8c34085ab0b5a15fc3178f6509f212f42638f5323de090618881a48023073c02e82e910e647ac8fd91ff00220902439c00b001a21ca8bbc5d701d20a2415582a71eb23d6c9818f57121e45dc15e4d0f85120a7c1508f591ebe082417482410cfa343aa19c5d50bae112c7b354219ea20bc47af540985e205649eec113298d4f4e103829304750bae17582f328d14f467b288b31ec54c960ad816125bb05447a8518f8cee463c17082f11ea2059c0a4518f8aa244ea85dcfe31eb141ce7b380e92739178e29e85e30ba103d603180f501a9410e1d383a91ece23be2808f688eb703f47b380d7018202f47b092dd19820eb4328865b0dca1c248c6842f097a13ec27846dd83920a3c37d469d9eba079403580ff0332056c06b90e3245600147ab84c52086094c7ac42ef834e3d4a176c58d04e909360a7806502b60b841fe82ed1d6a0bbc7b4918f049a3d8c202840920e63d947b58f5901220ab406a424d87fa0e6c03282ed05de066485d8f671d6a153c7b584071eca024436e92b3049a3d62177c2ed1d6a02b405a83fd02b60b841778f6708020ffc2018f631eca3dac93588b31ec214f42b08cc11eb219448e5823e85df0bb475a80ad016a0ff40a7806502b6) (ReplayFast.packedGroup 6 0x72c055805d0ce50a560e582a510e63d6c7b3943d05290e5e15082a71eba3d6ca5c891687133d7c9668f5a864b017c7a880230052070c94680fd1ebe48fc1748f5885ef0b9c7ac42f588324a02120c24100e50ad6a8c8241800a08e2074c05f01d1044634386e12545017e01882f51ed60c9402f929d1ec5017e12082f51ed60ab47ac82af1ebe0aa47ad929304820bd47b582ad1eb2017c0888f53055e3d7c1548f5b062208241518f5d29720ad4069808501560404018869b23fe47b434091eb04de0694202857d05ed0c9617a8f6b022a044c2a642f584820bd47ae82a1053a0a7c7af8f5b1eb20c9434d83890a7a0b8c4824389864a1a6c12082f51eba0a7c7ac82a11ebe0a747ad83891ec60b8c3aa43898482034c1cb432582223d4c12082f51eba0a847af829d1eb60c4414f8f5904120ad406980ab020200c48f6868104de06942be857f05ef12f41ee8f6485eb09040698115022600c417a8f5905ee3d8c2b1839c85ef04040888f5304820bd47ac82ab1ebe0a947ad8311056a52e404280ab05ee3ad402d8409016e1a140d284bd0dbe0acc19282190c5e3d9c8a9834285ef090417a8f590556004ca2842f5806231b402f94b9056a09040888f53010a045408980ab006219bc8df82f51ebe0ad40888f53010a09040698031072a43c217ac0d3054e3d6c1048fc908690ad612080d3017e04447a98115022602ac0188023005202a40e281cd1eaa3d7c93a801325fa0aac7b58eb51eba3d642a58f630d164ac41d483a320863d9c7b48f61297a06141f684c90865090601882f704820e547b1424185ea3dac014802303860bdc06a80d704823d7c15a8f5902223d4c055853f0812155c7aa81c50711155e06b801325a612fe90f868b1d690bd6014802303860bdc06a80d704823d7c15a8f5900be04447a98085022a044c05580310b5246cc2be91c91eca155c17a86bd0c02162c19c8f5b05c208248eb869b23fe47b437691eb04de067c25f42f58386090417a8f5e8aaf070c089811504823d7c8d991c91eca14f42ab91791ec547262c482f50c0146ce2d482f704823d7c08a81130a9a530a8bcc0290046070c17b80d501ae09047af82b51eb204447a980ab080a0e240e28f5500264b4c90f86431d690e2602f80850ebe19bca9182e1237e0e2238fc2e1067116a6120863d1ebd12fe2be851d078a4a741a48f62886b152c7b142f58c720bd419c42f785ee0ffe20c8f6285ef103c7b382b51eb20bdc1ff8f5b028e082400e8fc90a7e1a8c3788435069210547b242f781c60bda1ffc3fd056a3d640888f5301560ffc0e28f55083a106420780131ed63d8c7b38eb50a7e487c32143ff882a0ffa21ac3fd01820e443a383a51d6a10d403f43ff82223d4c15a8f59083a00bc13a8f651ed60ff404280ab00be19c438091eb23d219bc38f857d0832103c7b18f670a7e0d242d58391084e0f02120c5a9083a16a408a81130a9a00a401181c301aa0ffc34285a90d5604447a981cd056a3d6408a8113020200c401786bd097e3d948d9827504563d6c25e8240897f00c42d4929d1ec61aac0888f53010a02ac0e682b51eb2017c08981150052008c0e180d50d7a19c438083ff0d0a0404017834922f209d47ad8311097e06928bcc05f038615f41e284bd239218042c59178a39318dc27c51b380be15f42c69179a9523d6a35ec1c3253a3d8c2008f670d7a10147b246bda3661104221945d0b6213da1ffc5a90d5604447a981cd056a3d6402f8085022a044c05580b70d7a10041ff8f631eca155c45946bd8062044c08a85a902223d4c0e6808501560ad47ac805f0d5602dc014802303860ff435e869f005e3d9c9268f5d057e17548bc8f63080a3d948d9853d121e0bb61768f5aa36717342e88589231b18dc30051798aae4a72355c0230052070c06b80e301aa10447b345a9804600a40e1855b1ed616a415a8f5902223d4c04281cd0d5600c41cc90f19ec614fc87846ab8812101c9e845a99ed60ad47ac805f022200c40e1853d0d56187c31181570b5231b47a981cd010a02ac05b868f1d8a056c0e680230052070c06a84f709f607ec0f78f548b5304447a982b51eb202ac01782751eb60b8c2d446ab9ed604447a981cd056a3d6402f8085022a044c0558101006200bc300851d04ea3d6c10483110d5609bc2bf8f6522f202dc34281a5097a08aa8bcc03118db100c2048f67229a3d8a355c0850156040435591ed0d0a19a40d28409080e12f47b191791ec916a60e6805f010a0c444828c6d0d3e47fc36f91eb0b520a52339c66f0dc2499a15ac0230052070c15a855b81ae038c06a82f7881e3d9a15ac55b1ec601840888f53056a0bc47af81cd0226045417b860105c20214055918d1ed646cc7b384010cde1b8401792671eb6162c33951b382223d4c15a82e105e23d7c2ad8f63231a3dac01180290386481420880d501fa01128c6c061039a0214055802f081219bc37092670cf9458e12c855f1d69156e15a8113022a0bdc30080310ab60e6215ac115022600bc12782b51ec6158e2ad85630c010ad608a8113005e093c2ac8f6b056a096475a840f1ece157e12b91f2856b45a401480230386035406b8115022600bc12785591ed6102403081111ea6021405582b50abe429689b91b08abf00a401181c301aa07147aa92d325f647ca15ac1c302b6)) (q (ReplayFast.packedGroup 6 0x17c7a880ab004600a400781c71eaa004c9598eb525623d9a008c071000e3d6417a8f6300be3d44055814501ce09047b5853f00223d7c15082a71eba3d6c8bb890f1ece1a8c378930120b23d948a78f6081cf034c03880071eb20bd47b1805f1ea2040405480e329723d9c7ae832505460a740a58f6b1eb619fc29f80e6848301c40038f5900be3d440558101055e0aa47af8f5b039e0ba4922414580e2001c7ac80e91ea6017c7a880ab0202131c7b28089028a09047b582af1ebe073c91c4241828a03a47a984c71eca12f403880071eb20bd47b1805f1ea202ac29f80110dd63d7c2bf82a71eb50516069807100be3d4408080a901c652e47b38f5d064a0a8c14e814b1ed63d6c33c86ed028901c60038f5905ea3d8c02f8f51038611f47b4807101c652e421a8f671eba034c280832505460a742788f6b1eb614fc482887b028901c617a8f6300be3d4423e8f69000e3d640558023005201c40e381cf1eaa3d7c00983931d6a3dac12092b31ece487c345424181a60cc4982407180be3d440038f5905ce09047af82f51ec6017c7a8847d1ed202ac0808071052a3dac088839323be474a120c2f51ec6017c7a880071eb2017405582e900e20a547b5811123d619548ff829f0716490c12092b51ead0a7e05580070ebe3d6214ac071000e3d6417a8f63015614fc3af82f51ec6001c7ac853f0b3603a47a98031004600a40e1808701120e147ad8f65082a131c1ee80d5292a163c9c04071800e3d640748f5305ea3d8c01881c301a601c404380891eb63d9415484c707ba3dac27c858f0a7e4e041c24071800e3d6402f8f5100ba02ac8f591ff00e23dac15491d71eb501c617a8f63015614fc11f4007800e0a947ad82ad1ed6021c055829f1eba52e402f8f5100ba0aac7af81cf0ce21c040a286fb0d1219bc37080d30202070c0388f5501ea073c27884f909f618bc0f78141064d05160748f5305ea3d8c25e84c70eb23d92038c007054a3d6c04380ab053e3d74a5c805f1ea201741558f5f039e19c438082ad1ed6034c0748f5305ea3d8c038847d1ed2140c18791671eca12f43ac407180263ad4003829f1eba52e402f8f5105563d7c0e782a51eb6021c05f80ab020205140ad922925a9001e0748f530232045c02f8f51015604040118029005e070c21a800700e23dac2ac8111083a093c06a82e123f6071c0e78f551ebe18f40ff84f680e301c414a40b782ce01da038c2591d6a0bd42af8f62800f0a5417a8f63000e458c7b5400780be3d44003813f028210d40748f530232045c17a8f6300ba02ac080802f0ab2044420e824f016e154c179863d0c420bf2003d16905ea3d8c02f8f51052a10d40558101005e01c400381c7039e48821c9c41d0c7a4c12187c4151ff101c617a8f63074e03a47a98031038602240008f6500e2105426383d70cb613c41ef870909f610ba003c05d23a619c492482e10de2001c127853d0e8d0a5621a80e91ea60bd47b1805f1ea201740558031004600a40e18f672566103c7aa80d5038e03dc75a8161052a11f47b4850109e212f42638f6501120d2433492490dda00f401d83bf1ec23d5c1ef92a4852b03a47a982f51ec6017c7a880ab02020514187808907463d947b084c7229d069698f8f54822300bc043808926823d6a07ac1630289003e95f800f072503a60d28f5f005203d47ae81110046070c1cb80d5052a3dac0748f5900be0bd47b18f510c7a10cc200925725a63ad47aa871f0e9110ce14a8f6b034a3d7c31e80f51eba04440e1871f01ea3d74a5c854a834b03d47ae80e91eb2017c7a882e9034903d614a8f6b01d23d6402f8f51039602ac01481c305461aac1cb80f51fc63ad21cbc295028d069608894b9052a3dac0748f5900be3d440e5808505ea3d8c02e80ab004600a401781c3034a19a433784330dda1b847ad841d04ea03542be858d1eca0d241e284bd292a18bc19341a585ea3d8c02f8f51004600a40e183fd080203547b380f725a63ad47698f54822352e414a8f6b01d23d6402f8f5103960bd47b181010062070c06982af05523d7c7ad82e90622044421981a5080a12f47b283dd0b8a13e214ac0e91eb2017c7a881cb05ea3d8c055853f081215342ab8f5d29720a5417483971ebd155e2a680d305ea3d8c0748f590a7e017c7a881cb0202070c14e82a11eb63d7c687831105d211f43aa82951ed21a6c07186811ece42640d2454d886a017c7a880e91eb20b9c14ac2f51ec6102402f8f51039602ac04280e91eb214fc3af40e9852a03a42a6805f1ea2155c15282ab1eb63d7c17284328aaf155c7b5808500be3d440e580ab033603a42a682f51ec6040401781c3049e0b8416b916323f6046c7b3847d08c23da4207850109e1155e042805f1ea2072c055805d033603a42a680b70aa6538c17a8f63020200bc156824f05c20b5c20e82f30c7a0bf22a6c2f51ec6017c7a88023005200bc0e183fd081210047b58f67055a481412780d501ee195c75a454b80be3d440e58085015604048e9864902c651a2074c0e9055610d402f8f510396021417a8f6300ba02ac2a88f6b04b210241298eb50df63d5c3288167245510d601180290386156a074c0e9052b52e493d40e980be3d4429e8f5f0aa23dac074805d05ea3d8c20481cb0156021433786e10df61a2414a802f0cfa10ce02f8f51010a) (q (ReplayFast.packedGroup 6 0x38c00381c32456056c0b3814a82cb3d7412b8f59019a10340258f6b038601a43358f5b052e046410480131d6a070c12d82c104763d5c3a991cb007602343288f5321c647740d240cd8232004c75a8f63019a059402585e71ed6095c7ac829b03a2096c7ab803b040a063c11d817923963d5432890e283a30d241a292471ec906be1f68448831f1db40c3c25b1ead05e60098eb50752112c2838f6882cb03347b1811903863d9c0b28f6502f23d6c047866b247e3d640328f5100263ad491986f10cb60e9c07181870c960a647af833f114a01da0c3c1c7039e06920bcc1651eca3d8c7b383530232004c75a92330dde46fc48741659ece03340e18091247e3d647b1811902ca3dac15180d5004a0bb420080131d6a0e9c07182930c85059614d80131d6a038c94540cd82323d8c06980cd018e004c75a81c304b6095c7ab8f59007610747b58fe12396194409e924d1ecd04f61d393308233046409e8f62823314f408c8f671182455445983f88233106408c4151883e0eb47cd8431068e4cc42ce86510dca0f0208cc0131d6a096c7ab803b04ae3d6429e81c309e63d841d693310ca2472c96f8f5f0542046209ec2571eb20b0409e8f67059209aa0a5c1531ea1051e9928f54828b08b434b8658823301a408c80d4827b14f40e1804b1ed614fc7b1840d0ea60466016839c80c3056c0a8405da8123d7a00ac2191ed5004e0098f55002a3d4402e81c702323d9c071825f04b209747ae8f591eae058c8f382e71d961a7c8ff91bf0aa61a3c35d814300c20afc00584230cdd046600a8f5100263d540b181d080c352e40f74015800e070c0a986b71ece004c0ed8f631eaa06bc7b28061002a4e72030cf55038a429a00ac01503b63d8a00ac01500263d5400384fd26d500560098f55035e3d9400380151ec2018c0268fbf0406479c0e1806123fe0564170825904723d62030c0e3000e070c346809d03dd005600381c3002a061c0a94015873e004c7aa81af1eca100403091e701c63da427e817904b207bc7ac868d0d221a2400a86bf0df6548c15f8f6b010e14f42ea870482233d8c7ac81111eae081420e8f6b1f9247fc35d832882234c0c0a340f5800e070c23e8f5105e20562074c28d2972001c0e1865523fe01dc15a815b25aa0b840a840b58a2e14ea056c03b052252e434580731eb21944033920303860a44136868b1eb64ffc7ac40ab81f6178420892588097012c7ae85e10822107c05580bf25a603dc7aa8eb5015a3d6405a8f5b01d20a340ba94b905c24a7c15d40e99eba3d5475a8f5901d23d44003930c816b012c7ae841f01564b4c7aa80f71d6a10442f080ad1eb203a47a880b5000e03d4170930c81eb012c7ae828d02ea52e48eb929f0d3e472c7ab868f0ca201bc01e8f61098a063a074c2e70e9102d620885e10156107c96980f71d6a02b47ac8f5d000e070c7b4819901d23d6c05a91d72a0e0b8496e40e9883e02ac96980f71ed210442f08eb5015a3d647ae80bf01d214f42a78f6307524cd420283431eca163435340e98ba245842bd8261045e09ca056cf5d1eaa05d405f94b90aa2094c2e68f570afa04a489d865703ce5082055cf5d0bc210440e180ad1ed203a408880d5011e3d6c07a8f590aa217442e69161015504467b4806300ca01a475a819525aa3d8c1d4879681eb3da407485e1082202d448791d70a7a0b8c17385d10b9a3d7c7a8916101564a6205ac28d297202d2074d4b905120abc15482ad1ebe3d6c7ac82e323ae02d68ff91cb0d76194415c827b1eae097475a817b00ee0ebc1d48f611ec60d2c8b840ad8bc2104405a40758eae3ad2025c5e1082203f4056853d04be15442a78eb51eb23d8c224844b11de0ea40bd804b1ec20fb47b2840506920e44378865b00ea039e12d91c0809700f41a281c302f6418403a8f510ca20194374805f00960e42056c41101fa178405680b58a02112a056c4110bc2455c056806300ca019c75a8f51032a4b547ac82e720ce1e3a056c4110bc2455c8b092ab0386017c055d0450af501c69708f52802346a47a9400f9d6a02b405980b50022012c0e1800f00bf0a8c926404b800e00ac00d802d01223d942028f630a9e3e32008c0672175003e7aa8eb51eba003c1fe81c301aa00447ac805f0cae3ad40b080ad016a200c7ab855111e644ec025405f9eaa3ad40088f5907fa070c007863d09ee070c962855124e1004605680b3016a3f8a007c2ad055e3d647698f5e800f070c01480230062017c7a882f51ec603a47a981170232001c1fe8409080a10047b58f651ece131c1ee83d70b12180431b915321be3d54280940b1ed20ab415182af02ca3d647ae8f5f03a23b4c75a400781d23d4c02f8f51015604040118029038601c4008800f1ed6044420e80d5000e3d9c969925501ee3d547ae8eb502c241ba003c011001e3dac088843500e2017c7a880ab0202001c7aa81c701e9001e008800f1ed6044421a8071000e3d6417a8f6300be3d4402e80ab004600a40098ecf243e3ad47ae924f01ce1bbc37891bf0cb60ad409e807681cf0bd47b1921f001e3dac0098eb500be3d44055805d00e2004421a8111249e09dc9138f64801f004401180e91ea6039c7ae92551ece0bd47b180071eb214fc21a807100be3d44055800f038e3d5400984be81cf0bd47b180071eb214fc008843500e2) (ReplayFast.packedGroup 6 0x19dc0b392a68097004406b80131d6a001c0e1804b00de4b4c0a340759ebe004c75a800d1ea2059c0098eb5001600347a881cf0022035c172807480e701cc7af407582864714915407380e602147a980070386069a030c00d1ea200440098eb5000e070c969806080e700347a881cf00263ad417080730c923d72039c01101ae004c75a805b001a3d440e791eb23b20b8400381c301f201867aa877505dd00562798f62801b001c0e1815902a601847ae800d1eb20bc47af870302b6004c0f38eb4801b01847ae80151ec6001c0e1815902a609340ad82e10022035c06080131d6a016c14680730a7e038c7b58f6701fe0e9c0fd811900ee03a432891cb047213dc006863d23d63d7c0e682ee80e701847ae828d00263ad400a8f63000e070c0ac8153049a056c170801101ae418c321823f1fe23d841d391cb015e4b4c328869d1ea9018600a8f63000e070c0ac8153049a056c170801101ae004c75a80fd1ece0e9c0308f5f05e23d6403b8651239608f400880c1017e14fc7b5863d0bc5018600381c302b2054c0ad82e104ae3d6400880d700263ad414c805da53e061a00ac007038605640a9824d02b6004406080131d6a005408c926b00ba03fc3ad91c280bb001c0e1815302b6056400880d7018202ec0098eb501fa0d5c7ae914d0b5e1bf4147851f0c4601747ac4015800e070c0a98011002600549698198802b001c0e181530022004c03080151eb90186009841f000e070c0a98011056607e407f401581f20662008c0751ec6106403a8f6300e63d6400a80111ea2073c7af81c300d24b347ad80610ca2472ca83401180223d9c08880751ec601a406680731eb20a340098eb5000e070c0ac82e100c219448e591d7047208fc7ad80050a7a023c45984f301aa3d947b082a902a23daa030c0111ece01d47b180131d6a012c368401580223d9c08880751ec601a406680731eb20a340098eb52972070c00a8f5b00c23d8401e83ad009648c43288089001a472c7b2823908264b341718f5e80c301d47b1834b00ea3d8c1ca807507fd00560088f67022201d47b180cd00e63d6414680131d6a52e402d8087122e47ac29e865500963d841a5929d0029012e01e83ad2661004602580751ec6052c0948f651ed601d47b1840d038601a4030813f259a3d6c2bf80731eb2082408880cd051a001c487869b0d4647b437686e304de16ac2ea844907be0f0c25e819f002101860948f65011201d47b1840d022201a406680731eb20a34a5c81c302ca245c030838882cb01d47b1814b8a7a16ba030c111019a01cc7ac828d00263ad4a5c805b000e070c3b3875f000a0b8417491b100c23d4209fcf5f081a070c0e48f5524e6457c282821709ed04a603a91248223409c7b580751ec602762a792ee80eb001c0e1809d016601d40a9824d02b1027600381c3013a0b8408881591ea1044604e807305ed0276088809d1ece004c75a80cd297201cc7ac828d01c6012c7b5864307463d8411f86a30dc604a409f920d1eca102c76681af0afa4a5a09fc15b000e070c09f814a825301cc7ac809d1ece038c0098eb5019a0a3411f86a30dc60444a5c804b1ed6190c1d18f6107523da494f8f57098a3d54207915f260a175431785ac823306140a9411180e63d6404e8f6701c6033414680131d6a52e400381c300ea05640a982e102b63fc2071c53f015b012c7b54075819a01cc7ac801300e902761c380cd00e63d6414680131d6a52e40e192b102220e9c2008f6b013a3d6c04782a901aa01947a880ad0f02016c37d91eb2462493c32891ff000a01dc0a08238815b073c0718f5e813b01cc7ac80131d6a0334146840129720e9c321853d25623dac1c38111000e082404e8f5f055e02b40718f51253202340488f531eca07141a48f550c7a1c1ca6180e90afa1aa437f826f033e0f12071c2af0386072c7a9808d1e920352056c0731eb20824043840100263ad41d380cd051a52e402d800703861bec8f5924f0ca247fc03b823902b605040a5409d80e63d6410480870802004c75a83a7019a0a34a5c805b000e070c04e86fb23d619448ff80770472056c174814a813b004c75a83a7019a01cc7ac828d2972001c0e181cf1ea202b411c91cb0ca2027403b40ad80e60b8c7ac407380263ad406680ad055a3dac0718f6700e647847b1407381c63d9c05682a51eb60a2406980cd00263ad4a8d8f61007a0eb403940e381c6485c7b140e3815a0a947ad808705563d7c1568f6b05120334a5c80131d6a016c20480e302323d94766834d07da453c2be882706fe48b402c866f1eae1ab41364119815a0a947ad82ad1ed60334a5c82b30afe094c09440e3815a0a947ad8289019a004c75a8f61007a0e8c039d4b900263ad412980731eae196413d8fb2815b019c0e180e31ece476c7b28119015a3d8a08cc0e31ece019c0e1840d01aa00b42aa92a0815b038c7b38067019a070c20793ff1eb6012c7b5857f0232012c7b5840f019a004c75a844b208602b438141199eb652e42ea91f50e05038e0718f63019a0acc1298f5700263ad401d813d0cb21afc8f98f6b297207542ea816502323d6a0b2c28b0579046603380cd0566004c75a81c3071e4ffa071c55524e503360b28f671eba033403481190386096c12b8f571eb2038c32891cb27a63f847ad8f6b083619aa071c0131d6a)))) (q (q (ReplayFast.packedGroup 6 0xaee88f83b11e7101ce0399120855751cc89c42a58b6e199a150c5a104750a660cd84c88497113c24080ae8163075c0584115987e092c53c811518b618b425582a4849730945f7811518b60a6462c86190c363174628838b048215dc624416d895611ca09dcf6d250a11ca08ac16d133a0454155824a822b05b408a81e10542054c15d81090e36305208ac16d05d231743028487049607649118c250576042408a813b182a11dc2f7845506be30cc27084c90c5250fc3b18885189104ee243824b02760ba462e860505d9092e0b6899d060e2f0c1748c5d0532092c62c416d857a07f40b6424b8ee6450c18d85a105f20924628416d895a092c0cb81e114f214240b684d11865092e1258a79095a0a64177807d0a12112452d923b27360fe423684d1099230ca177c4ad0537103c284424b895a0ba462e829918b220e441d871b08f211cc0cc8193184a0d3c22e804d03c23db401a84f9234e10741258c510b420a6c8a142ed8f8218a2175c24704921732174c4e305410afe073837e857b305415dc4db14f10ad6029925e855712a45f742a589b6305214fc45b01ce52220b6c9250e361164766816c85330a6421e8c0309ba29e214cc29f05321394150429f89c20a8214cc2990bd220e441d9188853330942cd857918b60a7c8a1829918b90a8661984d114f10a7e2bc829b18b50a6641c883b09c613a42db85b9186630946288455053207fc28442998af2316c243829923362fba14ec50d0a810a6e24a8bee85334444612429789d2139c8c4863d0b7207fc1a1407380e644b214ac5ff05aa069ca7042938702014c1fb428b8a5a1b1c10c428985123aac2d38eae8513167c2d08ea884ef3ab4759859d1d6109be20885e484db13ac27680d484d716f4957424d82260b62120c50d26ea4bdc49c423f8b3e4ddc435423d8b2e164415485d084774cfc2ec4239847212546f64239847212642518d448473274c24689d4834b11bc0d2422d80ae3c2a049c0931ee23dca10cc2d105bd083613082098556093a102c4d714a5080e16986a083df089439486c3283214b20f3c50b0bd64ca42c941db802617ec97541d5892652020e8d47d1aa20d946d241cd88b20f44796847683970f4479640118a2e004c05a8817041a014400841c98c2611fc2a240f5882a03d20e3cf3d07ca3cea0e1c88120f5069602b93870701024e0498f7120ae0a048324043806e01040218f0e83472fac5f0836917c5063e861818f024204944cd418f9402047c609418781da02920bdc59f28dd05e62d8866682e7060c17c416b88160f5a0b2c26928a905260a482f882c307e48d14151892a0e2c9e591a08297160c84a8312828f166c8a14143806609cc13c82a921b504fe1e89294827b149400940db8086036c0d98663034504a6a36852c823316c431f41118b6a4a1a083c37508ed03e637c83b481eb0d341ee40e989b62aca073c031004204ba071c0e30242048c53d40e395c6047c60b40cd8122019c15693a4816f024420a92f0816702cc7f481711de502ce0af81671db102c68b984f6815f17dc2ff82fc80ef01dc52340ad8716151a03bc30918c101d60ec84b90c3a0bf2039cf09075a3d12038c51d0a2e15ea037c1071dc101b622c86050e3611dc243835f2095018616882251fae09a496881b705bd01762ce85d8809717c4285837325da11dc10f93da807b09a43e7401583c613da009c3d10b2d004605080bf01e245fc13a400f961e136c9e2400d87e61dc41fc400b8bfa17d417d40078d2a05ac0bd8172800b17242e884170b2d00060098005000200440038f5d01fe0a44056400786a6000400382991ebe01c40068f5105ce0004008828d1eba004c75a80051eaa058406b80e723a90016000801101f23d741478f5f05163d6c1488f6b051a3d6405880131d6a00147b1800b0ca2463c07a83931ed1002e00892d300263ad407c8f5d000a3d8c1d3800d1ea2035c05b400580020a3c7af828b1eb60a447b5828d1eb20044060856105d64512000c00d1ea2004406b80131d6a00040598005001e4b4a002c0010026005400880ff000a3d940059124800b00347a88013080e001200ac001016600347a8801101ae004c75a80fd1ece003e85d800b1ec6100c7b5856124e5002e0068f510022004c20084091ece4b4c002c00f1ed500060068f5100263ad40b38001001a3d440e58f530016001c9704001801600047ac80050022035c0098eb500b64292002c007010a01c2000c0131d6a00347a881670016000401e86508003004406b80131d6a01bc00a8001000900f633b800d1ea2001c9378070802b00440068f51038e3d5496980d700263ad466080771ec2487c93c8f62800b00547ae800d1ea2004406b80c100263ad402d86fb23d646c448d865123fe001403b823b071614f492e4015801a3d4400880d700263ad407c8f55038e3f8a005c00d1ea2004406b80131d6a3d7c0058f5d01f23d540b0804b1eb20ba402e400b8022035c0098eb500b600347a88f5f039e002c8f591ff23b21bec3288073018200f47b0804b1eb20ba442c875f056a018429e806d027a0052025c0131d6a44dc0068f511ebe073c0098eb500b6004406b800b0cf500f60098eb5007a012a005c0731ebe00347a880110176004c75a8007010e0224000800b1eb63d9403a8f57041a54747b0804b0ca2) (ReplayFast.packedGroup 6 0x3a626680e88b574b3c2c0455d8cf21cc2283c2a70436130c7cb41c7a52a071ca8a44bb812a067499944a389ba134469a436ba93e2f821a2c379120611da180c0a71002014405a42bb87a2004c2ca851d24e10a4e6a994911b0507c65348225156d07ae003855c838f148c93f4135860a2f9a065c63f0bea1c2a05dc29322fd01a62f8858280cb276427189e280c70db423840278c524b5c45140258212054a011d3dd02a500660e38ebc800f0c04012802300321aa400384ab00d2140409a80270faa07c2003c301004a1aa431685f7000e1e8c031816d0f3a11442bc8301004a1aa48b080070f761e2c8cc878f059e18b430d87b30c061ed49ba87770d4214342bb87ae80c70c0401286a92a25001e18080250d5201940318023003204bc0034027804a009c00c907680d30c0401284ab1142136c3e840678a264d7a012c0250032008c05d812f2026032c00c8023017604bc0338065068a419c15d950100d2121c23984a280d3019c03282f90636009416480bb00d207ac31185650b364a221a2d50f0f15032e00c8023017604bc42080bb0f6e00940338065114a0cfc17c951681930d141b540bb8d4616aa012c4bb01961a9c05d8019004604bc243806700c6009445283430f6e1e2c18d950f2a0a098483381eb0ad608ca05dc0c90176141c10046a781961a8e35181fd06011a8e032806303223b9418040cb80ca018c0118019019616ac09780070f6d032e06585ab8d460c02065c0cb0176019c03280630046006409786a70faa001c13080a10f121e743cb917b093e16aa353c023003204bc356887e8977019c03184bb06021a9c356826100c60d5c03380650d561ad415d84768d5b018c1ab806700ca1ab413086b508ee0aeca8788188d6b00947d846a789760c0401180190d4e04ba356c307060a1e2a25dd4ff0d5a019403184bb032a121c35a86b710a60c1441046b780ce019417c906706361dcc45d46b58976018c03286b5032a121c03382610e2e07c403388310d5a019435b82f920ce0c6c3b9884711d604943fa46b789ae1f2418287c289771ad4034806700ca018c25d80070d6e1e5a35ac06500c61ad435d8797114a140c00346bb80d2019c03186bb0d6f1adc03946bb8d6a12da35bc71704c11ad6032806303fa0642356c8e509b61fba0f8c06900c623f481c903307463b620f5c7b70f6a1eec9bf87b2815307c405481ea8d57510c42046a989621a8a353c4ad0d470194031869f83fa065a251c4a30f4612343ce469d8e4e245234bc11d0515128e2518499119d1a5622886130a1a0d9c7fa46918a1a0e2c29587e512711a3e86e90708d17058c781468995061a1e1828a688d0b1c9c39886d30d6a1b2403046838b22165c154803e8d03043423682f28cff20dc2c0467b9a02380426d8b06836f292c26b8b3a836719ec78641b1836206dc0d9900e836300040d88fa28cfb0c1464141a3834630441b18bfe8cf73aec0dd81b11f0919e635a82828cef085412743e79f9e44ac1f3911e8987130c20a94d08ce71fa43f5859f0fed19c689e847683ab18240ea44618c02117e230845f0069070e44081c31ef60fa4843466f8c7e13e2334c1d70a11199623e823c8cc742748a3853a8cc318743c9465b89aa13747f94659895212545094657888617a232ac3091895192e2808444882f3a1c7444409882e2b4426b8dc88523023c99c405b81c2016c1488409236109f685f8fad04fa4312324c5230a4a0e1a321d1a1258e51522f3c06300923e3a2f2c4dd09b22aba2f1c4dd13c917864c1898712fe25dc8c989728b5b2d1459f8b411666464c59b45ab800240ac13e902e8b534e8c26d84d915a5163e0718967024a267a2c6d08f0001162ea1b8b448b132d545a18303130915fe767863e84ef0a2413b41a9835248ec239456387ee43641f94561899a2c0a2afc55b0a1a46e22acc55915a5156e286885c8ab3133c581455787a24aba2aacedb0bf64bb22a9c49108aa17ca2a7c38b0c261c9c39787330df20a749d691348a9b134461a454b89a2359a2a3c1dd035514862688cc48a3f2eec2688a6489fb0ebc1d08ed489e7428c81f8ae7023e306a263c99109b6253a262ca1f097f13444b44481929e13444ca447f805204ba23ec5c1255d10d68be9146886703649904401886610044c54433823e04845e7443189a230e2217c42f1fbe048408f8c18885f281c4b481251341108ea0d8c44883733e426b8a9c8833347c26b8aa8882f135426e8b0c88274f04573440d89b64eda205d14125fd100e84b918b034d10062008a9f0246254a200c125023e27021ffc115154e0494683410382063c621fec00920a50fc693183fa87cb44ec12782ad104d0f1607b826087874e346254117822e06b21cbc31f241d0e4e18f919487232fa41828c7c871f51cc1d9438989ba2be21c3c12b025a00d21bfc60f0c610da61e6906a86af07f47be4355819e51921a9c4050cc109be07e826e824f148409343298c4e0ca21a5c0830cc90d1e16b94c88647039419143298c0a392a193c23920f90c9616a9416861f0d2c1aa847685ef45bc8e383f6814703b405142f59c9a1a0c7c842f380aa465a178c12f0266015c49242ef83e60d0a174c053069a0fc41bf41af881606ba15ec4c704550aee2fb931a80e701cc78483a9074a0e8479e407380e60aec1d783ab1e85)) (q (ReplayFast.packedGroup 6 0x2a7664b830518092a6e26d8a9494f3136c26c8ad0949f136c2698b10948f136c9e649d5892a127c6f5499d86c637424becca309b62a3a48dc3372639245e41391fd0b860f5a206c40d278629b2487c3350b7638ba0a4c1490321241622e88ea9207134c50248fd9aea134c6a648ef89a63862475c231045e00d2472c6df11a9238619582f891ab0e1ca7b48cf89a213746dd4847865a211a460c51b070d1106220843901a922ee8c3810c915725844f6809512f922a626c8acc914f136c58948a589ae2ae2450cc57061228f2445c41510fd221601982728437086c2ca4447888e46ec07e8342910312b48ba487f88b23cb243dc0bd28cd21ce22c860090b3012423b48538dbe1c5a423c14f05f12106000908f200920ee41d847308e20db41c3483b88b61b7c1c3837508f120e627b81dd099120de6ad848d1a9520c626e84cf15b11f763ee84728f8711643e1482d8612284a40cc41d0ccd200e16383428fef0c244ff47f589b6133457d47e985ae53923e9ca0f061230823e1d3e9245d195632a8a308f77135c58b47b59506137463a47b3949e13745ad44a389461eec559478f9a7a137455d41f18b82321455f87b5157e1a2426881f11add1a2655f84db1aa517062e083050ebe1a242e046a789ba2f82344c305060e1a24534898d03521f0a344c30517c6136c53445c18f662a0c2e087e903521e3a343ca830b83136c63b45bf83fa4b9a0f8c1a903e1129e134935287230c7c8a09194835311640fe84ad0352142426493f707a24e6a152c26902f5085e2cf8580826b16fc2e080d480cb01942bc8135042e1eac6bd4297859a464210bc135157e13443fa41f193c20c0c5f941358d4e019409a829707220b840bc81f109ae33d45b082a517d235dc28682250d0a14b20f8c065065e085c0bc8abb149e2ae43e98ab303e2181c3e884a729010e4609a868909ae0e4214cc3b905310a5e09a84d109962ad209ac0650d0e04d43fb8296826b04d42718c7a8d0f01943438297265e20b2343c80309a21a1a401c4d115050a5e14b86668d4f1a9c6b987ef89ae2ada3e8c4eb09da1b8438246a797d622bc03286a70fa207f425684e909ce142437084430f931e2c1a147ab89ae2afa3afca6909ae2fa235dc4b90e35141e1af9164838f046428381c680cb1a9c032950b0f56135c26886bb13b2138c4eb46bb8f56135c3af86bb06062fa23d7c26300251eae3af86a700ca542c534830312a905a604981691d711d7e35380652a161f243f788b50f66466419786670f56166c3d7880309ae13445f489d916c2359c08f822506d20a2c8b8850b0a1e14343af48038f5e22d45348ab51562293c26581f1156611641b4857115721434309891505161c9c08e8733020e150c3788235279d1fbe25584e323321e5a35dc6a70ece019603286bb0fde135c6bd830517d11fbe03286bb09a21fd4268813589c604d235dc687157d01963e486a70c5e200c1978667083a1aec40c84d709a235ec5f488ab1ace13b418480650fde0d0c410c2c7058203523f7c667083a07e43f780d490331aec45a8abf14d22ad452784cb044a2acc5588609092607543148abb0ec60734394835f0ae51aee40184e909c61aec2688d6f17ce229c18489d7095a07f402f85088d77200c27184e9065e2afc3e98a6915622acc2678455155a293c54d822505a21aec1848ab912aa171c25681fd0df61422401c7b309c61e5a3fbc4e3114d017e197866700be0d0a3fac4e31add1f7e2de851d04d6187c3ef47ef865e171c2bd47e997660c244d347d58cea18fa39dc7270e7651ba3e8c30913b51f2655b84d709a235cc2718d688f8713445f344a7957e25542538ab48f8317fc7c547bb899e2ab23dbc4d71af11ed626b8d7a8047008c17c47b39506135c63e47af9536135c67a47a384d24b0a08dc11b0f3b041c01a479795061e3e2688c7a8b33041c378457f83a6055a1f4c33f0afd0f860f585988387070c0b38019803223541f083e91d7d1e2e19783830e011e26a25863e8ea71d4c4ed478197e6263424c8be48eeb360c4ed84991ab51db624c8d328ecf12ac8b0475f8c4235d46bb82491dfd1d6e6ba84cb1ad51d6686a82608eaf1b1c9dd475589ce1b823a9c30917d51a0607780a4800f001c3404671800e19c2148c00705211186003846088bf001c22f4649800e1922179c00705e515fe003857e870f001c1c34295800e0a5214bc007052d09b6003826c816f001c05b4749800e4742088c00702211d1e00391da80bf001c02f471f800e3d2a38bc00729951c26003888a8e0f001c7e14705800e2382381c0071151068600381a08e03001ca7946ff800e53ea2dcc0070b711bf60038fbe8417001c10546fb800e502a378c007297d1bbe00393428cd7001c33546eb800e4b32374c00725751b8e00392748dc3001c8c440d5800e035201ac00700691b7e003913c8da31cf439a46c7824a04844c6413f8b620f4409f870b043617d415381188d7b4c5ca0a80a48d77143430994928d6f136c4aa46b588ca07ba353c6a70d5b1ab426d84d315691ab66a484d7155d1aae285870a8d530f4413546a789c603a22f2c6a70bca34c2353c4db09b22ab2351c4db15710a966ba82a518f919e618d950c8be30c2418289a6878f10f428483c701da497c2b18021045515762ae932c81d303a46a384d1155d) (q (ReplayFast.packedGroup 6 0x17a27c0cf6f047924ae4959033074640e276cc3ad074e4422458c8b11db13bd6844907f1de93da64b984dd129927464ef89d10852276278ecf33073e3cd21f0cf8107c115462a882609def3c74513842713d53bb68b792ef25c53bae7768f691dd51a2e77b868b02c63bae7758eee9ec33c3c1a14d879ec2361a78ec425085627ca78dcf1d07423c6a7d6c2e7110d3e8e05a86fd23f90f8622484110e8e031c1f04f9b9f363c7c1d790e69f370ec41d58f1a800b00142c942a9855209ca7c8c5930b2a02440f54f159e2a434c1d390ce9f1f07fc2dc4f219e4243a41d690ee9efb3df478f83a51e393df61d483b121d53dc67b88f20926f24dc17382e320e924de49b90e09ef73c8487683a721dd0d76977835c9eeb353c72793551c413dce59384db1c413dc687483a321d93c3e05f80cf040119fe7888f13073e3c3a01cc67f265900de01c803700013ca6794839f1e553d8691b8f608d6f1adc4e94f6b82ce3da4776468b8d163bb27b4c3ad0746420a43cc17102ce21e27b3c59f04753d961b984449ec710ac6d64f598b3a3d627b0d3711b2d3d7e1348b848ac3136c2b04f5d89b62c62326c59d0c993d6e0f1801501a60ce27acc38b08e93d5e15185cc9b770d9c2288ff49b2745cc9bd4d879b0e364a69ec48d093e13646994ac59b561344562405180a2340a61fcc3f1b76132c6e248cf919e2b321c4c4d5099e0e22078cdc300ce36b2028c3731f8a4e3c02880a1018203c41ee9180906320c469e8ac295cf2b9c2688dfe96d7294c26e8b6a978712a424a8a0e959f2f0c26e8ace96db2db426e84cf14a92db652884d116d910c62188a7e9bef37dc53884cd14d937de26d93e295bb29fc26d8c1a8b571ca439e85ab10d51fd63fa8df709a22b7272dcdeb09b62bb2480d3270fc613444804ac988b23b941a684c889bf13442678ac8877f137c37283be96132c242688e5a9eab0da43784f0b8c123c2a7a9c06517e93d46285937c9e97087c1424f49995a136c54c4f43a40e028421f85089c0b0ab431f4cbd951a134465e4709917e340c976812b025a1c22585ce0509a6136c5854f3d863e4d42786c11d1e192c1e72c84d1160d3cee79d849f092a302a79dcbe5091a2f8a678ccf1092a33fa79ccdef092a354278ccad715be0e2c55749d595d61354562483793aa20da2a6c54d14f53c361af92f88907120c2a248f384f623ca785c51302a13c26287852b0c8f50ac3234f038a1e3fd277fc31f26ad3b9622c94cc9dc313744a849e99dc2137426889e89dc3257426789569c572bac2688e2a93fb135c26d89fc9da7279c24a89d092ab256c24a89549d9f0dbc885458f8b3e5282071c58f01c628126e1c42b00b9190e13486428eaf10ac6e143e3901a0f8c02e46c78d8e1d5c5344ebf80ca35526b4c4db1ad132365ad921880d701ac8144ac7991a2b1a1acc41506b136160328d849b7b116ca44429585ae0a520efc1df28112fee8638f7491e7038447941a1a08a0682033c61300cd14461b085110a552b3e2688bfa93e3127c24a8c9c92cb27c426e8964911736f456743d990fe222c1ec4ebda9d222f24f2c36706ca2792236c60123c611b4a7c4cf786ce0d9467b4a1d943a132c5134ebb896e142275ace1109b62c5a746ce8d1aca12346aa4e059c0a135c5704e8d892a127c6f94e639d1a134c71147a98f0e13443d44b119cc6132c2688b109bcf2b5c2688de695f7132c26b8afa91e323c426d84cd151523c664f84d1150d1f663ec84d111e139e65cc84d714b936966d28e789d672a3c2688cbe9c9b293426b8b4c9c97333426b8a929c5f388c700c4db165137b650484db12d5329e54984db194d37265a484db149936f626884dd1b79371ea0e8dc69b730c244d44da99446135c4b04da589ae2c526d1caa509ae34626d0c9ff09b625826cfc31b28a1366e2688cc288bb0554a02845d08e535de98c81df032d2ad655a84dd1b7135ae6f184dd165935a626c89569acf0c145874d47a80a000269ec4d11b3521d618288749a7734ec26984db161134ee70184d715bd32362658ac8915332346d088a89a6b34d49d78a6c9a6b136c9d94ca199422b8426c8ace9943136c26e8da294f329e46504c91992213745474d3183fa0662586cb0d09a2397a687c4d71a0f2a541828a7a95c7341c57184d71c0d341e26984db16193406304860b196533b60cc8109032d33264b084dd13d933061678c6e9943369426e8ae2991f144c9854c6d98da323a628c60718a1323e6cf8adc991b368456f4c7d860a315a5a2cb45161d317659184db1c392c3e62e84d7161d31ee63d8ae709b22b5263dc4db09ba36a263ac9ab09b62542523ca471942135c5434c6d89b64ec2443c8871351317654284d51519316e62d8c5d18da0c145364c6d89ba0c145fb4c5d89b613641828a6a98b7316c64484dd150d316e26d84d91509316626e93fc98a318243058cb4989335d426a8d3a987f133c26a8e5a986713744f74c2589ba34f260ac4d715812b4660a8ad1099e2c0260ac4dd09a236fa44cc89919d9300e60284dd14f52fbe5f78305290d2fbe5e28309137100f608a8b4117b600f46304bc394d6133c5384b61899e2a2a5adc4dd09a232325a2c30527d92c3e26e8c8e95b30c14a064acbaa121dda55acafb099e2b2a559ca8f155b135c664444388861b8a553c1330001) (ReplayFast.packedGroup 6 0xd7c49292f9095a2ae607383d886d752dc3b0914115720dac6458c93060a3002645c59d1e162fe41828c8a957337549ba8dde8f1f52dc3b4864f0dee1d8c39e945b09ba3dbc3c783e315713dbe01384270c9a0ecc58e838b15e13a1e6468305159d233e2b5811309c63144445c4a31d0e222c4678ac50b3a3c2a743c4dd099e009c57e859d15fd26f6a118c448c7350d460443e58c4e26f49c841d3a12e3562089c56b022615d405a8517208a074c87c83e50c721a0e7f1902f0582013413046398ad602d40e990f9022615d428b90d283a715ac31381130c4a15d405a851703a6116434183d30c722be45638827206e455c1a14ac7a6123e5ca6c83428c7308541f241d386e2145c7c0841d0c71044e313811303a6122432cc4e31edd074e08981d319620c141ded48b094a515a0e9c0b50ad6138c1de913b208d06b632c8d610932277a089c1ad0226138c6ce4113835a15ac05a862706f211640e983d309c6044c413913b11362be43e48e87158e42ea57cc34115f209840c4847291371aec097802f04e646147e1411383a60f4c22c83790a2e226c089846d83e611b285dc02f28912be61a0926504c1044e3e48ac703225124089918c958f11bc81f81968f93097c03e87c891371aec0978637021911b60fc90c2835b3dbc05a856b077a44ec2ba9047217606b41ebcac7099e135457c41ad816a0ef41aa8273005e0dc485f81ad07ae145c180846d0c7349fc971446d8c72226c236846904cd42fe628817706864b8c159859b0c521da432785db081142ee05a834102ee098497180f3218607cc86a5047816a0dc41de8517208a19ac198833b067a0984925850908d242ec01f466b877a05dc97185c3208e0d0c16384e90cd5411e0fb81ff2185026e04d8432a05f45f487c902f06f9074e22c851709da411c264909710e506560cc819503a605621ebc5ff0bf2145c341891707ae034c01f4fa387a21c2c11e90330822158a7b7c0b50a2e43e48be8f6f0b8a42fc1398fa2a08f18dc971441ba08e106a7b7c82725c609cc0698f6e807300e458542ed8c120bb239dc2690e7519be3378278866f188406783370fa9449637d91150dd21422861d0451ff1029e05380a5003a430a88fc0bd288944760c393170a111cee39d932c9ff317142e180d49fab0b4c7ea45c78662171a2acc55909ba3fe2583c45528e1014697a8050903f0f4440f4afb95f62c1a88bcb2709ae3a2a797cd3b0b3a2c2a794c4b523312c3630990de96032c3426b84cb16013b667978ed91e51445637d83f6a2272cac26b8e8ea223298426b8b9c9eb311441698f58a21716c47fb84410dfd246e310891aa2132c6426b8e7ca1e3085470250e986ee14ea3abc4270ead439e59084dd1bb14386a2e8f2ca1bf0e2c73150dd9be2386c1c58d529b4f137455f42c380fe0b0a149cda70525434e7f180d31f01431e12282471fc53a1e89d8e86a0af415c74f43bd922e0d348fe4105877a04140004e05849e082470250c5a29645b431f466f84e6461406780d30b8a19ba861c0bd034d42fe010801f0b8a170c13983d70b2d274677b89d09f4b4e3c027877101420fcc060938490633e9441850bb8c6e49fc2c841eb803607aa853c4d71bd1201627485b885970b2c83847ff9f5e1ffc2678804a14b061417c50a3809e0fea0f5c02d070253aa0a1c1eb028600d25e1c5e9269209823bac62717861dd284cd51f2852236a79ccf39091a127c6b043358c420cd490a42a7855e0a9c2c94a1b943613444b04135826a164a847c50b055141f68d5805c960b14342a14a4f883a08f2209ca4f08252b9e57384db16092de683e84db09a22de2844cf970575366e6cd8a94a10f4b64436507f92f213444a641c78b62071a83eca53099a295283dc97b09ae253283bc2630336076a83ad3f71f1141c6a3f8656a0df5154710506b9c36136c59050619152168453c4b05899a2c12803cdb509b237c27f4c0d3049d0ff6a9083fc9e0329842688b949da33c047688175200d3c060b8816f1e013cc679890611fd1419e26684db15d13cc68898f310752445a832d4c12631418e255880a9d0306247405061875e0e8479950598a3a11f48bd8596a0af348c1348ba2a0874e5c1fc447b817e11ea81fc1e125093efe59584dd1bc13a1ea6c82609d034d242844e638a1a15043f2852c882f3d3426984171d0e3a047314f5f9c423d7c6844f4d9e9a4db49b945238a46050e0a18fbea06702fc06085d0a05709740394f4d9c4e4d847114dfd9bfa0e941d88f469bfb3d341d4912e9b4f369c8158e128ac315846fe84d115c940be1ea845f20a50aa62cb82a90b2140ae1b183671ba5369e1b283671b4d40a64b484d71451409e26989589e6f135c51543a7a23a3cdc1d3911aa0273ae40b38092a01f4fdc43f500589ae36da7fcc4d11b813f860188fe09fe3257c26a89569fd33cdc1d1911a9ebb3d747094e818b423a027f1c27300093f861ea90529fbf31b453c88a92a3e31ea7e4d2ad09b613344ae4fc385823d82150c60d05413efe1e785969f371ca448a489fa902245451b47999656134473941c38122022c3cc81c3113d13fe21584fe933b2674708468b9ed61a2a790cf9b1e413eb67d68fce9f2b103c2244f1d94620d9c50243ad9f2a3c741d183ad22313e5688a8f31074e444a250cf95094212a45724fb38dc6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11cc3ee82bf08e136be32b85e908761e2a26fc4591fc1116e26584de86b317ec1ac406388b6018a08dcdbd023534b6197938281b7071406d41518c120542678cc0918ae156c7a94c3f83f20d0a5fdc459059217a4280900f08e52b465688c04979b0b4c5e64ad584d22f521fec45907fa03c2568c4d9182d25b64008ef1014a4be4a4a494d89ae29d248bca4b09ba2cca47dcf07128d1236678848d2965230699384590e2d22de0338114913b36cc6f18ddb1a7e4f1c6eb489b97f21374537489991f6125445b482d8c02230423944c3924a4be41c384b8890720b46134435823a201a13acf4d093e361a109d2710343130c2c841138faa3d5c7b040fd842609d40179458814f044c07e8667034210d431381130342029c07e832f1032120c24484870686146c8b344838226068405380fd0cce0cbc21a88d30ce903f60d080a701fa2264243851b0905095612a81968a37146c7c445ad86e211c207ec8990b5a029c07e86749133029c11c8d9d014e16b424382c911170b1c420cf9522e916b605385ad0ceb255426e876c8bfb07dca9845ad8b5a029c24381a1022654cc2fe84830cc7116444d46398c72124c2528d648c732b546be41d388b2074c43945ad9b3a15d408980a7090e08e4022c1fd0a12103c22480f702c20114130443585460b242b58674814f15ac0534335821a198a0afcca114f24b6c63d40a7814e0684089815f066a0cbc310866705461f5219ac0a70676068408983350652057c05384350c7211642d692a904ae0be22f0d19d114103f644080fd081e4a4219ac0a7066a044c19d84358a76095c0054335866a0d040534335a2fa029c08984350676095c19a4435814e10d4089833b02924aa4053833b0226068441885ad04ae1a4a2d6d5210991057e16480a681e32ae497c40a78ad6068408980f1014e0cbc1a181d70cce18842ba87d5055a002c01140a7834203c4053857511421da432793ed0812371c6e6859f0bb20c244e840a783420ca42ba8639034215d405380f106522ae422c88991f8a4be41cc8ee506be200495485e120a6140c280802f068616b413c831b01261dcc44e87b302be058c42047b389ba27da2f0c0f1014e068455c952125f116b62e487b30bc20c242d6463991162b4214ac5090876233a078c0a70342044ca99857501e20cbc310866710321f544698343055a459c00582fb0d2614ec1a2829481e306842ba8113014e17f419486290ed21d8439c864f228210246e388b51b9a196c2cf80f106fe36ba2fed53303fa12b4440840f078a233c28dd521124913de27b94df083a17a21e2c4ad11023e2491e435b89723e221a7c17304c10cd691182f8814f3674053883085ff17d42fe832f066a1f52053c113069e189c0d0853b0bfa17d428d82790a3217ec1ad90e12552029c17e82ff067a09642a48379096e3ebc1bec94d09b625d21a7c8310aea0684400843521f2044c31384e30b9209e41a7804d06f212dc7d7896d2082418463d437983fa0de21a7d17d21f20df437e834f20a50de61308045032106860d081130a2e0f1405a837106f241143788639090e511c5fd825f0906245c1a094d297f706840898517078a02d41b88379208a1bc431c8487288e54cc48b84838712120a0b9c17306852b5624a8e3a922f1164439862111372fec6ac46398ad618e408983c5016a0dc482283790de2068444d832f0c42199c48b82fd223e0784148489b8aea068431c8dcd228610242d08c3e8c73189c0899045016a145c0d083c506f20dc437884591c7215d4439862108b22b54a6d8257000a18e4423889a95ab188486382610c7202f4a9990d48c73356495481a705f200bc1958638956302c4a9848a18e324684450466ba4ee065a32cd1490d2518e623086211fc50f166ce81a18a2e02d40898639090e19642ba856b0cd6116427184e1218e2be4272850903420f14224495592aa12a424c8ab08edb3b4c254876c8c73145c05a9045022619641b883790de215d42b5866b08b221cc31090c715f234b42b585750a2e044c05a8379208a0dc437888730c42431c301845906be0984a98834306360cac7f1802f20a60f4c06a807d0ee6227426e8638913b2c8c5968ac115ee2b54213838b113919ae2b58575016a145c33590c71f02434c6ea80d1005e0ceca2c84ad034245d2335c32f0cd537568638f8104c2030486a84ad081e45d2696d4db058e1384692c4e501a9196628b80b5208a044c2ba856b0cb11a0e1a182f903fa07dc0a946598cb243e4863868321a533ee692928f1a59330e16983169917135c61e4a9d83fa41923aac4e90ea9233e1a181e309f121d60fb8f8e8cd317a42848669022307fc088411398b615d408943d9999e1294641436b988212945f8411386d6044c467887506d6121c08988cf07121c6c492837107b1233e2438e8711331c6c2708925287e21fa43ac87528021294a4f4875a7f22ff23c7cbed094a30f2241cac5092a128a1b5cb4506d6120c3c7876110ea378c64b839119f521d61b584dd1a0d1e3e38c94828e274f1c592448386d6044c2b584e3153a22643c788750e261cd42418305198632dc64194bb19bd120e6298c35184e2fc45e2851308aa0e2c24148758f1e226443a8305099e330a43acc53186a309c5e2851308aa080c5ed478f90ea04521b5c56b119e044c743836b0f1e) (ReplayFast.packedGroup 6 0x520462d84870f011bde5da860b004e087c37b8bf724fa2f823f5c675176a182c013821f1802245439687690c522f8424a8bf88ceb137433a47b380aa48d4097478785a23302340cef9256d19d633a8681060a2a6458784e316c119d65328307129e19d401393ed03fa12b412e90648d03009c10f86050d021e1c1828c5b15265204243851b19191e1e3028027043e0454a4084870cea1e0628d8ace8d031a041828c5b06122544317865b004e087c0fe8881095a103c54087810a1a2a442b78ed28f030a2c21a8c8c8e2f33b484e468194ca0c1c4a7862f0d0229dc69a865b0def15bc0fe8881095a3b14769468194ca009c10f89150e4e0e4453341a18bf6068233ac4d914d9178e1248ada8977219c22794f6883701f406a43638a3a1c5a0faca85024a3222023c1f5095a4192013c027014e011c9f8406b861227b2023c045004e029c313806b090e0d8c0238249065e206417c81e1091241d4278436380d60114053836300d6121c01393ed08362dbc6e28cf9044a1434145811d08b6367438d8db68837009c9f6841b09ba295a20dc06b090e009c1128d9d18b20e2420d850d0d2e1c6a023c04700d6029c0228065094a009c9dc84dd28010d8e2528064826b0c146dc406b804e01ac0238d9d09aa135c0af87630c5218244ea406b80d601140138047026a171c6b38249065e2064423834f058e13c406a93271b3904d60238027026a37148d0876302be367209ac047004e316426e91a114ae1d8c1128f9a80d7011c013813500d61374184895e826b135409a4045804e029c02293f086af371426b8acc808b01141ab84a5004e22d21abc357008a009c69b84951b590d5e013865a808b009c6e68047008a009c38c87630cb6057e22d872902be135c1eb814714a1057e3948b6f1b6e051e0f78f0d0ae504d603584d70612255a035c30913d5011e01393ec808b3674013c027028e029c0358047008a0cbc27484e30a8e199c40c88d302a2166c15982c101aa22f444084a106ae04745678ab5026a176c5b681ef0e9904d640888c711261fac25d8906808b009c053806b028e0d8c63680a7028e009c03583631a6a04d418d815f090e222c02243798b362b6a0afcb6b18f6179411286050e3249f48b2876306ca33dc36a81ef15860b440dc8314808f1a040234135828e009c1bc8249108e188c053806b06c607f446981510d26002c1598ac7026a121c42041359d7a04d40af4379814e051c013806b06c634d41bc831b16d608947ef4379804e029c035814706c634d446982b316d622a463d8a79044a449a1b1c1fd110212b420784a1032e0d5c0a7900f09f101ae0138147014e0b242b7953311a60c6c1978f611a6a31b41948b6b115231ec112891527b21c9a023cef1008e0de2013c06b028e0d8c01343b5804603521b1c32f02a2206427184e9159e0c2401180d51f3a1e1a0a8c1ff1005009e013830902a21ecc4b54151804e0c240538cc9004e0c240a8806b028e3da41b182250e321d8c39489151866188c12487190ec61ca4112857303de14b41af811d0a161f0423b4363890e029c31382bf0bee17ec2ff90091f15009e0138c0909ba29fa013ce39014e4fac0a8889b0932482c3b187690e521bdc39c864f004d0bfe28e88c0804f051c44d8acf0c0a01ac0538627004e30145f081a31352188c12483fd09be147427083950aca214c2cd87f904c1068e286941e804f13747838a6914f626a41b28027084e217431182490b3646941d941519a6a0c2407ecd690bc62562035c14700d6243c2748179065e03f433384e3014e189c1648f570686061c2818875064e1ffa035c0a7059215bc0d1896d00d64fac1848cc880d701ac18481510cea1c6461987630a1a1ca4296822512e2156c4b9415193c6261c4b589f7147a285c1c5822506ca02547d3949b1f5101ae313806b0f021254254899280d70ca4053806b0e322b3c44d89a90ec61da428687290e7214ac783835f17c24be41c581510a8a166c11a8bc280d72fd46048c2b19e2315c1b2838b0e4e1cbc28687330df2151403583b483470b24053862702660dec25b832705fe223481a81a3061227b44ff836313b50bfe053862706f612dc1938d3506122dac2f2911d13ca3f32011c32f0c423e0433385c5048e0bfc0114f8184923e7c1a84f6f8b420542429c62308b24c9c1fe84df064a01c442985e7009a4be27b0c881095a10ec83a84f89eaf0b2419784e91032243c1a181ff0a06222405782be9e0f13742ad8a689353300426e8a76828f051c62d89a91dc307f42568881081e3b4e250906497f70c6c15988d293533b4c5fd83051dc226a2769cbfb1c73263c26e894e9a4b0b1c1608d249bc7304426c8bfe96d72dac26c84db14a1376e183830909322ee2619cc3312c52fee183830914ca1af626e8bb4894303dc2244443805e09e214ac2c705820e0c06a41478942051c164838310ea18f41a141478592128462d814711a622041c18442828f316c16484a1014e0f940a38487083a0afc22c91b70529128616484a11b5e371a250c2c9014e12840fe86bd0cae376c2438c5b17f60a526edc2c911a60c6c8fb8c5b095a078c3b986eb1f5e4f526eac3051e91128616480a707ca3754a88848709420afc22c833d05291286053862703e2127c25486270bc612826eac2c91b8f17a42828342857f)) (q (ReplayFast.packedGroup 6 0xaa235fc72903de4fd42b94599988a134c60d451fa3ca158a176d20f06365214176440b8c521d8c394904b0ae60452203c0e32a3e063a1dfc6fb26ce0fea1dec34303160614057859905f90db63de830910950d86314935b0c123ffa1aec45906d20c941c3879c86670db486d83cf06b90466987811903c61102174c40d061227f4813895e85b33f241848df6857300bc16a8245299d0a9e527859084231c643b4864f0ee61c2c18d859b0ff20d0a101c21105e60b644a340c981920ae435f86e683ab078c1538338827b0ccc198871e826b3fec8d0403d827a0754182803d05d2080c1de813507060c1c18285290816264c24a85c0840714a42e08495185504f60ea83050c1604d4174813d0c521d8c394873d281a1164433811520960d7c97c8f2d07724b0c1df84d7080d04f61748135027a075418383050a52147c2e0811509f6118c30583df0c52412c3b1876106c21ca4271820309a22f4c4ca82d31081147e0ea8305026a04f417483070c1618a43b184e307061f7c42e84d1132a102e44084e7087e1fea09ec2e903aa0c1401e813507ca0e0c53f843109ae0da422c89bd11aa22043ff813d04e2139437d42e983aa0c1420682e903aa0c142718df685d30754182803d15b909ae7fc901083ab0ba429481d5081609ac09a848709760dae1e88f8884d70dac45e41d585d212ec174840b0a3e09ac45e8e4b1c9a217c26b822503aa2a2245ec529199a2ef46358a8d213e1e045a6485f94ca135c5de426b826a0f44433826b0e5a3144a81451f85d200f466984d71531102e1748a4686b70f441ad42e9881604d428f82e91102103c21f885f07061fea42fc40b007a2a642688cc68ff713a43808295852a234a28fc8f1081700f409a840b0a3e1fec3ffc4ad11024e6c7c447fb89c60f9228fc03d0a3d19a626d8bb68a3f138c28f45b5852a0d0a28fcdd51791102e09a83d109c60f945e48dd5095a3e2210bc4ad0a1100f62058305007a085ca06440b842e00f425d436b894a170210bc217007a14a41b583050b8212541eccc1d09a229ba1b5c217007a14a42e08495195e134454442e985d21344a01851e85d350945dd421786d60c1410b811507b200f4174854c87b33bfc0a3421786d60c1c18287190ec245043b4864f026a085c01e83830c0a05742a687ff09010dae01e821707b20ba438c876122821da4327860506d50f6609a821707061c643b091410ed2193c01e860502ba0dae6cd851f0ffe0c244a884d1135d0ba609a87190ec60b2421e93b50b3646b42d5831b022a234ca204217807a05ee47883051bed0576164843d0bd219a42cd8111090e514c8d641478e321da432787630e7a1814a40859f25b605ec0ae85d8819b29ec26d8c16807b033409a8529007a051c182840b022a0f6422c806d1e5a0ee410b8487124a4e6c1b582e92091102e09a83d1118d0f66182840c828f0334294840b148e051c2438f89124a17041ec83b906be12944078ccc828f033438c8763028e3932205c8bd026900f606685b5060a1fec08a803d08b201b479683b9042e121ca51892506be203a10bc7190ec61d8439e8217081500f679d81150c5e1c643b186b50daa3bfc01e47fb8b6a0c1409a83d110be1ad418f8f3b0ee51ad653384db179d16d606681350a521ad43fd87190ec61d848a085b5028e2d44a1c8b52828f1cf43948147178a04541528bb08b6b1c643b18605194e3724a4085b5044a2eda3fdc4871bb61fec7c485c12736125444089ac8d6b04d41e8885f0a521fec35a8dc88ff727c42e046b58e321dcc3b1831b0d5e16d45db8a87061208940f78c7503821fec46945b58e52136c53286b50ae50f2621e87eb22ea166c2439142819b16d406683c9060a0454206845900da3cb41dc856f0f1f2304243878f124a0d7c46248c1893a0fc66458a76879316d40668e4d148e1164725806d1e5a0ee42b785290b820f243b18719094a33349f08cca87931ca439e83c9044a4cb448a8cdc87932f049d48114819b0b2409a862f0c4e14a421e87eb09ca15bc2cd90710ac60f2406694c311a60d0c1f883270e321d8c2d5944102290fc622c86250f86098457c83f08b6b04d431782c90b6a0f4446088c7860a217c20648c1826a18bc16485b5117b0f44523885f9f12219c243939e8b6b0e0c3f584e5022216d442f48938a1a4f222c1c6d31fa9101e56a8b3a877f299c1348a4a84071cf42878a67149629bc134820308aa160c9618407077d222e2cd85aa90cf11641e881cd20a60d7c017908f0a5521765338a6514e229dc53782d3160d0b1621e85b1261e13a42738297058a0352429c43d01770f4405d45b389ca1fac1e885b30b6a12dc8924841895a3c223f5c43d09ca4cbc14b85e90ac60f2437044bb997a135c25d46f78dee132c2688a568def2e4426b8a548ceb2e6c26b8a5e8977132c545440b87222f6a088c1f7022107d648a840b0e4d04d637b8305161e1bdc33a8027043e1fac25d86f70cea009c0fa8305192e04d464d84358b8e45ec7dc4135860a04d45a38a850c0a10d43a6877718b61ffe440841f0bbe2fec31a4435860a07bc62d843516b51fae1828a85192a2d1c63287818d0a4cb225dc56f03eb1bdc33a8027043e04d41828c9318ca181c286891505161c9c08e84bb03e91bde9f687eb0cea2ed43058027043e0c1c4c786f7022a) (ReplayFast.packedGroup 6 0x4c9c3ec93270c1218a43b187690ec2193c38885d90496153435f881080db01b401c8529003600ac11981eb004d01b649d803980da06dc01c8238836f01b401c82d9036e01b401c82f106120d84271935b0ec61cf469a8add0d6a0c94152811486c3292c26d8b34854b34d413482a528de03342cd87ea864b138c31385b30ee60f44373831b1f4643d42fd81d925d50bc627180fd1bda0df426387190ec61ca4178822503de0f443738915031d0bc638c87630c0a08940f79481140501b60db806d090e00e4294814705e20c2424c83d885e300e40db806d090e14a40a3895509a2282c24a89d6828f1164492871b1f121f74178802f0466009c1f6850903fe02dc1238af880db00e40db83b506c20c249ad87630ed21d8439487392282102c302806d1496245c59b84d11672219c08a8b3128724f1c5a0856f167d01b601c81b7076a0d84184840b26b61d8c39e806d159e0c9408a81470a9a0b2421e888b0bd1051e1528146864b2b3c1da935b0ec245043b4873902ba153419284d1183a120461886e708620f2c195832d292a0352240c1a317cd10c63118f80864b1c349ba859b14ee188c2f1406d876a14a49ad87630e7a1ca422c806d043e4fa4119932d122a0c9408a8867135101b60138867022a01b443f83b9093a4b0c2c0826917b2167c2b78bda88170d84184935b0ec61cf43948039185610c42c58a7f0c121374604886717be0454205850f04d20d7c2c392f9077221fa1b0c361007206dc38c876122821da439c87630e5218142408f6920fe25dc433898112e250e49e389830ade25fa240c7190ec61ca430283b50c5e120411286bf122a17dc2fd85ff1f16091c8a48249113e30cc0ae80048c5f1c643b1873d0e52116435f898b129e13744c78867022a143c0368269293a21fa1b0c039036e0ed41b0458f86ea428c08343b58cce0cbc40c84e902a220141da43618072162c4d1896b06c213443b18a2108b21afa0dbc1b700720ba20dbc1b7281a00e41848a190996152e26b895c8a0f28842658a2a836f00e431381b70c420cbc27686bb004a0bf416b846589720bc20dbc1b70072511a211c249277906de01c846508461c643b1872910ce141c83d8309036d141e38c87630e7a116435f811500da3cb41dc88c1258616042b782690b3e2f6a211c03908460c2479b896a88cb00e42948027043e1f0c9f48603046600bc097850725f10ffe4bd84d512e50aa6256813586d61ffa094c36910a500e601c81350252121c12ac30b22ea103c12a41e786163a32094c13500720c2c29481a905521c643b1876916f237dc394864f0ae60d7c41881e711be0f2415981288793544446941298bbe363c094430b865e2064274882111a50aa609a8529007206a457341e7859210f4a4a88d30dc64ed209ac529007206a40fe8135090e45d427084e51042234c19586fb2496009c38b8d30826b00e427184bd0a5206a40ad82e1026a181438c87630ed21cf432781e7061634d436683c906d21bb40668211022a163c82542118e321da4327877301760c6c20f936311a5079e38c87630e5207f430285290352079c5b583c91172084426d83670fce297c52e87bd0a55084638c876122821da439c8b77170650e40d18b8104222dfa0f3c7190ec245043b186d50e52181429481a9044a07bc2b994810a5a24541af84650a16079c15483ff15c206e40e0950d17f604a2154c3d122fe205c154801f0ee1079e01388a91942092442384e11042234c18d934703cd04d601c852903522b7409a8a6309b62e1a09ac2250a5231ec1b4862f1be61824a40813510a6388a09ac54b026a211c1248e1c8c5f136c57b871f1581152e2948df30c1204d4a408e1d1c46147405d83d1081e199437d41a983fa2204256840f03520954274805e84ab07f446784f9108e053c12a445b85aa188410a8d2c84a33104102c4d714f5018602a8232807300e41288627091100e6128803900c237d20bec4d30409018638c87630daa1b0c3578729081a3674551845b02fa136c5bd822503de018429681b91616142c3d792ca88b7367438c876122821d8c394860509a6135c56b8a5306fe08942cd94810a5a1aac585403984a237d412884130c421f44333832f1032166c2768821068607e47fc82eb295a1a4c1a79053043e0ee401c42518cf2094437e862f08b638ac7f984950a95116e26b84cb09262ba21ebc3d708b6401237ec62f090e1c6c09584590fba24943318f89108e091437e42518a521e3c12886388f1f1fec31c46798ff21e3ca0687190ec61b54394862f0dee345411286bf03de245422785ff0f3a3fcc58481b90cf2484a3cec7190ec2450426b84cb15d21e7457e478f8ff2210438c87630e524fb4433811500da04ac43f835d07721e3a420c7190ec6116435f87290c5e196c0af8867108254cc6ac92e900da39e2420c7190ed2193c15982c90cea4b6c2ef8b9908562d923fcc7f916220946333832f1032459c2788343108e053c48d82c9048a0944175814905ae009c09681428ff314a43fd87f908451fee310832f10321f0c276802710420da41de834f048a20ea3fcc7f914c6135c5cf47f988b21afc3b186290c122bdc26b8e3a8e3f0d9c38f42878796086a094c225050e04a435885eb2699084628e82108f7b142c108479d84920bb238fc60922c91b9e311851d0572))) (q (q (ReplayFast.packedGroup 6 0x7be2d4856107a216cc373857a80db3ca40074049807204a41bc806d009207662559198809304a401c804903de08e4075c2c9087a17a40888343068e1b8c22c83d125d63cb4a2f81d901d615221a3c3432a620cac37d94950a3d07d622c92eb1f460dac28181d90bea43d456382ba83df15642708459009214a415f81ef0592139428085030dfe0d0c2cd831b068e13745978b2114fa07d453043479bb22dd46f28c0703eb08940fa42d584661a04017812f25f107be29480490af501b601c812900920de40a185792332187424382b90cb6057c1ec8b011622503468a86f70a4608940f786bf0e4201b437886012132142c3ad8b09051605bc27f406d86ea01b408341ef8af217ec86385ce80db0474027828b0a1601b20afc8b508120d5c6e693ed02be168439a874d03463d8c2ec4143a8260d6c6e5404988820924311851d1f160b542ff83470ade15c4294836302861b9c1ba810707a22b6c08e804f009201542cd83fb0aa2107c15987990bba1d3423e84d1186e07bc5ca447d94fa07bc53043638492188c28e8f8b0bfe15c42ac84e109be3ed43e1836306560cb419d826100f20352220c5710492188c28e8f8b0bfe0d1c25c8149025e11ca1bcc3790af215bc51d8a490c1a15bc2bc8a3b134225a481484d109ba261450f89f513c2285411287eb0b36437a1bcc37908821adc27b847d0902136c1b3886d0e4e1ccc6f681a312b51206504899113f212044ba44f79402136c4b1447d89ee2812220c571140e136426689f5143e0f44373437986f2178c8cc84ab0c92110423e89e3131a27744b8845926ea1afc3bb44418c9211045158a25132e2834240897a8ccb089486f44418c92135426b896308820f640c089f68c93289c26b89668bc729144d08a3b14922614112817e86f309242b889a1130a188c28e8f8b0bfe1afc3bb837914920dfc50a45cf8c3a141e2fd87c083d707640f081ea877b0ef443644f789b6259a23ec9d709962762220ca1d0a0e09043c1838b08562832211c61311061f949e3441b844a1cea155c3650556156a149c2d70212108a0a4c01d0fba17fca674129825202440458029003600ac04680390a520524a7e81fd0fe6005c11981b3026e21fc99141498252031c05c8091011600b400d8529029215e430e879308960e041fa8d9c829304a401c89210996242c9938fbc82531104a7e814900720c2c23e841b0592234ca99832b09ee14a4149856102520f6a27bc2c91aa630645c28d0915ca18bc2f18e210b36086c9da86570e8d106e01c8149088211f4a7e8238852714a414984f6877f0c2c27c41db8492211c31187e9034e0c2c1b484e1072a208420d88d3268e0cac0ed83bf0b9e1b749a2441b908e208446982610656106a23ec249108e0c2ca7e85a90c92136c2948aa914c229f4597856115ea0b4411283690c1e51e423e8f728c9314a4a7e8249108e16a460c8b851a122b942b083690c5e388423ec0bb07a211f437d462f844a1e022f1ce1b18322e1424e8df089ef13648038dd9180e33f4228930709ed16662868ff4877b0ef4397458b844a04e227bc50d05a23fd224cc59b0295110601c8149088211ee2bc800e888300e40a4847b0882136c269800f09323fca220c529088215ea24ec2251619110624c84411826303c5f18c170302166224cd199065e20646fa84ed10420d0c0fc8185277e0352220c4411a92381c7018b7b1bd2382c240c38b044a184c2d08e62888334ec5718441044a2454393914126ea104a23dc149007215c4007446796d208945fa4325864a370a220cb5d03022e1a205c21f0d2d0ef6387846685ef45bc17b83f886db47c44364325a8c2019a0c0c42b0f05052629481a9007205240c082c92a661c1433092e903d6504a0c0c149007206041928661047314a42bd418184720524294836d0cce0cbc40c82eb108e0be4278818120e90db60a486610a5215ec095812d0c4609243a48847048b074c2774239829204ac096803904720db429181430de209121b6c661064a0db4a09432582560c92122c2451a5905260a482c90e0a0ef21edc44107ae51fc9da43d7888203549b28562877b0b241b0d53309ed0bee97c81eb001219b20a4c0390cc214a40a483610af505260a483bd0c42199c197881905d60bec34983db108e425c26484f0877b1984294857b0c46092427787e9108e053e0d381ea82930524164953302f213da0a4c23907ae0cbc40c83bd09e2459c0a78148877b206419786211b7a1c6c276882107790f5e33080390a520f5c2bd43d987a221ec8ae856287af1984a0986230492147442381d28713143c11284591e5a10641dc82d104d214c49ae42918e16004c975887b03ba0a421b6c6491f450d8631182490fd20c961ae857128250bc631081c6854b36d41c58dd88473198411c424b87120f5a11cc0391b9507ae22c8d58836f041c917406d88f63f8a01cc1b70072031400d802b0a5208cc0368027265e08e499e81eb0c420cbc7c087d483d708e401c81b7015f0db4313808d01860244014815303d61324057831b0ee620ac18487a0847300e40db932703d71ea418487c709a220ba0dbc06d0a5200e400d802b0466009c0f581b7264e030c0488529078a019424a87d8836f14a400d802b0466009c0f58881083e030c04883c50cce0cbc2cd8529003600ac1198027265e) (ReplayFast.packedGroup 6 0x5f62cd8343065605f40538ddf22f6209a0bec59b02fa2ca20e9c4a508561c643b4864f0bbe0acc25287190ed61c8c3b9849b09fd053e26b8b2f09ae15ac0c08b208227018c2aa89051db501ae03a801700d6135c33d8afb14ea2c643fd83091b5101ae2158075002e01ac6268c4f094a1c643b493690c9e311c2ec859b0b3e045428e84d5281e1c2c5ff406b80ea005c03581130c4609243f4867b0492211c0a78afa822710ac0898e3d1c8a390c25293688227135c2159307163611342d08b1280d7175403a801709aa15ec03581130cf501ae0358dd2839f28d41848ea4836f145c385418788b224943ee83710de220b20a9c269220d052622c851710e6137c1a286f080eb15c403a861d0f26074a03ac075002e15dc129867b0c3a0ae42e78233256e4f9206bc4251ba101d62bc807481672c6c0c38c4e815742941a1407582922064197866700ea045c276882106860d3c0fc8ff905d501d60a492730c3a01e433385c50afa15dc0328819065e466430e8627002e0b8415c8f29022e09cc0db84ed04da116403a870701561ba406b80f3016611dc930890d05fa07ac77582d7039e1d5c0a988ab1f2502ce2bb80652332005c0d28009244607ac0598a2309aa27b20f5cba1202628c20a4c61d002e15dc0a487930cf5061e0928e14807300e446541498aee061c794814903d60cb41c484ee83d7061c2bb81491e5213bc0f58ab905f20bec12b8ab082933ca430e82b90aee052414f832d0a4e09120c3c0170aee061c9f841d38aee070e00b867a830f005c2bb83d915f505f638583d10bf617d456385948253134c60b40ed82fa03665bd84db14ad010e82184448073497c0c380ed00420f742b1402381ce0c3a00bc0390a5204a4011801b0052010c3dc8845112e1fcc097811f0116006c047802b011a005c40a82330366405c7f7858d06220cfc80d40438af2008c06380c5018602e40168029003604a429482e10ae246641ce807f058612ac097888907024cac0e185cd0cce031406385cd0a52022c000801b005a0e04015808d0466010c06c867309b63d3206ccedd01b240047f690731db9070e05c801b00fe0314014808f267a0f840e981c28587008c0628579018e15c416185cd0cce1f2a161c023012200a4047812905860cbc91190f50b2d0b0e0118579018e15c40628091011e17442ca429387ae10f42b1829f27110a3e0a883fc8497067461b41ed8c3a0ae42b883b506f20ed42fe91990956148c1e5836309f1074e49588b0836f199c19784ed10063fe20afd3a11229054e18686cb2399052627781eb05f202c4427411790320cbc3339167051e13c2089c6230572092425c806302921b7c01a829308e501e6333832f1032044a036c81909e1012625c9074804704a401c8049004601b41da815f0ae215e403c88df15ce2a846fb811706362de411284072a3e0a2c2878e1709b62c7208bc129007201b40af80791bee2a841da8ae70af2237c7e481330c3a0ae42b885c904f22de4112835b02a607dc2fe82b304ae096c12f855d279e3b445018117202a3fbc8ee901682a704cc04f8235048e094c12b88db0df6063c80f90190bae408204fd4af28b101e630e82b90ae20ed429481b706560cb41ad83690df61384293815301aa07fc03c8f5508c101e603c809f01fd06de30e83b50a523ed41ad82570bfa05420afc0390ac204a401c806d0b5214a427284e102a20cac37d80d503fe3aea0a8c15109c20354410824706861a0c017801d014208cc282875907f5054e27088208047012401181d9025200e40af8559076a054c0db82c9059617f41eb80d309f106de11c81538ade188c12485290ab20ed40a9832d067652542838623057209240db8293004a039c179891d0bce09820dbc107036e52d20a9c2490c4605441a88693001652b40a980d129de159417b926b239e11da0afc529007204a41fe84e1076a057c11c82c90fd60b2c2fe83d72986091c341802f003a08cc161415f8a520ff42708369072a0ed431182490f863ed42b7831b06560cb40f686fb10421594130850b24c60fec1fb835f077214ac393914102be18d43078e4f101e394a0afcbaf1d622cbc631862f1a5d008e02481290072057c310832f03a615c42bc87d5066e008a0e9d41327e60d2c35d415f809204a4125857902be3974588940d1602167c37b841b1a29057e30e82b90af215c4294845902be0da429381d30c02531c2c786f082bf15e42b8865b02bd0e2655c82fa849700e412594128697445c1c49110849704a401c9029028711640f584b90fba21ec058807f00dd0126094803900920ed40368129076a206419786670072050c8cc824b00ea4dbc8b3828f909e13d203ac45925d613b484b80748497199c2e28621025200e41da8143057209cc40c85bd073614a4032919902f20cbc2be840927da111412587c304da13b406b82c7100603cc37483ff039e0b5c00482fd121a4be20e7c1a702a60d2c48980b3034a3b641d68eeb1ed60a3c0e7867f1d7246d4352842121f902ce059842b10f2109c75c8b6e87ff0ffc77b822504f9012609480390a52012403681ef0ae215e48cc861d05720d6c291836306f217f427c83cb81820f2c21b856286f30b0419d825700163f8a1b1c50101750d6e30e85790ae214a44548c7b14f234d45b582251fbe236c18d82351f69)) (q (ReplayFast.packedGroup 6 0xe6415c8f7304ee1724078815b03fa0c34367868d0292136c55f8b2115ea02a41c590b88293354c7128df11c360524368806681e312dc21783270266070a067c56b0aee061c1da80cf0ab2054c07882771592066c0da84dd164e2c845548a7d02fa29820dacc0719fa37645ba8ddd02fb0b4464741538aee033c2ac84591f7e061c1da896d0ad6145c77684e1068a34942fe817d08ee11cc1af848702a62afc5908af5165e2b4c2d088a329621bd43a7415389ba35046038dd916ea36d44fa838b023e054a0bec12f004a00bc035415388ee0004816853905024072067c187076a15ac2bb811306e60a7c0558e0929ce014413b85c904f211ac067815302f9033e55f8b2716422aa457a80cf14c1054e2e4827702a630a45c68e4f1c923444134851305a24c2c0f781b52161054e26882770b920a7ca73815303ca3cb41dc81ef03ea09246c58ba91a4e3aa413491010b0a0e7c9bc424987164f846c841f5a17206fc0da8fd3215646bc97441ef8a0a4fea0f2ce711e0239b46b780cf1a2d0766005801703b253f40d48f5c83b3002c00b83b503b2223409981e50ae23d720f6c4db1c2507961da81e503de12dc19381c283cb005c72d87f518da0ed40f683690732079426d8b17163617240f284db156e4d6458941e58b92352c7068f4d2079076600b81d9189a3a847218b190286183c26884dd1cd2374c1b48d2300ea0b4474f90570b3e15ec218831b159618ca0a4c1491c350726185851707963e8c8638847077d061e0fe84ad1102044c12a84e108b2061c69284a10bea19ac46941c384ee1724820417d9b32395c756910f0716441a0a9cd95175a394c7558d2b1d5e033e1c5815281570dcc70483b50a2e02d47f1806b0462033c012820a80f3352c6f58e0d00ce383a03ac1cd03ea0dd417f400b80ea05f400580170aea35ca03ac1c902fa070c00580750ad635d46bc80791afa02ac2438489022622d20e4c17d0016005c6b9417d82fa15d40e4417d80ea002c0be8079039105f60e485750392070c005807502f9073e31487690c9e41f20bec1cf0c72365c26984d71aaa132c26a817d1a85073e2b584cb09a613540e781e51aae35140a78d3283cb124c8a18d870b4235b415c8d3e839f31243ad814f1a99072600580170fdd070e00580751af6002c03a87aa82933d7c837407980f21ab2035d0c711c23f8a024c4d50996134c6a08d6f029e354a005c06b0aea002c00b806b0592079461d830914461c1473f856f1c6639dc24a87190ec2450438894bb1cb2012433d406b801607940358075002e39ec6208309144e070c748856b1d06181c71b849523421da43b087390e224f1ca5d8e891cbe0ae40538231045e0722005c149001601ac03a8575038701e4571414980160794035801703860b2438281488387005c3dd414989ae36a4009c30914e9002e0058575001615bc00981c28287073c627401383ca129419486290ec245040058013009301d4164814306c201220a1c2c903ca01d400b836109720dac0a18a2f146a4a3c5164013802e2bea005c1e500d6002c2b582490c46129472a86290ec2450400b8ea31c82312c90784d305da1354184831b1c2211546e88a31295a0d74733400b80d6079400584a500ea004c0a4826d09660b0c77682b9014e111429c902a858723bc26984171bde3c2c70f42b98a2e3e8a136ce550c521da439c814f014e08c411781c909aa22720e4c517054e0f5401a90c71fc60534470414984da240c1848128802701ac0f2800b094a395431487610e2245043b186c300ea135400981c9029237ea148d49b07e505260a48291022a31849478c52839307246eb429186e61c240a48e09043e08c4338811d043233ec69441c99b6652ec6df401389aa12e400981131bf5004e602830913e5002e2528e550c521d8438891410ed21ce400b8ea31d2e39049e3919f29760e2c26a81c91d3a0c6c7338dd1046a002c00941e583ca01d40358e8f00ea005c2ba8e7c84e7183c9eb8245a5ee4f1a0f2c07500d6135c8898075002e15d458c41d38ad6052208bc4b90225036638480a680271dcc148801306361962055c5a1228501ae0f2806b0baa01d4122856b0156199c1978819022e13b4410834300f2122406c82e91a762a8c2368643161501e603c8116815701ac0f282450ad601d40e98489015618a43b0914108264dd469d41d3848a15ac0f2806b00ea13bc13681d31b9a196c1ab8dad0b42549a136c4b90226249429c80a6848b0794035801718760c2451182450cf61fec57d424583ca01ac00b8e3318760c2451182450cf6005c9f882490c461fa400b835d15f5091600b8e7f0c121254314876122824dd473b41eb86be44d20f2c06b00ea005c73e94131b96053c00741d388b20dcc23b8e0906d20e1a0a4c51706e61c2470482310dbe19c41998386815718243038e3480f31884333832f103213b42b581491042053c28d82eb015601e20bec11306e612e47048709046219c41c3800d07720f3c1e6856b15fe4e4c57e414f86e638241b484c280d710ac03a806b029e199c2cd856b09ae05f425285d90e9e1d948d086290c122bba0bed4111b96003c1b4845906e6116c261414f80d615ac03a814f094a135c21583290c521da432785d90c9a10ac3b4864f0bbe0acc2ec876b0e46074c25284d509ae2c440be81e509fd) (q (ReplayFast.packedGroup 6 0x33641b580ef018a14cc243854e818f338467785d5048208f428b8cd88187135c66880b9198a0f4482c851d09b602e46558cc525da138c3858cd919de166c06187770e52219a034cce7018e32ac134859f0172331403483b90b0a1d043bd80c2818f136c54b406988b21324061819b0eee1b5439e8069062d03161128bc68187525c31840b989a22a5a057cc430172087c05740b9924202e40e98116817315ac74280b90aea3a3a05ccc43017202be38480ae81730dcc7048c43124208c4338811d01861cfc36280b881872e7474581651a3d02e600582df059e3342057ca290157002ca1d409f9e660e9479a4097940a122c509409187360e640608f868047008c1cc408f93c628f41c58a16811b09bc381408b8822174203ccd03014d00b67f38984803b00bc00e8232802f038c27985a1031d004e03f90d510b1002e03c80130ad6002c00b802c80db18249cc402d8fc6136c48088d88027002c036808f208a004c06380c50cce0cbc2e682c911a5004e005808f208a01b40fe802d018602441e28575128a025c014801b026e004c15b87d71132424c24640138052006c09b808b011a004c988841f0a02099c1dd40978052006c09b80c7018a174c045808d108a252c47482890f4a1fca047c06d001600b400d802b002e24c41198027265e15ea036c00b00da411406380c5013e1f2a036c02d0016005c49389310016005c48880c311ea124c8d087612282023c49a806d0fc64c9c26d88d8811f00a400d808f06fe169c2cd8f91125100b600580c701720244045802d0052006c01580170c3a44fc2bb86610af2244449388af1f1a23d41c0892d089610ac1c583f507ce230a03cc0970ad601e204bc097001601e482280c7018a027e33385750b99025e0058079208a15d42bb8097015e03c204bc0c7018604c203cc00b002e1ec403c8835061215c44984079802e002c41a800b003602e400b87b1061224c403f88af0af224b449380c7018a030c47a88890c2601e404f891d06360cbc7918935125209149a840798116023c12982572026202203bc2af104d01ae0d8909b03624c4c7fe4045820a099c1d08096807312b447286df0b590096256811280270ca403b400b807215d400580130616009401c856b030e07f402280a7275601e42438d5f091a01ac2e494d504ea353c13492731f82441c85881bf1a7a3c62035c22f0a2e01ac7f190c7029a0cac1608173213a066203cc30b0ad60ca40c380778c521d848a08c7b11524dd453c40458016004c1858025007215ac194818703fa0724022848703ce3ce46a7850900eb107ca5240458016004c01c856b03920c2c0128187065218a43b1873d008a38bc62e807509b62aac596816514c501d65c38d0b02ca389a022c3290c521d848a087690c9e1ce41e482b3008a136c03a8abd163e1c4c57940758bb64b6c2d08b1c808b3d3438640398016004c1858025002e06a441b80390592234c18d81530cae166c8d68e1509b62c6a01cc0170016004c0d48c6d002e002c00981a90072076c3fa4039804a005c005801303523ad400b81a9061620dc19486290ed21ce43b1873d0fea0da401c804509b62a9458d8b1302ca084458a4045906e3854108807880732df426d8a588027002c1da8025002600e42ba8045002e02ac03a40398016004c16485fd004a189c00b843d0aea15bc0a1815d07b6034c195815100720d0a009c00b004a004c0da8077028e189c2b5832724e6138445087630ed21cf439c864f0386076453c41c38c4e12dc2b58045045e145c7f180bf089214e481585e4836b002c012801300ee051c022856b0652070c28d848711421d8c3b4873d0e72193c0ec889d09ba2bcc0da8d6a83b307641848917113626a408a806702ca2f2a0eccf69186625940b283e3137d070e2b58231045e117c28b82a700d61bbc08485390415051e0228017015731b49f482d480ef00940098acf061227a203ac0171569004e00580250c4e02ac009807509ca1384410856b0572172403b834306561bec75d4077904207fc19e80d5048e1a0c22182b080eb002c01280ab00260da427d811306e601d42b5848725f20ca445081ef10fe1da41dc8739028e01dc24181b5836a0c246298bf1278e04520daca3913be4f1c51f41478652121c1b9814703860c240da8a168387308c0e78114836b0c24a268a10828f121c45087690e721d8c39e8463028e537418489e329da019c51e414791421d848a087690c9e1d8c3618147246e176c6cf91ac828f051ca1c8114828f1164184804b1ede513451b4013802e00940a381c31b42136c0094147802e00943e986550c4e050c055800b053e051c03a84870e321d4c3b48739036a544421841b58c0a06d418488b7188d06d651793c7145902ae00581b5004a15ac16c837301560a7c9c780512536481c1a341b5836a00920e1c7f7182106d600b8a1b061205f653a84d1185d054e2fe88d30656035421d8fb28293097429d40eb8efa4dd2067c8b30b5e0a42054c4dd1ba500960548575015215e400b8b1903da02a42bc80171b06390c2b78e990716002c58c8ba3189a0b242fe81a9076a28cc08f8497019e25b46e980950002039c01283991fa23de40b185031f41033e0d483b50ade0b242fe80eb05960f6c149832b051d02a60ec856b001615dc27d82e1019e16a42b084e306d2) (ReplayFast.packedGroup 6 0x14f403885d50af501c60ad80950aea317c2b5819902de01c40058589051a2f1c16588270b8a30a42bf82c30282125c1c5824f0b96095c049826f1c124bb405142cb82b602542ba8c5f0ad606640b7800b22760b0e0ad828d00162f1c614857f1dda05041c5905d05c60cf4347416f801616245e3811517ba042e13482c2812b056c2b581990aea002c2c48c5f178e2f7404a8115298a0b0a04ac56b0016056c0cc828d178e30a47768141071602540b8816f1e0a549482840958016056c1468bc7108a15d42b58199052230a40a082cb071609bc776826d00e22f7404a852309c60dcc9768c37056e23ac0ce8fe50216413204ac26d0016056c2c48289060202546a38f788597125c61442c385a61854289859d02ca4fbc0a542918522310a15bd40528c611da158c00b1dd228a2154c00b007a4f7a149c00b07ca33ba148c4d704d90a3e005803d13750a360a88bf282e705cc60c42898016501c6034275885e2a9a0b3c45d1efd01a600584dd193202e40344163a10a059c0b18f45031242da137c4b7085e04cc0aa903a84db09b4181830714f909b60058a970612299212ac121023e2eda126ca6f09b6302a124c4db14ed091e26c8c04819b03346018247018e312a123c373048e00442a64247848e09441b98925095a088a123c251044609160288373095a04b40318237a71e02849ca800c8447002c5f74211809e4e2a076c26901d9083e2bc800b134200f42ba899884172bd41c58abe83eb0c1453a41ef8066008411941eb952a168454841e98b4a064a0a7c607029d079e41c84ee83cb0d34026905e821f04cc097810f08e1076e7b6860083b310ac0f541b587a20c7c0da859b0b2a098c8ca921b0f9d0726134859f0626052c36d85eb0efe13020e1c2431c0903b628793530bda052a007c00f03862b8a007c0ed0b36003c2098d9d1bea16842cf8d3b0aae2c2a076c00b039219ec0078413148e076458580ed1546184418f84a683b3002c00784131bea291c6ce8aa3036b184418f86330eee1b543e790772411003e0e4800b0cf600f4007840d0ae206d469d850d0016291c30a86ad007a003c30c82cf03862b8c6ce8df503b21c7422780ed044a437c2cd8f2f211218fa0ecc50d0e5a14b411280ec839310340058a470aee0c1400741c3838615d433d41c3801600f423d41b5836a134c26d8aea836b429c56b41a98d8e274c557811f17c50666590819909ae3a120ccc1991cda1344590419998aa002c67090e720d60aa41818a3a830f0fb48a781af088a3be41bd8009128223da0b9c00b060632aa0a7c6150c1a33ba04fc3a7029e027a0aec00b27bd0556048949b073216bc01881551de9054e00f81e8829f0ec41d4911881c73df47bd40c999d600f466b40af897a13ba024c00b01c6012405783050f6902be06480491b4e3502024c0c9001607c4024800b01c602bc1828686815f01240648688809303240718151117e00940a78153009202ba0a9c00b060a1e5a0a8c00b0be2002c642830313c1038e53486a701922fcc00585c117660c1c4c6875f104a009426d8be2819315c406481310aee038c5f5414d896245d2071c14d17da002c5d981510e4e21b41af80e317d229a426d906317c5038e26b8a688193045c2b88131030e038c1678173019206a40ae89d90aee12ac03289db13a6278c286845102a505760d48617026212c42578d490aee11440328d7302ba06620d4cd7509622772064c0e3030e13ec06489dd095e23f2064c187019215dc03289e3095e134c75f40c98192134c2bb89db095e352a0b9c57702e622940b9813101c61fbc8b08c150193143430b82cf26ea16840a8824102a61e0c3bc87270e961144214842d0e5621b448a85db160a08941148237019105ce31685f722c204c4071818702e606a44ee89e30aee11c44ed835f03630544393886c835315dc31685f722c2002c09881a91afa35d46b981510e4e421a0d4c62d0bee45840fe84711102103c832825f01ee233c0d78f8882e704c40d4857702e506a6351813101c60b3c30b916108a2066426c81530a1a144c2bb862d0bea458469c8d7f1f461fd20cccd8d0aee3614233813881c7061c005885110aa269c6408199190e4dd4071857718fd0666a858686830f002c181885110aa15c42bb8c8100ca31fc643937501c7168428686130eee1de43bd87290e56193c48a89390a86176c16d822304520e3407186a10c8a1a6a0b9c00b1d7e352c6a68c7716ba0544112869c82bb14340a941518b4218448a0873302a24d420a9c5a10c221cdc95c877905c64d420a8c2e3160905362bb8f528287078c375413197e204c46ca800b0cf904c655e87b70aee36040988d9700162fc464182cf0c2205340a1913f22b6045c2fb8d8916ce089409c891508a21cc46a886c927b605b20a1c14317e105365f884b10287050c4ef41478a1e089416f88ad0c8e1b020a1c00b0606320a098c57700c9045e5f281171ab6002c63c83050aee358a08bccf30a5201946b281171aba002c63c81f1063e2d7c112951f0af2358208bcbe5001631e418285711ac5041678a8f1707620e9478840f1841e0932071c28d1d95031e005803c80d301a463840b981722a5a061c36d26e902e626d84d7017232ac6688cc5190a0f4427184e11972030c670838b018e33ac21e86b923020fdc2b18b5506be))))) (q (q (q (ReplayFast.packedGroup 6 0x2c5c0988423164906b60ce811d035a0494091895b03fa34c40dcc5790aee097c579811715da0d0c18d8164835b136c5374107842e15e48cc81fb035a0494544915b03d6091431681b90aee041a0dcc6031506199452641ad846e07ec2bc862d0bee4664543811f035a26ac49e800f03fa23c40dc81c1037a142426483ef1f05091611b81fb22b646646528125152108de31685f7291907ee316811d0bee11cc8cc8bb709b607ea10bd1610c5a04748cc8bc90bee2a640928473195907ee8cc8a64835b46643349199023a095409289ab11c6003a083cbbf024a2a3a079c18901e6041c03f41a7910248f41e2939b0a3505d60fd843f042d04b6031805106e604b4492823681d30b6c29c817480ab031c0d382c3090e03a40d6824515d22bb42678055158909160d684dd09a236ac02a8e2c835b419c6f340e9834e0b0c243849501d2128c0b88055848a01520d3c4870c4e069c7ba8925018e06b424a8e3f15e20dcc26e8db0835b05c455d83731849069e06382c309c6121c17b8925034e06b41b9851a835b05c424a8e44834f121c16184e305ee249422c871b05f206b409591751d9a13940d384c8835b06b42ba877485f31814243892500ea255426e876d06e60aa217bc2c3090e189c7468327106e18142ba8f3900eb01d48ba42c38586019c182800b19610b0e25282c285db0a7c7d2429180b248ba0bfc03d19a215c466582ed199e14340bf8cd322c20a241458a8d023e0a444d842ed807a15e466842eb805e00a441d9252828f0bb4087c2fb139603ac17b82fd021e0bfc4e0410f84020bac4e784ab124a23dc1b9811d13862724307830b05f2051a02ac37300a2155402a810e8617068c10042fb85f60bfe26d895285f70bdc10089c105f60bf64e284d112a50bee255836a85ef26fc26e895285d70bac14484e3138a0bdc17582890ece080217cc2cf0016269217bc4cd13810bb614482eb89ae254a100c9cd001608044d242e989aa135c4ab410f821e11e20b2c16526a1068e4bb837d02a215e44c184ab0ae246644bf896f059e068c393886d06be202a0d1c6130a1a1ccc0d1898709c652644bc415182a20b862bc804882a3054407542db8aaa029a0f3c87b08b20f440f3840f0ac5009645f802485b3002c1f240c58c0e0312089c8bf022503360668c5e809f013c7a142138bf6084a16bc00b07850b2e2ea80488587124c08b42b782e206962ba8048833b118c00741718092002c63f8beb060a15e46c141658a1a16843bb87790ef61ca4395864f10da24e41cf85d881f30a448b0406780160b0c621857717d230ec16b82b7090e03ac0b28c3d0a1a2ef460f84b507160504939856d00ce0d7c0d2852b1fca1cbc0b880f880cf0a2416b806720f20d945fe821114e630b42a3819d20990ade0758165187a2ef41658c410586310c8b08c45183e1a441c5800f092e05041af8155056e421216bc2cb1882059461e82c31886307c1c5800f2a1609046224165858615c462140678586310c2b88c3d0596310408a8b3b17d20a240b2873f0e56019c60f42cb858615e462142c385962cec161811500162ef40638c3b187a0b5c2ba8c4085af042c14442c3a7da031c61d940d05860042165c56b0595072618f81c88597031c61d42c386e6003a055c0ab00450a2614482cb1a3d0a265ea82890586186c16b42cb80160b2a16bcd1b0aee15e468c8d1d19ea0b0c14885f70c323434690869106be0b56238800e85972f541828c6a858718b4148c4af001d0a36277866303ae21941774289938e002c1818c6a84df073c4da424b8016162204ac09516a9083e97680a684030c1407541a99486167451e4175835211e2075c24b01d605d42b8899a82eb268c306898d041e267c0ba8997085650c20bac0eb131a131c107899f134612ac0ba89990ae2266c10085f708e2264c1af8690840303ac99b84c682eb131c07584ab131a083c4cf89a30f1a09bc0898427131d03ae4c684c71346083c4cf89a10402266471c856b02ea0dcc4cd89930b423c2c0758211022903ae4c9820f133e268c4ca80eb297509be1378569133509be4c9860f2861084640b845925f20844975424b8496265c26b894e8497253c26884e31329080629482a8835301540874175931a12544c941738c3212da072c1731e0a0394795417381c2037c859416f8352063c1c58fdc81f7136c65640c58c1a184c72b40a393ea2dcc4b44095818a3362011c095189a15d45ee8c5f00162f1c0118c63012a3134051815b0b1215ac0cc8f3d02161ddc08a86d5241209b415c824a8147056c1468095189a002c5e3802318c60a245ee831f0aea317c213856b0542066204ac26d012a002c5e3802318c62f742688c3709ba06d4144409580162f1c0118c6317ba0c7c1698115298a143c0a5859f0b4e317c038c56f0331008e148815b00e20254146884500162f1ca6280a304da136c0b98c290afe050407d81990af6008c1c582c910ea41a48b68dc681f707fc0fb85c709ce0352051c00b178e2f741698095298a0a440ad8071189a04542878589014645648628c290ada050482781751dce097412f8a5b0125028e1648343063612646d74095812a1f7c0cc409580e214f404a8291014603ec1a18daf0af503ee164857a814716c42bd409582b6211404a8c5f05924c3c2d880fb027a371c0eb8200812b) (ReplayFast.packedGroup 6 0x22c89d824f04ae0ab42c980db02d22e3c24b8b6881b725ac0a380d1930e28d43178a42811707dc2ea8261104210dc20e83cb009237f418181a880e715dc00191612332336c286801700e60a2c6394073844a2d5a018c62d0bee45848cc803100e611c47a440738baa0124018862d233201cc04585770bee11c44be409189b6328a045c00300f70e2c12040738062000c00b91990aee32cc2868b4b044a0a2c63440318c5a17dc01884fb05a900c631685f705aa46648ad862d00061754181807300f600c402480170c0617dc238808b26ea1de438a872b01220e2c0568541013b0b9c2f784848123000c8b081c503fa000c26d81b881170c0c2ea8049026654942bb809104b2022c1c58a0f07d608940d1408ba0460b9c7f2407b8062005c31685f722b64584238800f00f604cc04894a7011e40ea03dc25d04b2097c2ea8049000618b42fa85f922b645848cc81fd008a01ec0a688d324e6016c52d840f0706233c250916d097a0f7c1b483f9043a0af401a810101160e2c7288b8f0216344a045d123215642e406d8fd280e718b400185d5060600c42fb91610b421674238800f00e60c0c6f64073a2b645840228e011e9900c62ea80490006005c31685f722b645848cc80730062168c2d0859d24e60124018809d01a2022c171853f1e621694084903109fa40ea068d13b04a6095c06880e11e223cac7928ed50d4a243407240e18716023c71d8d3111a604242d240d184ae094c068910d07520e8c07090ff0d4a432a068c25304ae443407080d1075e43ec35290c881a3441435290ce813b012404e808b2276048408380f3220a094c12b80d1219d04861c5808f0d3e38ea083c0491dde3b541728f310412007c0178fbb067a065a079d13b075e0ea487d825304ae4324068c8f322190276173853f210a3bbc1d7907881173dc478d83af07524392039c049002e18b42fb915b22c246642e4809d206601cc0458411055e0a8c156844b08920d0c798847100ea0b9417181330afe3f6a018c03101a244c489483a31e9d0346068912307523d02068c3a1075e3d1a018c3990b5e0e6c019803101a23c840ac82e7210242341d5908a80670e641cd80331fd1016e1a191f72481011603a8120800718b42fb804505aa15e41af80450006005c31686030bea456c8b091990aee041c02d8e971d3605c421584d5294a132c6e78e951f46399202dc05b0ae621ac5d284d509962dc47d18b9280b70e14393872f0e52450437c874d01e608941148ba717122d3c5d58b630922483c1bf842b076e0c0c19085df00b60eca079c7310d921cbc391872722820e1416f8219059e01244388cb519c6337c215920f28f61e5419180f2820f332c73b8b97059e0894a9740f3892213fa022c0450af203cc082c0610c5a17dc238916103fa22040cb85770536061c12f8f89119d03ce2bc862d0bee01140b6847100ae000c8ad9199025e00bc7d8857729360afc08380f302c2041466a8303145904160828b4f0606068a082c225020a01220b0c5770a0a041e31685f7008a05b423880570af20d7c03085f522b64584284841f22a2061c03782a7147a28e4516823f146d01168ad8045020e15e470c41078af20114001915b2332391c66f8ba708a20c0c51c810709b2375a083d15b2332337c001862d0c0601d4753857728d63a5a022c577008901d68cc81fd20ca18b42fa915b22c23e8c1e5825f119d01162ea80030c5a180c2fa915b22c24664022810709b601d45488aef163a1a641679478808b000c31685f522b645840224107a2b6229a03ac8a909b613347d18afc808b2b7c7068d0509a237e40228e170c5e2dfa022cfa31151000e0b7804522b6304c030800317d9018631685f702da466481f4003a2b615dc083816f23322f040228c130af2314c8b08c570c5a17dc0b6847100ae180c2fa807501d604bc15f8141092e00bc0308b3f009e416c0b38003050241541a0906c80eb07f48ba807502c20a6c0d7823d022905be033915b09ae29da083d15b184501168ad8248802f005c8ad8237008a02ce1248c12808b06b402280b3023a05ba022c0b3046e005c08e862d0c0617dc8ad91612332041c00785bf03fa238c6989175053624f412f8a5b083e16bc46788d309920f4418d81e503d604940228d4c83d72c7c7b38b1c820f2c8c0928e1c816708dc00b915b031d005e2bc80170166041c316811d0bee458423981c59be615dc6f781171bd6059418f8cfe802f02cc08e85790aee005c024862d0bee45840e2816d0e3613ba0e2c38b1836305c1208c10838311cc0074017802e06b611b800e802f047431685f708e615dc2bc80b3020e180c8ad91612332012418182dd0716005c0fe88e31a6245d414d893d04ba097c52d85af119e42847d490ad097a071417a401792b2005c86f888e82df15e4698812180fa3e540a640b3824205bc09281ad020e0b3c231862d0c0645842bb8ac1016606f62868dba835b458457b416f824245842318adc824305bc0d6819d023a46642bc8577037a048407581fd1a62238c49e8a5b04ce122c02441bd94f629a453a83670d2105be0d68451033a118c083862d023a180c8ad9161059e049409185790aee06f44b0801702de143423a41bd8aee15e48b0919903fa34c4471807d04be0d0c0a6831b0b4a107c14d802f230a233c22482bb0542)) (q (ReplayFast.packedGroup 6 0x2c54840578ae2329200bc029002e0c240ad819904da15bc005856b0192336402b806919de1f7c673862f18e100a603d8529002e01bc03a8059001601cc26b802880f701bc03a80590052002c2bb8aac80eb00a403780170aee002c048811f0016143426d8c67051608945a4405989560022018c3650ab651cca58402980de005c02c800b0aee00a4547815b0af201240058031090e12ac03a8c73197632b4168869480eb002c271807502460d9c22983bc80eb002c54340298af201242bb800b0c1a01ec286807500521e1c65b84ab1b7632a203dc00b151d01d62d0860d001629343328a8880e7427c0bf405980de01cc2bc804900162a5402c8a9880e701bc8b08487002e056c00585790aee01245478a8d152a134c5438b0f09762a2422c8325149a1afc54986f303b20842037c26d002e0c2403784d7015501be037801700160c24271852080df002c00b830902b601bc2ba8ceb04960a4c034826c80df005c184800b19b2143413680170612047c0058cd9012a0a2c6384017801601bc5e08017176501be0ad85710ad60aa401140178016299400b806700e601bc0044073801629940ad8023055212a42ba80cd09b62edc35e860714ca0dcc0e7811509a200445dd40178016005a037c4ab0cd1018626b87c480b7072c3a240578552092a027c459247901360eb8ede808b262412a8a8702462992004c5790011005e26b8a64801300248cc8017008a15dc5df4045805200248b09199002e2f240018bb900f62eca00bc009002e2f4400b8117009e00240148003063e05942bb8c20802f013c02480290006002400b80eb0302019c0268273008a0452027c009002e03ac2bb8003001245846158bf5005218b42fa915b189e013c03382ab064a302408a8fa309dd013e0049161020a2b7200bc0090006005c8ad91612332013c615805717e9013e8cc915b002e000c014804f00b6015c024405b8006002408b8165063e2f42027c15b0012000c00b915b233215dc610804f02e1015e0ad804f8282015a014c04f00520024001801722b646645e280eb028204c402bc38b092e055484294052075013e004804f022a45846308029000609cc098404f8012013c0828250809f00240948009182e019c03a82468053309c004c0290af2015c46b8057006215e401480030c5a180c8ad91610aee04c400480610916003c026804517063d343324009a2b649cc2bc802900ae15dc0278e11000604c41c580310012456c8b0919922420744007804d03fa01d412f805b1e9a44c2027c003005215e4098838b0aee01bc16780570062002400b862d0c0617dc0de8073133a022c81d82d5009a07f4027825f04ba01f41a18ba10536050c7d7408ba2b649ca039c00922b649cc890406f805215e48cc8057153632a202bc009101500c6004862d0bee11c401485790262466402b80310606025a02bc0290af204c42bb8009002e4664099903500ae3c741818cd680af40d478e836728e900c665b89b9091e32a2004c57900ae00c40148003002e18b42fa915b22c215dca4d81711c823a8c1c5830314620024030903b00de39ec1398e9d10f645ac8ae8fa301ae44b2037c105228d01867208491091639ec0828e1080af00c401491990aee335a018c0290006005c8cc850d006215e45a98225051631ba018c579059e000c286835f002e00c49d0852e806300a40988303059e000c286862d0c0608945c589831b762e0c08286748053000c018835f005201840d8806f00c2015c2bb8303141d01be001802926ea1de4395871500c216842ea862d0c060124056838b013a24e2030c02900620d7c00180c322b600c4a4d80570006005c8cc82b70aee26cc6598497071640ec2b6816280b3060454640578c5a45842fb80310aee002402b825f00b246642d285d5067a064c8a381051eb5016646983430312070202bc05723320d048324057a332015c19e8d7680af46640188577001206548a3804d22c20d0c486828c805301cc8b0802900ae51dc8b0915b0baa01cc018949b0052015c0248003085601641818a1680b30e2c248912d298e537a02bc05700e60b3c001801722c20b2c02c84910aee39140af8225171d0166039802922c2005c00182cf0aee016202bc02922b600c4a4d80730baa466402b806f1aee4c641a194c704ae018402482e3013d01be02b802900e600c40f9915b22c246642bb8009032a05648a3806f2276094c12b92070cc63ebc37b406f867a24da030c0e300910026175800880af01cc00b80570312060c12c902505ce3faa02bc03104be00a48ad949b00e60b3c2ea8003002e45848cc805b068647dc3a8844b0aee09640248057085601665cf8e7f044a057a02bd12d226614fc8774029a2b600c4a4d80730baa005c31685f722c200a402b825f00b20414469814d00fa078c91e857724a606bc82940599d02018202bc02922b600c4a4d8073002e45848cc804d00c2015ca02812f005e016484282e505ce446c10490ec80c340ec02cc303011d00a6018862d0bee4584014805904ba0134a53816d025e00bc7d8404da3322a72014c0310baa46642bb802903fa0414832925304be013409b81e911a500a631685f50bee1754018857722b6526c03991612332529c030816d0fba0afc02780290a12061c92882a700de25ac068810e805304bc014802f0312) (q (ReplayFast.packedGroup 6 0x6e27684eb000e138c02b80270036208404a93ab03de0074015843500be3fe4333803d27e1017e03e81f901fe0d0c02f863b0b4a084c17981908057001c02b8027003a19b40f78ee50091006e02b8027000e00ac00d823280af138c02b9327001d015e0638095013a0154003800b1a02015c314409d89d613b441083d1013a07e43808ff9019502761a183310c7a086a02bc7630daa002c00384e309d613b4410805703f20d0c18d8ab31b4a368c169830529ae2cf202bc0070ed2193c16b800b09c613b402b8ab31b4a0c140338c471b8605c204ac2a9000f138c00784e30c4e027400384b905b5001e04e932708b2138c04a871b124a3b6c1b88537000e3cb455c84ed07a618dc31d8821104e0d0c787917a812b025404ed32708b2036429c92f9124a062c0958f2d012e0cbc31d8202812f096c1a1409589c6189c25c4091a64e130a047c7010685022e87480a6806300c43204015883a18f400a4089801606940f840879f8e0662042c4b10011020e00784af00110206248854e80f7002ca174075860a32fa039c9fb0606327a038cd7100ea39d403885771cd501c603a8e750ae201c47378c39059e01d473a8073001212bc71886951bfd01d661c800b284d01ce0018a2080e3002c663406f80de01a417785b91e7e13c2037c1fd0eaa0d0a034c2cd187d015e2e384eb01a90126271800e805b000c011c02d130a28cc0118a4101d625a43178200805b008c5208575148a26140a3800b137615ac08581988047008c5198057005a012425f881f143d00b6034802d13e901b629c847680d3008c51983730022131202bc969004628cc28b84dd09b627d49768a068093008c51980a3060209d2011c969004613744fa402380ae292401189690d520122011c0230471015e4b4802d13ea134450f8147036a0a3a024c4d1143d00b626e8968804740a43dc8023058a10f42ba8a3301d615bc00593b502a206640a7859b130a199450a40238aea00b42ba8a3313ea15bc0cc815100922924306850d01d6002c4dd82cf06ca3fd422782c9028e0a2c011842f0a020afa024c575146603ac0bc84e31376287c50a802d059e115430b813900e100c6037800b009200c42ba807a8093015c018800b007a01cc024886300061e4426684cf0996216c42b802510d101260188307060a01a4036800b007a01cc2ea80eb00ea08c4117804900620204314849f094a20a401c806680eb00c406c86291046127c414406d801600c4304860b10c1015e018800b007a020c03688331036207403a884909c6015a03ac0310c4e033403a86db0efe3cf4042406d8062002c01e806900620c1403640858ad60e12036c031056e01b44304083801600c401e80830aea21ba041c031007a0c142ba883280df002c018803d00de21ba03dc83d060a21f2034c76300161b54042808700d2206c661881c80e701cc4374075810a021c9604073806201be182883280d31b5499d8031060a2132030c4e31f45015e03080668097000c07540318062012c00484ab0962015c001879e80af002425884db00061e12025c7f10096136c473404b8fe2204c02b893f009624bc04280890106021c42188951fae1b64359874100de0a147a885868097015c49f88130096210a02bc8430fe2204c0418087112a4cec36c86b325a2136c49788e700de3d2c05a404b8106021c3a14031809600c402b84cb1211015e265805700061e9a02bc009095e132c46884db0fb500c648f80310011012e02b806900960a2426b87cc80970674004804b0063003c2578030809701cc005804b0012135400784af03ce000c3cd404b8112021c03a806126761b643a0804b11ba4b94476404ba6761b6426a86db0efe1d0436b86c50112021c22c807b128623349648587009624ca03dc089010e4b9443b839711f101d6044808700ce248c48c933b212a4b92039c57912922244039800b10f901ce042808705a60c7c18c86db0efe483c47f40698fe2135c48f405780ae01a426b87f080df020c04392d1125e13741b988c880d3018403484d70f9a020c043933b0db21acc96885770fc101a626b87be80af247c007950b0063000c3d6402986be0732011c383261e17a408883430ea21b8a00bc01b08fd000e00b8303060e008c2bc801706060c1c01185770006005c1818205002e0c0c014894d000500a600b8303060e008c005815b0ada15c4939800309f6002425a8049085600c40a0802914ee299c155838b0a1a0c941698a6b210604542a9829f14e20844116925122be1522018c003002e0c0c26b8a6e8053135c001c003002e0c0c18380230af2019c00484ab006204540148c17179e042c59a4029802e0c0c183802300ce15e42bb8049000600242558031022a00a426d805714dd00c6018801706060c1c0118067001212ac2bb806f00d22f5a037c003002e0c0c183802300ce00c400484ab0af201241268057179e01a66fb84e3036a2b7202bc69505a61ad2018c01706060c1c0118067001212ac2bb8de3002e0c0c183802300ce12ac24380030af201245688031181613645fc403180ae00c45fb40578d2a13645e640298a2618545eb8c4b18423d646084003802e0c0c183802300ce15c400184ab0165005e0058029002e015c0348571199501a600b80290016135c2b88a9080af00a400b800b000612ac02b84db0ae2) (ReplayFast.packedGroup 6 0x1c0398b2709a2005426e8f730ffe3772039c005222d01c60028f73005a001459384dd222e3774256812c80db15d43848ee0805b0014016406988b20052002c00b0009018e97c801480c32c640f68007163201a458c9109110212b44928f8907da02a202dd1610962000c25584e31f9101564ad845512a2256c4b08963059e185c2cc404988022a7c0918a66804f2a5c30b8af4800f0aa40164005804e15d4030800f00aa009c00280070ad652dc3b09141009204541828ce919ca4dd466e4049800e0124013856b28b60dcc03080550c4e016c18280cd039e0fc202dc0070092009c2b5837300c2015402d8d0f199d016ea5b87612282516c0e7943900b5018602a802700920014003800300c215ac1b9802528b603ac111830504de26da030c00500aa001c03180030c4e018407580cd15ba4d5c5fd92da80c30c140308d07289a2a62031c115060a329a030c0fb09b651346544055800a015202dcc7d19c5012662d8027014e08bc118821f000e000c31383830dbe2d1401c806d01d60804074811d0ad60b4424385e105bd001601390450a2e016c03080a70092001c03181fd0ad6025c002934700ed018e00180fc809308bc024862700721b7c03680070ad6018a030c05b004e145c02490450c4e018410780250ad60dcc1178671000e018e312826480c3001c0308f49060a2b72030c02700b601440308495093e32741828f3a80c30184031914280c30c14478851700c1018e2cd81b71bed01862b5806080b7009c822800300c60c1402d80ea80c7009c0318487001e044c5a24063801e018c01390450006189c0288b450ad6074c15889b5000e10ac9b482d880c7009c822822300b7003c0e98b44807b4f9c9174027807a05740038073004e01e422c8071095a201c2728063124a016c0d34071807a01c41828ab280f301c4182803d12f901d60f084ad11c5009e01e802680e701c4182803d192101c601e8bbf0c16014403886290ec2001c627839117ad01c624a8c2080d3134400a4005a2f6001202bc36500a1011e2cd85a1010d0056005807500d2005402b80731cd22e542ac8c37044a331403c8071282601ec7388d17063e547c0cc851d1216000c0118881095a20ec0ea812711a61bec12f804680f70b3c0e48d1680f3015c03480731cd201d4581890b186e2e5400180230ab2504c0108e710c5e345a03ac05700e901ce02b8069005a015c03480731b8201e473080250ac101e602b8069282101ce02b806909ba2c0a02bc17b00ae01440398079177632341848025135d01e6182800700e230745e98495063e1dca039c03d291d00560348079002a39cc01e8e66802b0054039807580d21582039c07900ea01ca00ac073002a01e403ac03d00e9005603c807300d239a403d806900fa000c00a802280fb01ec0348b95044a33141678b0300e218442b781991a2e14341458139023a047c22794f7004501ee034941280f301a403c85751ce501e6039857500f501ce0348c35186e00f42ba8c2e80d3002403484b1095601e40398069001212c400184db12b901e653884db181901a60418069285a019a034c0030a950086256883b0a4a00bc00f84e902ea09ac7fc802101a9019607b850122b9017e1b3805185c20222024c231011500d62e182868057001c00784e30c32158200dc0090a0603e400d86190ae2002428185791e1e0cf43ea401b8036187c2de833d0c7d006e001802b0aee15e4004801b090e019400784af13a20ba40248a23141a27ac1c58034809303e4512403586ca0e3c2ad402b800e000c01181fd1b9500861388f908037140c004400780be00ac01a80070016006c0108519009214dc0078fa500a1012603c800e804300ac005801b0a320e0c02f8035000e13a401083310df608ac29a83f2804300ac2ba800b0036145402f84e9006a14642fd8383000e008402487d50456208405f856311a6140476d8068803700ac01a805f00420e0c03e8335001e006c29d808b09d2025427381fd0f922084130819103be234a04ac02b006a017c007856b09d20e0c01080070c4e12dc27380f5224a208405f81c32969006e01a802b00be008403e800f066a0e0c00386270462025425b84e709d2006c89280bf014214e41fc409583fa0974274819101e2076a03ec20f00a2044c117810d08d652aa03cc20f0e1201e41b982ec80bf002c015805f0a2e083c003817a80d3000c7e4405f805608bc015803500424114003866f104e171431e80970f121dbc04a4035800e002c743402180d200d402f86210bee001c1c1807d003e008446a883080ff12b40bb847080fb18841c18069005600d4053805f000e20c4117803880d300d43108007000638e41828b5b12a100d6015805f0c4217d4003838300d207dc0ff81fd068206ac0ab807d06e60dbc1bb82b5026601fca718035012a08bc1218260812b07fc0fb80b7222901f629d876f0a0a0fea034c02b0bea18ec03480970a7501a602f84e90056017c310863b06e601a420785b480d31884284817309ce0a5202fc621000e015e56c84ba8093107431f402b801600f400380279d660c140be401b91f60f7200ac2c911a618f46d740078c4e138c00384ed0036012499380270b6218dc00a85b70b7201a435d88bb08c9009e0038667007a138c9a780070cce00f42718ab309ae07d200ec2970e01)))) (q (q (ReplayFast.packedGroup 6 0x1b4011402b804a00a42ba803100a2044c00f85a10c1a109c2264029804a001c082801100c241d2012c1130022009401584e3002a1344066808900f201ec068861308aa0b44017858b000900960038051022600440628025000a00cc21e803b09c200a405980a7276a166c24e809480534cbc21e811309ca00a42cd86e1242100a631887770e5216ac014886c80770044019843d0226009400280c5002a134404381150076166c9da403b853a4bdc31840338af6009601280068063034426e80d4803f004408284e3010e13740544007802203f427180fb00ce0da4270801f006210f43f582c90ade02eca6188d3000d007e01980fb01fa007c038805d09b600ec044405d803e01c401980fb01fa025c01dc1b500b9007e01d8067000a004407e84e30066167c03984db012e03b4005801e80e7019c002803b00660224076831f00df002c03b406781f615d4018856b005d017600580b88077033426d80b68067004407e84e30142136c043403180e6136c068402f8022009407e84e30a521754089802d02b600c415c80710b92144c01780cf018a150439a872b0e7a1d3ca2a880d00ba176c1dc841f07ee0fcc29c90d10066296c7a3403380764a0c13d8207028900be01781128063166c0db80f8805f043c26d8114804b0044012802c802300440198030802301bc07b80f5001e0dcc008807108b24bcc0338567020221fc08983b9237a0c7c005802e806701bc07b80f5001e0dcc008807108b24bcc08e80670b3e00b43848107043e00cc2ec874d0d860b7c00582cf005d00ce22c9327083e3b3c0194029805201c2037c101000a041c03380f5001e03dc005802f036a01c4287806f01fd019e03380a309ae021a017c02f0155019e00780f708b24c9c07a81070016000c01180ff02020da4019800500ce1aa4038850f00de022a033c00d0af500ce9798709025623aa018c0d109ae02b2017c4d700ed007e05080c3063e025a006c00b001900763098474801b15e4015800d00e2007409f80f4803b003403885b1003a071c2fa95150b2200ac9da8355110a05aa00ec00d00e23fdc2d8802b05924ed41aa82970872086c8858119027a453c2fb800f05de513a006c56f022600ac289801f00ce032406582d3001a031c9a580e308a217cc028400d8aea001400f80cb01920b4c2be81110056019c1c182c90ade044c289800d01c601442a982ab0716005406c845909d649cc00e94d5229609e49da802f20a60fb4019939a803b0b4c2b781130a26435c171814b21ee166c00e401f80a201f400f807f001a027c2b781130a2600ac05a8575000a0b242b7811301020d7c01680830aa6005422c92f9081600c2040c575000a15bc089802b016a0b242958081010501f600f807f0aea0014164856f022617541128051122a1cc436482df023a01f404e861528d6113c2398477090e0d7c2a780e480fb001431780f100ee0014112851300de005403e8725122901f6112826905a21ac436b873f25a20a0c7ea94d728de1e8c06e819f063a4af2037c22505a2116429886d70e7e3f5414c87a2806712e4018c47108ee0634130401f85a20b3c04e400d81ae0144129825704b215bc0898575000a143489d8235001a03cc06480cb00fa044430a82d301c600cc1c58545217a43cc7928735044e088400192830e521a84328851108ae00c2006c57501ae01c40288257000a15bc89d823502260e0c001802300de007c017808f042a113c0068225122a1c9c449809d011718bc03b400d889e143404f808b05a218542af92b91e06036c2cd835f06b20032047c0510ade044c286802b0bee180c0078091013e02d404182d10556154c1c580db002a151427590530e6a0ee4394873d10da16041af859b08e211dc14b818b011d0246028850d044a245439387330a8a0e2c08a868501c901be0018023070615d406b807100a2095c2b78113000a143401582091c0a093c1a1806f0bee17e400780d30b764ed4223883b06d2121c0c2818b0122046c1af819b0a56153c393808301d2160c07240d78ade44eca8a85f50a4a381203fc02b001d018625680068057138c0158061078e016c2ba8007095a03f2030c05b0aea0014015807100c2138c00a80d901b6035c005845501c2185ca35402b8b620184271805b0056045c06c82f101c2071c27181a100b617d42c8807f0606008a08bcff7058900ae7fb82c50056138c0e3406189c6133c00a4005800a0182013c005004d011e0028046804700140114115800a082a089c005033102e600280b882230014a62410f800a4372086c0050549041e00293f2820b00142ac4101800a106207fc005222103f6002856081f700142d440f9800a09da07bc005282503d60028dca81e7001441f40f1800a1fb2074c005197103960028d1081c7001461440e1800a326206dc00516e903660028c0681af00146da40d5800a3782068c005165503360028a60819700145ee40c9800a2f1a063c0051831030e0028caa816f00145c240b5800a2e72059c005175d02b60028e8e8157001466840a9800a3792053c0051cad028e0028e9281430014714409f800a2d6204ec00518e1025e0028d08812b0014631408b800a2d52044c0051551021e0028b2e810700145c6407d800a2d0a03dc00514f901e60028af480ef001454b4073800a3892038c00500e2) (ReplayFast.packedGroup 5 0x274400d4017800a016400b80630af20064a638026803300142bb801700c615c4004862b095e016400c800301d6051c168801d0b3618fc0f180152122001400484af000615e402c841500420fcc4e84021800a00242b880030aee12bc02c9173082a0304075800b002e018c1f9801b814a01ac4ab896100ae015200cc005002e018c02c80ae802f001400d802b001215c4257801702a601642bb800b0f6600cc00c808d0009006600280090006006c315802b095e054c2b88017001615dc3d9803329b24a6ca02846b21e20034073839900b20fec4e880390042105401a80188043000c16388210f160774010401b800a00ac00680090ae212bc23580170c5601648b98f0f07d2006c0eb8d930dd2430400587b321e20982015c005001212bc02c80b10016001400484af0aee1ecc2bc857101ce0e6423581530c560164a02803304ae0b1c160929b0076010c1fd803f0006274401c923b004300c4010802b215100ee00280090ae212bc0a985770f660cec0194035804200d484140399eee221c7e540359f5a43aa00cc3f51d8200647938f1304fe25ca019c20d068500762658a25141a007c22a8a230a1a0072018cf271e3e3bcc9128efa805f25bc11289b2805b002c2da4025800e007c012402ba23243ac8ee9102805300b400180eb00b215dc005857900b615c4014802b1b4200bc02f85330e6231d436493a6805f002c5028a0114120fac4d5402b800603ac02c85771b4208941be402980520014042802b009600a400280850016011402d84f3005e0c7c014805b010a13cc2b8818f000615e416e857712ce547c4b0402f800a002c014808500b613cc2b8818f024a047c4d5831f0af20b742bb8a052a3e223a015c049028d00a608e8059005200b444094f700ea013a014c4e9023a002c01484ad0276238a014c0590059009e2079090804b0ecc0284023876e0142010c3a300a1007e1c58050802b12f40d5401181a600d2003c42b00a100160128005000e004400580031dc2008a002c02d000e00442568005026a0052002c011000e12b400f812d09a201e422a800b00e20014013807700f651ac066401f800e007c00887fd004a00b4256802106d6005426880d10112021c03784d100f2183c003801107260c7c3bb86d50f9e098c023823b083e2202012c56f003f009400f8113002200a42ba80310b420144015810d005e24e439c872b0ef61d3c9a885db06360acc469800b01b2008c18180e0805f00940088007020a1164014805124e6044c2ba84e3264e142c2898071054e0d140178e0902924be449280390dde042432585030d16008a017c0110052001c29c800b0006)) (q (ReplayFast.packedGroup 4 0x4e2b88004802300541a94007800e001400484af00b2000c83d40078016000c0028579000a005c00484af0ae2016400d8649000a002402c84af001a0d7c07583730c56526c2348487003a00f4008896112c6256c4af8225003e001c8664011800a00242578147001a0dcc075949b08de01640088a23141e28b4003801f0025004600282d1001200342348373007a11bc1af82250ae606cc393819b03ba1b4c201831500220c6c016401d9b521afc379801d0042285c51e80251455008611284d713620fac512401d844a258c4a883eb12d5006e0068373000a016400484af0c5600349328f0f0ae211a401e83410cee098200bc005001212bc2b8800d08d2016400b8f0f24ca18ac2bb82911df2093c1a08260803315e40024017800a0024257800d0ae2526c23780590af227447f88013002e007c26e89e6802f289426a89ee802740e47e781bb216900360028009095e016400b926304be097400c800b04b25494006857900d2018c009815303124d24401918507f6006c049800301d6274413e802f044a0b9c4558fb68037006c00184d512f5006e4b98b4706062cca006c0190006003200cc577000900360028059015e001400484af01d6051c168801700b2498c2b8862b001a002c00e859b0c7e013403281e32122005406083fb0eba) (q (ReplayFast.packedGroup 3 0x364c07591c7083e11bc00a8017006e438c32886530dca197c00082dd24023f647d58f8500223ea2000c00500260024006846f000e107c2579251238e016400580191eca061c22283df298e055c001814701d6364c00a8017006e438c329865f01be00040df8098802f001400484af000603ac168891300160034237835f08c6121c01186f30daa005c76a80011d923b0c76b8041005e1014172831524da460c32e401785ba3b8c0818eb6802b005477e82dd1d8d005600594c7088a0f7c00a80012016400c8068433013600bc1a484050ca208943728a31145a042c1e0401585ba42bc7cc90ad08661944372802706a5) (ReplayFast.packedGroup 2 0x1400080850051000600780050002003486c805324be03bc1a18009100202f405f8373095e498c009846900160ce431590f1007a0982000c005001200342348059000e00647b280010c5600f2000c005001212bc0098003001a01640039251001600640a394c702ae11141ef8f65030e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33147 : (runProg 6 (evenMask 217) (s33147,get4 s33147 0) p33147).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h46 h64 h84 h94 h96 h100 h107 h111 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s33147 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4216 u86 86),Z7067,(R u1 Z4 1)⟩,⟨(R Z806 u78 78),Z4863,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u7 Z1984 7),(R Z5368 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z5768,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z194,Z4364,Z7271,Z194⟩,⟨Z1088,(R (R Z4952 u78 78) u93 93),Z1088,Z1088⟩,⟨(R Z2212 u47 47),(R Z5449 u100 100),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3443,Z5843,Z3443,Z3443⟩⟩,⟨⟨Z387,Z4628,Z7666,Z387⟩,⟨(R Z1392 u92 92),(R Z5033 u78 78),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u111 Z2485 111),(R Z5543 u93 93),(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3670,Z6784,Z3670,Z3670⟩⟩,⟨⟨Z576,(R Z4780 u86 86),Z576,Z576⟩,⟨(R Z1762 u100 100),(R Z5273 u86 86),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5695 u100 100),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z3927 u100 100),Z6916,(R Z3927 u100 100),(R Z3927 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4266 u90 90) u100 100),Z7094,(R u65 Z23 65)⟩,⟨Z871,Z4882,Z871,Z871⟩,⟨Z2036,(R (R Z5384 u90 90) u107 107),Z2036,Z2036⟩,⟨(R u121 Z3057 121),Z5784,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4474 u100 100),Z7313,(R (R Z294 u78 78) u86 86)⟩,⟨(R u71 Z1163 71),(R (R Z4971 u78 78) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2257,Z5466,Z2257,Z2257⟩,⟨Z3505,Z5860,Z3505,Z3505⟩⟩,⟨⟨Z453,Z4668,Z7799,Z453⟩,⟨Z1572,(R Z5049 u78 78),Z1572,Z1572⟩,⟨(R u121 Z2548 121),(R Z5571 u93 93),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3759,Z6814,Z3759,Z3759⟩⟩,⟨⟨Z620,(R Z4797 u90 90),Z620,Z620⟩,⟨Z1820,(R Z5300 u86 86),Z1820,Z1820⟩,⟨Z2830,Z5712,Z2830,Z2830⟩,⟨Z4012,Z6939,Z4012,Z4012⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4306 u90 90),Z7169,(R u1 Z41 1)⟩,⟨Z943,Z4899,Z943,Z943⟩,⟨Z2072,(R Z5400 u90 90),Z2072,Z2072⟩,⟨Z3317,(R Z5804 u107 107),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z322 71),Z4530,Z7508,(R u71 Z322 71)⟩,⟨(R u96 (R u84 Z1213 84) 96),(R (R Z5001 u78 78) u100 100),(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨(R (R Z2321 u47 47) u61 61),Z5484,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3563,Z6726,Z3563,Z3563⟩⟩,⟨⟨Z503,Z4716,Z503,Z503⟩,⟨(R u96 (R u94 Z1646 94) 96),(R (R Z5205 u86 86) u90 90),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R Z2634 u52 52),(R Z5661 u100 100),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3806,Z6862,Z3806,Z3806⟩⟩,⟨⟨(R u46 Z670 46),(R Z4816 u93 93),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1894,(R Z5322 u90 90),Z1894,Z1894⟩,⟨Z2864,Z5730,Z2864,Z2864⟩,⟨(R (R Z4056 u78 78) u86 86),Z6981,(R (R Z4056 u78 78) u86 86),(R (R Z4056 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4335 u107 107),Z7223,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z4935 u78 78) u86 86),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u121 Z2128 121),(R Z5416 u90 90),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3375,Z5821,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z340 7),Z4578,Z7601,(R u7 Z340 7)⟩,⟨Z1341,(R Z5017 u78 78),Z1341,Z1341⟩,⟨(R u111 Z2429 111),Z5501,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3611,Z6749,Z3611,Z3611⟩⟩,⟨⟨Z551,(R Z4745 u78 78),Z551,Z551⟩,⟨Z1715,(R (R Z5251 u86 86) u100 100),Z1715,Z1715⟩,⟨Z2658,(R (R Z5677 u100 100) u107 107),Z2658,Z2658⟩,⟨Z3858,Z6893,Z3858,Z3858⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z4847 u100 100),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1925,(R (R Z5352 u90 90) u100 100),Z1925,Z1925⟩,⟨(R u116 Z2910 116),Z5750,(R u116 Z2910 116),(R u116 Z2910 116)⟩,⟨(R Z4099 u78 78),Z7044,(R Z4099 u78 78),(R Z4099 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4232 u86 86),Z7074,(R u1 Z9 1)⟩,⟨(R u1 Z823 1),Z4867,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1996 7),(R Z5372 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3021 57),Z5772,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4396 u93 93),Z7283,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,(R (R Z4957 u78 78) u107 107),Z1129,Z1129⟩,⟨Z2243,Z5454,Z2243,Z2243⟩,⟨Z3469,Z5847,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z415 65),Z4643,Z7705,(R u65 Z415 65)⟩,⟨(R u28 Z1410 28),(R Z5037 u78 78),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z5549 u93 93),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3696,Z6789,Z3696,Z3696⟩⟩,⟨⟨Z583,(R Z4784 u90 90),Z583,Z583⟩,⟨Z1771,(R (R Z5280 u86 86) u107 107),Z1771,Z1771⟩,⟨Z2757,(R Z5699 u100 100),Z2757,Z2757⟩,⟨(R Z3982 u86 86),Z6920,(R Z3982 u86 86),(R Z3982 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4275 u90 90),Z7111,(R u65 Z28 65)⟩,⟨Z884,Z4887,Z884,Z884⟩,⟨Z2044,(R (R Z5388 u90 90) u107 107),Z2044,Z2044⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z5788,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4486 u100 100),Z7378,(R u7 Z304 7)⟩,⟨(R u71 Z1171 71),(R (R Z4977 u78 78) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2262,Z5470,Z2262,Z2262⟩,⟨Z3521,Z5864,Z3521,Z3521⟩⟩,⟨⟨Z465,Z4680,Z7814,Z465⟩,⟨Z1579,(R Z5053 u78 78),Z1579,Z1579⟩,⟨Z2560,(R Z5581 u93 93),Z2560,Z2560⟩,⟨Z3776,Z6831,Z3776,Z3776⟩⟩,⟨⟨(R Z647 u78 78),Z4802,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1827,(R Z5305 u86 86),Z1827,Z1827⟩,⟨Z2839,Z5716,Z2839,Z2839⟩,⟨Z4020,Z6952,Z4020,Z4020⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4311 u90 90),Z7176,(R u65 Z63 65)⟩,⟨(R u84 Z952 84),Z4903,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2079 u100 100),(R Z5404 u90 90),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3322,(R Z5809 u107 107),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z327 71),Z4547,Z7539,(R u71 Z327 71)⟩,⟨(R u96 (R u84 Z1226 84) 96),(R Z5005 u78 78),(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5488,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3570,Z6734,Z3570,Z3570⟩⟩,⟨⟨Z518,Z4727,Z518,Z518⟩,⟨(R u1 Z1672 1),(R Z5212 u86 86),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2640 116),(R Z5665 u100 100),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3825,Z6869,Z3825,Z3825⟩⟩,⟨⟨(R u7 Z713 7),(R Z4820 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1899,(R Z5326 u90 90),Z1899,Z1899⟩,⟨Z2872,Z5735,Z2872,Z2872⟩,⟨(R Z4062 u78 78),Z7001,(R Z4062 u78 78),(R Z4062 u78 78)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4343,Z7231,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1032,(R (R (R Z4940 u78 78) u90 90) u100 100),Z1032,Z1032⟩,⟨Z2164,(R (R Z5422 u93 93) u107 107),Z2164,Z2164⟩,⟨Z3384,Z5826,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z344 7),Z4584,Z7608,(R u7 Z344 7)⟩,⟨Z1358,(R (R Z5021 u78 78) u107 107),Z1358,Z1358⟩,⟨(R u111 Z2437 111),Z5505,(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨Z3642,Z6753,Z3642,Z3642⟩⟩,⟨⟨Z555,(R Z4749 u78 78),Z555,Z555⟩,⟨Z1729,(R (R Z5257 u86 86) u100 100),Z1729,Z1729⟩,⟨(R u116 Z2694 116),(R Z5681 u100 100),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3862,Z6897,Z3862,Z3862⟩⟩,⟨⟨Z780,Z4851,Z780,Z780⟩,⟨Z1937,(R (R Z5356 u90 90) u100 100),Z1937,Z1937⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z5754 u107 107),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,⟨(R Z4108 u78 78),Z7048,(R Z4108 u78 78),(R Z4108 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4244 u86 86),Z7078,(R u1 Z15 1)⟩,⟨(R u65 Z847 65),(R Z4872 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2013 71),(R Z5376 u90 90),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3031 57),Z5776,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4411 u93 93),Z7294,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),(R Z4961 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2247,Z5458,Z2247,Z2247⟩,⟨Z3473,Z5851,Z3473,Z3473⟩⟩,⟨⟨(R u65 Z424 65),Z4652,Z7714,(R u65 Z424 65)⟩,⟨Z1461,(R Z5041 u78 78),Z1461,Z1461⟩,⟨(R u57 Z2515 57),(R (R Z5557 u93 93) u107 107),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3716,Z6799,Z3716,Z3716⟩⟩,⟨⟨(R Z593 u92 92),(R Z4789 u90 90),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1788,(R Z5285 u86 86),Z1788,Z1788⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z5703 u100 100),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3991,Z6925,Z3991,Z3991⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4286 u90 90),Z7145,(R u65 Z32 65)⟩,⟨(R u84 Z906 84),Z4891,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2053,(R Z5392 u90 90),Z2053,Z2053⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z5795 u107 107),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4494 u100 100),Z7433,(R u7 Z314 7)⟩,⟨Z1177,(R (R (R Z4993 u78 78) u100 100) u107 107),Z1177,Z1177⟩,⟨Z2287,(R Z5474 u107 107),Z2287,Z2287⟩,⟨Z3530,Z5871,Z3530,Z3530⟩⟩,⟨⟨(R Z488 u78 78),Z4688,Z7829,(R Z488 u78 78)⟩,⟨(R u96 Z1588 96),(R (R (R Z5196 u86 86) u90 90) u100 100),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5653 u100 100),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3783,Z6848,Z3783,Z3783⟩⟩,⟨⟨Z653,Z4806,Z653,Z653⟩,⟨Z1836,(R (R Z5313 u90 90) u93 93),Z1836,Z1836⟩,⟨Z2853,(R Z5721 u107 107),Z2853,Z2853⟩,⟨Z4028,Z6959,Z4028,Z4028⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4321 u100 100),Z7195,(R u65 Z67 65)⟩,⟨(R u84 Z997 84),(R (R Z4926 u78 78) u86 86),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u57 Z2086 57),(R Z5408 u90 90),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3351,(R Z5813 u107 107),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z331 71),Z4559,Z7551,(R u71 Z331 71)⟩,⟨(R u57 Z1242 57),(R Z5009 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5492,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3585,Z6739,Z3585,Z3585⟩⟩,⟨⟨Z540,(R Z4736 u78 78),Z540,Z540⟩,⟨(R u65 Z1695 65),(R Z5218 u86 86),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2646 116),(R Z5669 u100 100),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3829,Z6884,Z3829,Z3829⟩⟩,⟨⟨(R u71 Z733 71),(R Z4838 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1905,(R (R (R Z5331 u90 90) u93 93) u107 107),Z1905,Z1905⟩,⟨Z2876,Z5740,Z2876,Z2876⟩,⟨(R (R Z4074 u78 78) u100 100),Z7018,(R (R Z4074 u78 78) u100 100),(R (R Z4074 u78 78) u100 100)⟩⟩⟩,⟨⟨⟨Z163,Z4349,Z7258,Z163⟩,⟨Z1062,(R (R Z4944 u78 78) u90 90),Z1062,Z1062⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5429 u93 93),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3390,Z5833,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z364 71),(R Z4592 u107 107),Z7626,(R u71 Z364 71)⟩,⟨Z1384,(R (R Z5025 u78 78) u107 107),Z1384,Z1384⟩,⟨(R u111 (R Z2449 u107 107) 111),(R (R Z5522 u93 93) u100 100),(R u111 (R Z2449 u107 107) 111),(R u111 (R Z2449 u107 107) 111)⟩,⟨Z3651,Z6758,Z3651,Z3651⟩⟩,⟨⟨(R u28 Z560 28),(R (R Z4772 u86 86) u100 100),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1746,(R Z5263 u86 86),Z1746,Z1746⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z5686 u100 100),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3875,Z6903,Z3875,Z3875⟩⟩,⟨⟨(R Z784 u32 32),Z4855,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1957,(R (R Z5360 u90 90) u100 100),Z1957,Z1957⟩,⟨(R u57 Z2946 57),(R Z5759 u107 107),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4115 u78 78),Z7055,(R Z4115 u78 78),(R Z4115 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4254 u90 90),Z7084,(R u65 Z19 65)⟩,⟨(R u65 Z854 65),Z4876,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z5380 u90 90),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u121 Z3045 121),Z5780,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z269,(R Z4420 u93 93),Z7300,Z269⟩,⟨(R u7 Z1146 7),(R Z4965 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2252,Z5462,Z2252,Z2252⟩,⟨Z3498,Z5855,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z431 65),Z4659,Z7777,(R u65 Z431 65)⟩,⟨(R Z1473 u61 61),(R Z5045 u78 78),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u121 Z2541 121),(R Z5566 u93 93),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3735,Z6809,Z3735,Z3735⟩⟩,⟨⟨(R Z598 u92 92),(R Z4793 u90 90),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5294 u86 86),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R Z2771 u125 125),(R Z5707 u100 100),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨(R Z4004 u100 100),Z6932,(R Z4004 u100 100),(R Z4004 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4298 u90 90),Z7153,(R u1 Z37 1)⟩,⟨(R Z938 u20 20),Z4895,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2059,(R Z5396 u90 90),Z2059,Z2059⟩,⟨Z3255,(R Z5800 u107 107),Z3255,Z3255⟩⟩,⟨⟨(R u71 Z318 71),(R Z4502 u100 100),Z7473,(R u71 Z318 71)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z4997 u78 78) u100 100),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z5479 u107 107),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3546,Z6719,Z3546,Z3546⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4698,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R Z1605 u93 93),(R (R Z5200 u86 86) u90 90),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u116 Z2602 116),(R Z5657 u100 100),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3789,Z6856,Z3789,Z3789⟩⟩,⟨⟨(R u46 Z659 46),Z4810,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1871,(R (R Z5318 u90 90) u107 107),Z1871,Z1871⟩,⟨Z2859,Z5726,Z2859,Z2859⟩,⟨Z4044,Z6970,Z4044,Z4044⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4330,Z7204,(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z4931 u78 78) u86 86),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u121 Z2115 121),(R Z5412 u90 90),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3357,Z5817,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z335 7),Z4568,Z7573,(R u7 Z335 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5013 u78 78),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5497,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3594,Z6743,Z3594,Z3594⟩⟩,⟨⟨(R Z545 u107 107),(R Z4741 u78 78),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u65 Z1703 65),(R (R Z5233 u86 86) u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2652,(R (R Z5673 u100 100) u107 107),Z2652,Z2652⟩,⟨Z3837,Z6888,Z3837,Z3837⟩⟩,⟨⟨(R u71 Z742 71),(R Z4842 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1920,(R (R Z5335 u90 90) u93 93),Z1920,Z1920⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z5745,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨(R (R Z4088 u78 78) u107 107),Z7038,(R (R Z4088 u78 78) u107 107),(R (R Z4088 u78 78) u107 107)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4356,Z7265,(R u84 Z179 84)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z4948 u78 78) u90 90),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R (R Z2188 u110 110) u122 122),(R (R Z5445 u100 100) u107 107),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3424,Z5839,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z368 71),(R Z4607 u107 107),Z7659,(R u71 Z368 71)⟩,⟨(R Z1388 u92 92),(R Z5029 u78 78),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u111 (R Z2453 u107 107) 111),(R Z5535 u93 93),(R u111 (R Z2453 u107 107) 111),(R u111 (R Z2453 u107 107) 111)⟩,⟨Z3658,Z6768,Z3658,Z3658⟩⟩,⟨⟨(R u28 Z565 28),(R Z4776 u86 86),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1758,(R Z5269 u86 86),Z1758,Z1758⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z5690 u100 100),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3883,Z6910,Z3883,Z3883⟩⟩,⟨⟨(R u96 Z801 96),(R Z4859 u107 107),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5364 u90 90) u107 107),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u121 Z2957 121),Z5763,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z4192 u86 86) u90 90),Z7060,(R (R Z4192 u86 86) u90 90),(R (R Z4192 u86 86) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4220 u86 86) u107 107),Z7068,(R u1 Z5 1)⟩,⟨Z811,Z4864,Z811,Z811⟩,⟨(R u7 Z1987 7),(R Z5369 u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3018,Z5769,Z3018,Z3018⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4376 u93 93) u100 100),Z7273,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4954 u78 78) u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2213,(R Z5451 u100 100),Z2213,Z2213⟩,⟨Z3445,Z5844,Z3445,Z3445⟩⟩,⟨⟨(R u1 Z389 1),Z4631,Z7668,(R u1 Z389 1)⟩,⟨(R u28 Z1397 28),(R Z5034 u78 78),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u111 Z2487 111),(R Z5544 u93 93),(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3689,Z6785,Z3689,Z3689⟩⟩,⟨⟨Z577,(R Z4781 u86 86),Z577,Z577⟩,⟨Z1763,(R Z5274 u86 86),Z1763,Z1763⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5696 u100 100),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z3974 u78 78),Z6917,(R Z3974 u78 78),(R Z3974 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4267 u90 90) u100 100),Z7100,(R u65 Z25 65)⟩,⟨Z873,Z4883,Z873,Z873⟩,⟨Z2038,(R (R Z5385 u90 90) u107 107),Z2038,Z2038⟩,⟨(R u121 Z3059 121),Z5785,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4476 u100 100),Z7326,(R Z295 u78 78)⟩,⟨(R u71 Z1165 71),(R (R Z4972 u78 78) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2258,Z5467,Z2258,Z2258⟩,⟨Z3506,Z5861,Z3506,Z3506⟩⟩,⟨⟨Z456,Z4671,Z7802,Z456⟩,⟨(R Z1574 u32 32),(R Z5050 u78 78),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u121 Z2550 121),(R Z5575 u93 93),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3762,Z6818,Z3762,Z3762⟩⟩,⟨⟨Z621,(R Z4798 u90 90),Z621,Z621⟩,⟨Z1822,(R Z5301 u86 86),Z1822,Z1822⟩,⟨Z2832,Z5713,Z2832,Z2832⟩,⟨(R Z4014 u107 107),Z6941,(R Z4014 u107 107),(R Z4014 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4307 u90 90),Z7173,(R u1 Z42 1)⟩,⟨(R u84 Z944 84),Z4900,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z2076,(R Z5401 u90 90),Z2076,Z2076⟩,⟨Z3318,(R Z5805 u107 107),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z324 71),Z4532,Z7515,(R u71 Z324 71)⟩,⟨(R u84 Z1215 84),(R Z5002 u78 78),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u111 Z2332 111),Z5485,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3564,Z6731,Z3564,Z3564⟩⟩,⟨⟨Z514,Z4719,Z514,Z514⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R Z5206 u86 86) u90 90),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨(R Z2635 u52 52),(R Z5662 u100 100),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3809,Z6864,Z3809,Z3809⟩⟩,⟨⟨Z705,(R (R Z4817 u93 93) u107 107),Z705,Z705⟩,⟨Z1895,(R Z5323 u90 90),Z1895,Z1895⟩,⟨Z2865,Z5732,Z2865,Z2865⟩,⟨(R (R Z4058 u78 78) u90 90),Z6985,(R (R Z4058 u78 78) u90 90),(R (R Z4058 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4339,Z7226,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,(R (R Z4936 u78 78) u86 86),Z1023,Z1023⟩,⟨Z2136,(R Z5417 u90 90),Z2136,Z2136⟩,⟨Z3376,Z5822,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z341 7),Z4580,Z7604,(R u7 Z341 7)⟩,⟨(R u28 Z1346 28),(R Z5018 u78 78),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u111 Z2430 111),Z5502,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3613,Z6750,Z3613,Z3613⟩⟩,⟨⟨(R u28 Z552 28),(R Z4746 u78 78),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1723,(R (R Z5253 u86 86) u100 100),Z1723,Z1723⟩,⟨Z2659,(R (R Z5678 u100 100) u107 107),Z2659,Z2659⟩,⟨Z3859,Z6894,Z3859,Z3859⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R Z4848 u100 100),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R u46 Z1926 46),(R (R Z5353 u90 90) u100 100),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u116 Z2911 116),Z5751,(R u116 Z2911 116),(R u116 Z2911 116)⟩,⟨(R Z4100 u78 78),Z7045,(R Z4100 u78 78),(R Z4100 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4235 u86 86),Z7075,(R u1 Z12 1)⟩,⟨(R u65 Z840 65),(R Z4868 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2007 71),(R (R Z5373 u90 90) u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3022 57),Z5773,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4403 u93 93),Z7286,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),(R Z4958 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2244,(R Z5455 u107 107),Z2244,Z2244⟩,⟨Z3470,Z5848,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z418 65),Z4644,Z7707,(R u65 Z418 65)⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),(R Z5038 u78 78),(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,⟨Z2507,(R Z5550 u93 93),Z2507,Z2507⟩,⟨Z3707,Z6794,Z3707,Z3707⟩⟩,⟨⟨Z585,(R (R Z4785 u90 90) u93 93),Z585,Z585⟩,⟨Z1773,(R (R Z5282 u86 86) u107 107),Z1773,Z1773⟩,⟨Z2758,(R Z5700 u100 100),Z2758,Z2758⟩,⟨(R Z3986 u90 90),Z6921,(R Z3986 u90 90),(R Z3986 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4276 u90 90),Z7114,(R u65 Z29 65)⟩,⟨(R Z885 u20 20),Z4888,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2047,(R (R Z5389 u90 90) u107 107),Z2047,Z2047⟩,⟨(R u116 Z3105 116),(R Z5789 u107 107),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4488 u100 100),Z7382,(R u7 Z305 7)⟩,⟨(R u71 Z1172 71),(R (R Z4978 u78 78) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2280,Z5471,Z2280,Z2280⟩,⟨Z3522,Z5866,Z3522,Z3522⟩⟩,⟨⟨Z470,Z4682,Z7818,Z470⟩,⟨(R u96 Z1584 96),(R Z5054 u78 78),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5584 u93 93),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3778,Z6832,Z3778,Z3778⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4803,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1829,(R Z5306 u86 86),Z1829,Z1829⟩,⟨Z2848,(R Z5717 u107 107),Z2848,Z2848⟩,⟨Z4022,Z6953,Z4022,Z4022⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4312 u90 90),Z7177,(R u65 Z64 65)⟩,⟨Z958,(R (R (R Z4921 u78 78) u86 86) u90 90),Z958,Z958⟩,⟨(R Z2081 u100 100),(R Z5405 u90 90),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3326,(R Z5810 u107 107),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z328 71),Z4548,Z7542,(R u71 Z328 71)⟩,⟨(R u84 Z1227 84),(R Z5006 u78 78),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5489,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3581,Z6735,Z3581,Z3581⟩⟩,⟨⟨Z519,Z4732,Z519,Z519⟩,⟨(R u65 Z1689 65),(R (R Z5213 u86 86) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2642 116),(R Z5666 u100 100),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3826,Z6874,Z3826,Z3826⟩⟩,⟨⟨(R u7 Z716 7),(R Z4822 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1900,(R (R (R Z5328 u90 90) u93 93) u100 100),Z1900,Z1900⟩,⟨Z2873,Z5736,Z2873,Z2873⟩,⟨(R Z4064 u78 78),Z7011,(R Z4064 u78 78),(R Z4064 u78 78)⟩⟩⟩,⟨⟨⟨Z141,Z4344,Z7241,Z141⟩,⟨Z1044,(R (R Z4941 u78 78) u90 90),Z1044,Z1044⟩,⟨Z2166,(R Z5424 u93 93),Z2166,Z2166⟩,⟨Z3385,Z5827,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z361 71),Z4586,Z7613,(R u71 Z361 71)⟩,⟨Z1378,(R (R Z5022 u78 78) u107 107),Z1378,Z1378⟩,⟨(R u111 Z2441 111),Z5506,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3644,Z6755,Z3644,Z3644⟩⟩,⟨⟨(R u28 Z556 28),(R Z4750 u78 78),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1734,(R Z5258 u86 86),Z1734,Z1734⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z5682 u100 100),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3863,Z6900,Z3863,Z3863⟩⟩,⟨⟨(R Z781 u32 32),Z4852,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R u46 Z1942 46),(R (R Z5357 u90 90) u100 100),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u57 Z2939 57),(R Z5755 u107 107),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4112 u78 78),Z7049,(R Z4112 u78 78),(R Z4112 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4247 u86 86),Z7081,(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R Z4873 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2016 71),(R Z5377 u90 90),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3032 57),Z5777,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z247,(R Z4412 u93 93),Z7295,Z247⟩,⟨(R u7 Z1141 7),(R Z4962 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2248,Z5459,Z2248,Z2248⟩,⟨Z3475,Z5852,Z3475,Z3475⟩⟩,⟨⟨(R u65 Z427 65),Z4654,Z7769,(R u65 Z427 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5042 u78 78),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2518 57),(R (R Z5558 u93 93) u107 107),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3718,Z6801,Z3718,Z3718⟩⟩,⟨⟨(R Z595 u92 92),(R (R Z4790 u90 90) u107 107),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1791,(R Z5287 u86 86),Z1791,Z1791⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z5704 u100 100),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3992,Z6927,Z3992,Z3992⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4291 u90 90),Z7147,(R u65 Z33 65)⟩,⟨(R (R Z915 u86 86) u90 90),Z4892,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2054,(R Z5393 u90 90),Z2054,Z2054⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z5796 u107 107),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4495 u100 100),Z7437,(R u7 Z315 7)⟩,⟨Z1182,(R (R Z4994 u78 78) u100 100),Z1182,Z1182⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z5475 u107 107),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3531,Z5872,Z3531,Z3531⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4691,Z7845,(R (R Z489 u78 78) u90 90)⟩,⟨(R u96 Z1589 96),(R (R Z5197 u86 86) u90 90),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z5654 u100 100) u107 107),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3784,Z6849,Z3784,Z3784⟩⟩,⟨⟨Z654,Z4807,Z654,Z654⟩,⟨(R Z1839 u52 52),(R (R Z5315 u90 90) u100 100),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2854,(R Z5722 u107 107),Z2854,Z2854⟩,⟨Z4030,Z6960,Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4322 u100 100),Z7197,(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z4927 u78 78) u86 86),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u57 Z2089 57),(R Z5409 u90 90),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3352,(R Z5814 u107 107),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z332 71),Z4560,Z7557,(R u71 Z332 71)⟩,⟨(R u57 Z1248 57),(R Z5010 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5493,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3589,Z6740,Z3589,Z3589⟩⟩,⟨⟨(R Z541 u107 107),(R (R Z4737 u78 78) u93 93),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u65 Z1698 65),(R Z5219 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2647 116),(R Z5670 u100 100),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3830,Z6885,Z3830,Z3830⟩⟩,⟨⟨(R u71 Z736 71),(R Z4839 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1911,(R (R Z5332 u90 90) u93 93),Z1911,Z1911⟩,⟨Z2877,Z5741,Z2877,Z2877⟩,⟨(R (R Z4076 u78 78) u100 100),Z7021,(R (R Z4076 u78 78) u100 100),(R (R Z4076 u78 78) u100 100)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4350,Z7260,(R Z164 u20 20)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z4945 u78 78) u90 90),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5430 u93 93),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3413,Z5835,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z365 71),(R Z4594 u107 107),Z7636,(R u71 Z365 71)⟩,⟨Z1385,(R (R Z5026 u78 78) u107 107),Z1385,Z1385⟩,⟨(R u111 (R Z2450 u107 107) 111),(R (R (R Z5523 u93 93) u100 100) u107 107),(R u111 (R Z2450 u107 107) 111),(R u111 (R Z2450 u107 107) 111)⟩,⟨Z3653,Z6759,Z3653,Z3653⟩⟩,⟨⟨(R u28 Z562 28),(R Z4773 u86 86),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1755,(R Z5265 u86 86),Z1755,Z1755⟩,⟨(R u116 Z2703 116),(R Z5687 u100 100),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3880,Z6905,Z3880,Z3880⟩⟩,⟨⟨(R u96 Z790 96),Z4856,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z5361 u90 90) u100 100),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5760 u107 107),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4116 u78 78),Z7056,(R Z4116 u78 78),(R Z4116 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4255 u90 90),Z7086,(R u65 Z20 65)⟩,⟨(R u65 Z856 65),Z4877,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2022 71),(R Z5381 u90 90),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3046 121),Z5781,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z270,(R Z4469 u100 100),Z7302,Z270⟩,⟨(R u7 Z1148 7),(R (R (R Z4967 u78 78) u93 93) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2253,Z5463,Z2253,Z2253⟩,⟨Z3500,Z5856,Z3500,Z3500⟩⟩,⟨⟨Z436,Z4662,Z7778,Z436⟩,⟨Z1553,(R Z5046 u78 78),Z1553,Z1553⟩,⟨(R u121 Z2542 121),(R Z5567 u93 93),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3741,Z6810,Z3741,Z3741⟩⟩,⟨⟨Z599,(R Z4794 u90 90),Z599,Z599⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5295 u86 86),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2825,Z5709,Z2825,Z2825⟩,⟨Z4007,Z6934,Z4007,Z4007⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4300 u90 90),Z7154,(R u1 Z38 1)⟩,⟨(R Z940 u20 20),Z4896,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2064,(R Z5397 u90 90),Z2064,Z2064⟩,⟨(R u111 Z3256 111),(R Z5801 u107 107),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4510 u100 100),Z7496,(R u71 Z319 71)⟩,⟨(R (R Z1204 u20 20) u32 32),(R (R Z4998 u78 78) u100 100),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R Z2294 u100 100),(R Z5480 u107 107),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3547,Z6720,Z3547,Z3547⟩⟩,⟨⟨Z493,Z4703,Z493,Z493⟩,⟨(R u96 (R u94 Z1634 94) 96),(R (R Z5201 u86 86) u90 90),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z5658 u100 100),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3801,Z6857,Z3801,Z3801⟩⟩,⟨⟨Z663,Z4811,Z663,Z663⟩,⟨Z1873,(R Z5319 u90 90),Z1873,Z1873⟩,⟨Z2860,Z5727,Z2860,Z2860⟩,⟨Z4046,Z6973,Z4046,Z4046⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4331,Z7211,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z4932 u78 78) u86 86),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u121 Z2117 121),(R Z5413 u90 90),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3359,Z5818,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z336 7),Z4571,Z7583,(R u7 Z336 7)⟩,⟨(R u28 Z1290 28),(R Z5014 u78 78),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5498,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3596,Z6744,Z3596,Z3596⟩⟩,⟨⟨Z546,(R (R Z4742 u78 78) u107 107),Z546,Z546⟩,⟨(R u65 Z1704 65),(R (R Z5247 u86 86) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2655,(R (R Z5674 u100 100) u107 107),Z2655,Z2655⟩,⟨Z3839,Z6889,Z3839,Z3839⟩⟩,⟨⟨(R u71 Z745 71),(R Z4843 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1921,(R (R Z5337 u90 90) u93 93),Z1921,Z1921⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z5747,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨(R Z4091 u78 78),Z7040,(R Z4091 u78 78),(R Z4091 u78 78)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4358,Z7266,(R u84 Z181 84)⟩,⟨Z1077,(R (R Z4949 u78 78) u90 90),Z1077,Z1077⟩,⟨Z2191,(R Z5446 u100 100),Z2191,Z2191⟩,⟨Z3425,Z5840,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z369 71),(R Z4608 u107 107),Z7660,(R u71 Z369 71)⟩,⟨(R Z1389 u92 92),(R Z5030 u78 78),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2454,(R Z5539 u93 93),Z2454,Z2454⟩,⟨Z3661,Z6774,Z3661,Z3661⟩⟩,⟨⟨(R u28 Z566 28),(R Z4777 u86 86),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1759 u100 100),(R Z5270 u86 86),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z5691 u100 100),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨Z3884,Z6911,Z3884,Z3884⟩⟩,⟨⟨Z802,Z4860,Z802,Z802⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5365 u90 90),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u121 Z2961 121),Z5765,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4196 u86 86),Z7061,(R Z4196 u86 86),(R Z4196 u86 86)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4224 u86 86),Z7070,(R u1 Z6 1)⟩,⟨(R u1 Z814 1),Z4865,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1990 7),(R Z5370 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3019 57),Z5770,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4384 u93 93),Z7274,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4955 u78 78),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2215 u47 47),(R Z5452 u100 100),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3446,Z5845,Z3446,Z3446⟩⟩,⟨⟨(R u1 Z392 1),Z4636,Z7669,(R u1 Z392 1)⟩,⟨(R u28 Z1398 28),(R Z5035 u78 78),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u111 Z2489 111),(R Z5546 u93 93),(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3690,Z6786,Z3690,Z3690⟩⟩,⟨⟨Z579,(R Z4782 u86 86),Z579,Z579⟩,⟨(R Z1764 u100 100),(R Z5275 u86 86),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5697 u100 100),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R Z3975 u78 78),Z6918,(R Z3975 u78 78),(R Z3975 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4268 u90 90) u100 100),Z7103,(R u65 Z26 65)⟩,⟨Z882,Z4884,Z882,Z882⟩,⟨Z2041,(R (R Z5386 u90 90) u107 107),Z2041,Z2041⟩,⟨(R Z3069 u107 107),Z5786,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z4478 u100 100) u107 107),Z7345,(R (R Z297 u78 78) u86 86)⟩,⟨(R u71 Z1167 71),(R (R Z4973 u78 78) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2259,Z5468,Z2259,Z2259⟩,⟨Z3517,Z5862,Z3517,Z3517⟩⟩,⟨⟨Z459,Z4675,Z7808,Z459⟩,⟨(R Z1577 u32 32),(R Z5051 u78 78),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u121 Z2551 121),(R Z5578 u93 93),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3763,Z6822,Z3763,Z3763⟩⟩,⟨⟨Z625,(R Z4799 u93 93),Z625,Z625⟩,⟨Z1823,(R Z5303 u86 86),Z1823,Z1823⟩,⟨Z2833,Z5714,Z2833,Z2833⟩,⟨(R Z4016 u107 107),Z6942,(R Z4016 u107 107),(R Z4016 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4308 u90 90),Z7174,(R u1 Z43 1)⟩,⟨(R u84 Z945 84),Z4901,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z2077 u100 100),(R Z5402 u90 90),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3319,(R Z5806 u107 107),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z325 71),Z4535,Z7517,(R u71 Z325 71)⟩,⟨(R u96 Z1217 96),(R (R Z5003 u78 78) u107 107),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u111 Z2334 111),Z5486,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3566,Z6732,Z3566,Z3566⟩⟩,⟨⟨Z515,Z4720,Z515,Z515⟩,⟨(R u1 Z1663 1),(R (R Z5207 u86 86) u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2637 u52 52),(R (R Z5663 u100 100) u107 107),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3823,Z6865,Z3823,Z3823⟩⟩,⟨⟨(R u7 Z707 7),(R Z4818 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1897,(R Z5324 u90 90),Z1897,Z1897⟩,⟨Z2866,Z5733,Z2866,Z2866⟩,⟨(R (R Z4059 u78 78) u90 90),Z6988,(R (R Z4059 u78 78) u90 90),(R (R Z4059 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4340,Z7227,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1024,(R (R Z4937 u78 78) u90 90),Z1024,Z1024⟩,⟨(R u46 Z2154 46),(R Z5420 u93 93),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3378,Z5823,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z342 7),Z4582,Z7605,(R u7 Z342 7)⟩,⟨(R u28 Z1347 28),(R Z5019 u78 78),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u111 Z2431 111),Z5503,(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3620,Z6751,Z3620,Z3620⟩⟩,⟨⟨Z553,(R Z4747 u78 78),Z553,Z553⟩,⟨Z1724,(R (R Z5254 u86 86) u100 100),Z1724,Z1724⟩,⟨Z2665,(R (R Z5679 u100 100) u107 107),Z2665,Z2665⟩,⟨Z3860,Z6895,Z3860,Z3860⟩⟩,⟨⟨Z758,Z4849,Z758,Z758⟩,⟨Z1928,(R (R (R Z5354 u90 90) u100 100) u107 107),Z1928,Z1928⟩,⟨Z2914,Z5752,Z2914,Z2914⟩,⟨(R Z4103 u78 78),Z7046,(R Z4103 u78 78),(R Z4103 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4236 u86 86),Z7076,(R u1 Z13 1)⟩,⟨(R u65 Z843 65),(R Z4869 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2010 71),(R Z5374 u90 90),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3029 57),Z5774,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4404 u93 93),Z7289,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),(R Z4959 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2245,Z5456,Z2245,Z2245⟩,⟨Z3471,Z5849,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z421 65),Z4648,Z7708,(R u65 Z421 65)⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),(R Z5039 u78 78),(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨(R u57 Z2509 57),(R (R Z5552 u93 93) u107 107),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3712,Z6795,Z3712,Z3712⟩⟩,⟨⟨Z587,(R (R Z4787 u90 90) u100 100),Z587,Z587⟩,⟨Z1779,(R (R Z5283 u86 86) u107 107),Z1779,Z1779⟩,⟨Z2761,(R Z5701 u100 100),Z2761,Z2761⟩,⟨(R Z3988 u90 90),Z6923,(R Z3988 u90 90),(R Z3988 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4280 u90 90) u107 107),Z7121,(R u65 Z30 65)⟩,⟨(R Z887 u20 20),Z4889,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2050,(R Z5390 u90 90),Z2050,Z2050⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),(R Z5790 u107 107),(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4490 u100 100),Z7404,(R u7 Z306 7)⟩,⟨(R u71 Z1174 71),(R (R Z4991 u78 78) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2281,Z5472,Z2281,Z2281⟩,⟨Z3524,Z5868,Z3524,Z3524⟩⟩,⟨⟨Z481,Z4684,Z7823,Z481⟩,⟨(R u96 Z1585 96),(R Z5055 u78 78),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5585 u93 93),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3780,Z6833,Z3780,Z3780⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4804 u107 107),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1831,(R Z5310 u86 86),Z1831,Z1831⟩,⟨Z2850,(R Z5718 u107 107),Z2850,Z2850⟩,⟨Z4023,Z6954,Z4023,Z4023⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4315 u93 93),Z7181,(R u65 Z65 65)⟩,⟨Z961,(R (R Z4922 u78 78) u86 86),Z961,Z961⟩,⟨(R Z2082 u100 100),(R Z5406 u90 90),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3328,(R Z5811 u107 107),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z329 71),Z4551,Z7547,(R u71 Z329 71)⟩,⟨(R u96 Z1228 96),(R Z5007 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5490,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3582,Z6736,Z3582,Z3582⟩⟩,⟨⟨Z522,(R (R Z4734 u78 78) u86 86),Z522,Z522⟩,⟨(R u65 Z1692 65),(R Z5215 u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2644 116),(R Z5667 u100 100),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3827,Z6877,Z3827,Z3827⟩⟩,⟨⟨(R u7 Z719 7),(R Z4824 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1902,(R (R Z5329 u90 90) u93 93),Z1902,Z1902⟩,⟨Z2874,Z5737,Z2874,Z2874⟩,⟨(R (R Z4067 u78 78) u93 93),Z7012,(R (R Z4067 u78 78) u93 93),(R (R Z4067 u78 78) u93 93)⟩⟩⟩,⟨⟨⟨Z156,Z4346,Z7244,Z156⟩,⟨Z1046,(R (R Z4942 u78 78) u90 90),Z1046,Z1046⟩,⟨Z2171,(R Z5427 u93 93),Z2171,Z2171⟩,⟨Z3386,Z5830,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z362 71),Z4587,Z7614,(R u71 Z362 71)⟩,⟨Z1379,(R (R Z5023 u78 78) u107 107),Z1379,Z1379⟩,⟨(R u111 Z2443 111),Z5507,(R u111 Z2443 111),(R u111 Z2443 111)⟩,⟨Z3645,Z6756,Z3645,Z3645⟩⟩,⟨⟨Z557,(R (R Z4768 u86 86) u90 90),Z557,Z557⟩,⟨Z1743,(R Z5260 u86 86),Z1743,Z1743⟩,⟨(R u116 Z2697 116),(R Z5684 u100 100),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3866,Z6901,Z3866,Z3866⟩⟩,⟨⟨(R Z782 u32 32),Z4853,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1951,(R (R Z5358 u90 90) u100 100),Z1951,Z1951⟩,⟨(R u57 Z2941 57),(R Z5757 u107 107),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4113 u78 78),Z7052,(R Z4113 u78 78),(R Z4113 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4248 u86 86),Z7082,(R u1 Z17 1)⟩,⟨(R u65 Z851 65),(R Z4874 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z5378 u90 90),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u57 Z3033 57),Z5778,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z267,(R Z4415 u93 93),Z7298,Z267⟩,⟨(R u7 Z1143 7),(R Z4963 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2250,Z5460,Z2250,Z2250⟩,⟨Z3489,Z5853,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z428 65),Z4655,Z7771,(R u65 Z428 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5043 u78 78),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2535 121),(R Z5559 u93 93),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3719,Z6802,Z3719,Z3719⟩⟩,⟨⟨(R Z596 u92 92),(R Z4791 u90 90),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5290 u86 86),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z5705 u100 100),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨(R Z3996 u93 93),Z6928,(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4292 u90 90),Z7148,(R u65 Z34 65)⟩,⟨Z917,Z4893,Z917,Z917⟩,⟨Z2055,(R Z5394 u90 90),Z2055,Z2055⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z5797 u107 107),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4498 u100 100),Z7469,(R u7 Z316 7)⟩,⟨Z1186,(R (R Z4995 u78 78) u100 100),Z1186,Z1186⟩,⟨(R (R Z2290 u100 100) u107 107),(R Z5476 u107 107),(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3534,Z6713,Z3534,Z3534⟩⟩,⟨⟨(R Z490 u90 90),Z4692,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1597,(R (R Z5198 u86 86) u90 90),Z1597,Z1597⟩,⟨(R u116 Z2589 116),(R Z5655 u100 100),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3786,Z6851,Z3786,Z3786⟩⟩,⟨⟨(R u46 Z656 46),Z4808,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1842 u52 52),(R Z5316 u90 90),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2855,(R Z5723 u107 107),Z2855,Z2855⟩,⟨Z4038,Z6964,Z4038,Z4038⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4323 u100 100),Z7198,(R u65 Z69 65)⟩,⟨(R u84 Z1002 84),(R (R Z4929 u78 78) u86 86),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u57 Z2095 57),(R Z5410 u90 90),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3353,(R Z5815 u107 107),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z333 71),Z4562,Z7569,(R u71 Z333 71)⟩,⟨(R u121 Z1276 121),(R Z5011 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5494,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3591,Z6741,Z3591,Z3591⟩⟩,⟨⟨(R Z543 u107 107),(R (R Z4739 u78 78) u100 100),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u65 Z1700 65),(R Z5220 u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2649 116),(R Z5671 u100 100),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3833,Z6886,Z3833,Z3833⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4840 u100 100) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1914,(R (R Z5333 u90 90) u93 93),Z1914,Z1914⟩,⟨Z2878,Z5743,Z2878,Z2878⟩,⟨(R Z4082 u78 78),Z7030,(R Z4082 u78 78),(R Z4082 u78 78)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4354,Z7261,(R Z165 u20 20)⟩,⟨(R Z1072 u86 86),(R (R Z4946 u78 78) u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2186 u122 122),(R Z5443 u100 100),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3415,Z5837,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z366 71),(R Z4600 u107 107),Z7639,(R u71 Z366 71)⟩,⟨Z1386,(R (R Z5027 u78 78) u107 107),Z1386,Z1386⟩,⟨(R u111 Z2451 111),(R (R Z5525 u93 93) u100 100),(R u111 Z2451 111),(R u111 Z2451 111)⟩,⟨Z3654,Z6760,Z3654,Z3654⟩⟩,⟨⟨(R u28 Z563 28),(R Z4774 u86 86),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1756,(R Z5266 u86 86),Z1756,Z1756⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z5688 u100 100),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3881,Z6906,Z3881,Z3881⟩⟩,⟨⟨Z791,Z4857,Z791,Z791⟩,⟨(R Z1973 u118 118),(R (R Z5362 u90 90) u100 100),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2955 121),Z5761,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4118 u78 78),Z7057,(R Z4118 u78 78),(R Z4118 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4259 u90 90) u93 93),Z7088,(R u65 Z21 65)⟩,⟨Z859,Z4880,Z859,Z859⟩,⟨(R u111 (R u71 Z2023 71) 111),(R (R Z5382 u90 90) u107 107),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u121 Z3048 121),Z5782,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z271,(R Z4470 u100 100),Z7303,Z271⟩,⟨(R u71 Z1158 71),(R (R Z4968 u78 78) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2254,(R Z5464 u107 107),Z2254,Z2254⟩,⟨Z3501,Z5857,Z3501,Z3501⟩⟩,⟨⟨Z440,Z4666,Z7787,Z440⟩,⟨Z1564,(R Z5047 u78 78),Z1564,Z1564⟩,⟨(R u121 Z2544 121),(R Z5569 u93 93),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3742,Z6811,Z3742,Z3742⟩⟩,⟨⟨Z609,(R Z4795 u90 90),Z609,Z609⟩,⟨(R Z1817 u107 107),(R Z5296 u86 86),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2826,Z5710,Z2826,Z2826⟩,⟨Z4010,Z6937,Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4303 u90 90),Z7157,(R u1 Z39 1)⟩,⟨(R Z941 u20 20),Z4897,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2070,(R Z5398 u90 90),Z2070,Z2070⟩,⟨(R u111 Z3257 111),(R Z5802 u107 107),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u71 Z320 71),Z4516,Z7505,(R u71 Z320 71)⟩,⟨(R Z1205 u20 20),(R (R Z4999 u78 78) u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2295,Z5481,Z2295,Z2295⟩,⟨Z3548,Z6723,Z3548,Z3548⟩⟩,⟨⟨Z499,Z4707,Z499,Z499⟩,⟨(R u96 (R u94 Z1635 94) 96),(R (R Z5202 u86 86) u90 90),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2613,(R Z5659 u100 100),Z2613,Z2613⟩,⟨Z3803,Z6858,Z3803,Z3803⟩⟩,⟨⟨(R u46 Z665 46),Z4812,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1876,(R Z5320 u90 90),Z1876,Z1876⟩,⟨Z2862,Z5728,Z2862,Z2862⟩,⟨Z4048,Z6977,Z4048,Z4048⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4332,Z7220,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z4933 u78 78) u86 86),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u121 Z2119 121),(R Z5414 u90 90),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3372,Z5819,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z337 7),Z4575,Z7598,(R u7 Z337 7)⟩,⟨(R u28 Z1302 28),(R Z5015 u78 78),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5499,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3609,Z6747,Z3609,Z3609⟩⟩,⟨⟨Z547,(R Z4743 u78 78),Z547,Z547⟩,⟨Z1706,(R (R Z5248 u86 86) u100 100),Z1706,Z1706⟩,⟨Z2656,(R (R Z5675 u100 100) u107 107),Z2656,Z2656⟩,⟨Z3840,Z6890,Z3840,Z3840⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z4844 u100 100),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1923,(R (R Z5338 u90 90) u93 93),Z1923,Z1923⟩,⟨(R (R Z2902 u54 54) u64 64),Z5748,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨(R Z4092 u78 78),Z7041,(R Z4092 u78 78),(R Z4092 u78 78)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4359,Z7267,(R u84 Z184 84)⟩,⟨Z1079,(R (R Z4950 u78 78) u90 90),Z1079,Z1079⟩,⟨Z2198,(R Z5447 u100 100),Z2198,Z2198⟩,⟨Z3427,Z5841,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z370 71),(R Z4610 u107 107),Z7662,(R u71 Z370 71)⟩,⟨(R Z1390 u92 92),(R Z5031 u78 78),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2472,(R Z5540 u93 93),Z2472,Z2472⟩,⟨Z3663,Z6779,Z3663,Z3663⟩⟩,⟨⟨Z573,(R Z4778 u86 86),Z573,Z573⟩,⟨(R Z1760 u100 100),(R Z5271 u86 86),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2719,(R Z5692 u100 100),Z2719,Z2719⟩,⟨Z3885,Z6912,Z3885,Z3885⟩⟩,⟨⟨(R u96 Z803 96),Z4861,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1977,(R Z5366 u90 90),Z1977,Z1977⟩,⟨(R u121 Z2962 121),Z5766,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4200 u86 86) u93 93),Z7063,(R (R Z4200 u86 86) u93 93),(R (R Z4200 u86 86) u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4228 u86 86),Z7073,(R u1 Z7 1)⟩,⟨(R u1 Z817 1),Z4866,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1993 7),(R Z5371 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3020 57),Z5771,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4388 u93 93) u107 107),Z7278,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4956 u78 78),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2242,(R Z5453 u100 100),Z2242,Z2242⟩,⟨Z3447,Z5846,Z3447,Z3447⟩⟩,⟨⟨(R u1 Z398 1),Z4640,Z7672,(R u1 Z398 1)⟩,⟨(R u28 Z1404 28),(R Z5036 u78 78),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2498,(R Z5547 u93 93),Z2498,Z2498⟩,⟨Z3691,Z6788,Z3691,Z3691⟩⟩,⟨⟨Z581,(R Z4783 u86 86),Z581,Z581⟩,⟨Z1765,(R Z5276 u86 86),Z1765,Z1765⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5698 u100 100),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z3976 u78 78),Z6919,(R Z3976 u78 78),(R Z3976 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4274 u90 90),Z7106,(R u65 Z27 65)⟩,⟨Z883,Z4886,Z883,Z883⟩,⟨Z2042,(R (R Z5387 u90 90) u107 107),Z2042,Z2042⟩,⟨Z3071,Z5787,Z3071,Z3071⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4484 u100 100),Z7349,(R (R Z298 u78 78) u86 86)⟩,⟨(R u71 Z1169 71),(R (R Z4975 u78 78) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2261,Z5469,Z2261,Z2261⟩,⟨Z3519,Z5863,Z3519,Z3519⟩⟩,⟨⟨Z462,Z4676,Z7811,Z462⟩,⟨(R Z1578 u32 32),(R Z5052 u78 78),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2556,(R Z5579 u93 93),Z2556,Z2556⟩,⟨Z3775,Z6824,Z3775,Z3775⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4801 u100 100),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1825,(R Z5304 u86 86),Z1825,Z1825⟩,⟨Z2836,Z5715,Z2836,Z2836⟩,⟨Z4019,Z6951,Z4019,Z4019⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4310 u90 90),Z7175,(R u65 Z62 65)⟩,⟨(R u84 Z948 84),Z4902,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z2078 u100 100),(R Z5403 u90 90),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3321,(R Z5808 u107 107),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z326 71),Z4544,Z7518,(R u71 Z326 71)⟩,⟨(R u96 (R u84 Z1225 84) 96),(R Z5004 u78 78),(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨(R u111 Z2336 111),Z5487,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3568,Z6733,Z3568,Z3568⟩⟩,⟨⟨Z517,Z4724,Z517,Z517⟩,⟨(R u1 Z1666 1),(R Z5211 u86 86),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2638 u52 52),(R Z5664 u100 100),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3824,Z6868,Z3824,Z3824⟩⟩,⟨⟨(R u7 Z710 7),(R Z4819 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1898,(R Z5325 u90 90),Z1898,Z1898⟩,⟨Z2869,Z5734,Z2869,Z2869⟩,⟨(R (R Z4060 u78 78) u90 90),Z6991,(R (R Z4060 u78 78) u90 90),(R (R Z4060 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4342,Z7229,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1025,(R (R (R Z4938 u78 78) u90 90) u93 93),Z1025,Z1025⟩,⟨(R Z2160 u58 58),(R Z5421 u93 93),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3382,Z5825,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z343 7),Z4583,Z7607,(R u7 Z343 7)⟩,⟨(R u28 Z1349 28),(R Z5020 u78 78),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u111 Z2435 111),Z5504,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3639,Z6752,Z3639,Z3639⟩⟩,⟨⟨(R u28 Z554 28),(R Z4748 u78 78),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1726,(R (R Z5255 u86 86) u100 100),Z1726,Z1726⟩,⟨(R u116 Z2693 116),(R Z5680 u100 100),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3861,Z6896,Z3861,Z3861⟩⟩,⟨⟨(R Z779 u32 32),(R Z4850 u107 107),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1931,(R (R Z5355 u90 90) u100 100),Z1931,Z1931⟩,⟨(R u116 Z2923 116),(R Z5753 u107 107),(R u116 Z2923 116),(R u116 Z2923 116)⟩,⟨(R Z4104 u78 78),Z7047,(R Z4104 u78 78),(R Z4104 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4240 u86 86),Z7077,(R u1 Z14 1)⟩,⟨(R u65 Z845 65),(R Z4870 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u111 (R u71 Z2012 71) 111),(R Z5375 u90 90),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u57 Z3030 57),Z5775,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4408 u93 93),Z7293,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1137 7),(R Z4960 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2246,Z5457,Z2246,Z2246⟩,⟨Z3472,Z5850,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z422 65),Z4650,Z7713,(R u65 Z422 65)⟩,⟨(R (R u28 (R Z1420 u20 20) 28) u32 32),(R Z5040 u78 78),(R (R u28 (R Z1420 u20 20) 28) u32 32),(R (R u28 (R Z1420 u20 20) 28) u32 32)⟩,⟨(R u57 Z2512 57),(R (R Z5556 u93 93) u107 107),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3713,Z6798,Z3713,Z3713⟩⟩,⟨⟨Z590,(R Z4788 u90 90),Z590,Z590⟩,⟨Z1787,(R (R Z5284 u86 86) u107 107),Z1787,Z1787⟩,⟨Z2764,(R Z5702 u100 100),Z2764,Z2764⟩,⟨Z3990,Z6924,Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4284 u90 90),Z7124,(R u65 Z31 65)⟩,⟨(R u84 Z894 84),Z4890,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z2052,(R Z5391 u90 90),Z2052,Z2052⟩,⟨Z3211,(R Z5793 u107 107),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z308 7),(R Z4492 u100 100),Z7405,(R u7 Z308 7)⟩,⟨(R u71 Z1175 71),(R (R Z4992 u78 78) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2284,(R Z5473 u107 107),Z2284,Z2284⟩,⟨Z3528,Z5869,Z3528,Z3528⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4687,Z7826,(R (R Z487 u78 78) u90 90)⟩,⟨(R u96 Z1586 96),(R Z5056 u78 78),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z5586 u93 93),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3782,Z6834,Z3782,Z3782⟩⟩,⟨⟨(R Z651 u93 93),Z4805,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1833,(R Z5312 u86 86),Z1833,Z1833⟩,⟨Z2852,(R Z5720 u107 107),Z2852,Z2852⟩,⟨Z4026,Z6955,Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4316 u93 93),Z7190,(R u65 Z66 65)⟩,⟨Z969,(R (R (R Z4925 u78 78) u86 86) u100 100),Z969,Z969⟩,⟨Z2083,(R Z5407 u90 90),Z2083,Z2083⟩,⟨Z3335,(R Z5812 u107 107),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z330 71),(R Z4554 u107 107),Z7548,(R u71 Z330 71)⟩,⟨(R u57 Z1239 57),(R Z5008 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5491,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3583,Z6737,Z3583,Z3583⟩⟩,⟨⟨Z525,(R (R Z4735 u78 78) u90 90),Z525,Z525⟩,⟨(R u65 Z1694 65),(R Z5217 u86 86),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2645 116),(R Z5668 u100 100),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3828,Z6880,Z3828,Z3828⟩⟩,⟨⟨(R u7 Z722 7),(R Z4825 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1903,(R (R Z5330 u90 90) u93 93),Z1903,Z1903⟩,⟨Z2875,Z5738,Z2875,Z2875⟩,⟨(R (R Z4068 u78 78) u93 93),Z7017,(R (R Z4068 u78 78) u93 93),(R (R Z4068 u78 78) u93 93)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4347,Z7257,(R Z162 u20 20)⟩,⟨Z1049,(R (R (R Z4943 u78 78) u90 90) u107 107),Z1049,Z1049⟩,⟨Z2177,(R Z5428 u93 93),Z2177,Z2177⟩,⟨Z3388,Z5831,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z363 71),Z4588,Z7623,(R u71 Z363 71)⟩,⟨Z1381,(R (R Z5024 u78 78) u107 107),Z1381,Z1381⟩,⟨(R u111 (R Z2448 u107 107) 111),Z5508,(R u111 (R Z2448 u107 107) 111),(R u111 (R Z2448 u107 107) 111)⟩,⟨Z3649,Z6757,Z3649,Z3649⟩⟩,⟨⟨(R u28 Z558 28),(R Z4769 u86 86),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1744,(R Z5261 u86 86),Z1744,Z1744⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z5685 u100 100),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3868,Z6902,Z3868,Z3868⟩⟩,⟨⟨(R Z783 u32 32),Z4854,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1954,(R (R Z5359 u90 90) u100 100),Z1954,Z1954⟩,⟨(R u57 Z2945 57),(R Z5758 u107 107),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4114 u78 78),Z7054,(R Z4114 u78 78),(R Z4114 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4252 u86 86),Z7083,(R u1 Z18 1)⟩,⟨(R u65 Z853 65),(R Z4875 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2019 71),(R Z5379 u90 90),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3034 57),Z5779,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z268,(R Z4416 u93 93),Z7299,Z268⟩,⟨(R u7 Z1145 7),(R Z4964 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2251,Z5461,Z2251,Z2251⟩,⟨Z3495,Z5854,Z3495,Z3495⟩⟩,⟨⟨(R u65 Z430 65),Z4658,Z7772,(R u65 Z430 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5044 u78 78),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2538 121),(R Z5564 u93 93),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3722,Z6807,Z3722,Z3722⟩⟩,⟨⟨(R Z597 u92 92),(R Z4792 u90 90),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R Z1814 u100 100),(R Z5293 u86 86),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z5706 u100 100),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨(R Z4002 u100 100),Z6931,(R Z4002 u100 100),(R Z4002 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4295 u90 90),Z7152,(R u1 Z36 1)⟩,⟨Z935,Z4894,Z935,Z935⟩,⟨Z2058,(R Z5395 u90 90),Z2058,Z2058⟩,⟨(R u111 Z3254 111),(R Z5799 u107 107),(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4500 u100 100),Z7470,(R u7 Z317 7)⟩,⟨Z1198,(R (R Z4996 u78 78) u100 100),Z1198,Z1198⟩,⟨(R (R Z2292 u100 100) u107 107),(R Z5478 u107 107),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3545,Z6717,Z3545,Z3545⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4695,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1598,(R (R (R Z5199 u86 86) u90 90) u107 107),Z1598,Z1598⟩,⟨Z2596,(R Z5656 u100 100),Z2596,Z2596⟩,⟨Z3787,Z6852,Z3787,Z3787⟩⟩,⟨⟨Z657,Z4809,Z657,Z657⟩,⟨(R Z1844 u52 52),(R Z5317 u90 90),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2856,Z5725,Z2856,Z2856⟩,⟨Z4042,Z6966,Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4327,Z7203,(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z4930 u78 78) u86 86),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u57 Z2099 57),(R Z5411 u90 90),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3355,(R Z5816 u107 107),Z3355,Z3355⟩⟩,⟨⟨Z334,Z4564,Z7571,Z334⟩,⟨(R u121 Z1277 121),(R (R Z5012 u78 78) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5496,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3593,Z6742,Z3593,Z3593⟩⟩,⟨⟨(R Z544 u107 107),(R Z4740 u78 78),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u65 Z1701 65),(R Z5221 u86 86),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2651,(R (R Z5672 u100 100) u107 107),Z2651,Z2651⟩,⟨Z3835,Z6887,Z3835,Z3835⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z4841 u100 100),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1919,(R (R Z5334 u90 90) u93 93),Z1919,Z1919⟩,⟨Z2888,Z5744,Z2888,Z2888⟩,⟨(R Z4084 u78 78),Z7037,(R Z4084 u78 78),(R Z4084 u78 78)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4355,Z7264,(R Z166 u20 20)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z4947 u78 78) u90 90),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5444 u100 100),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3422,Z5838,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z367 71),(R Z4603 u107 107),Z7653,(R u71 Z367 71)⟩,⟨Z1387,(R (R Z5028 u78 78) u107 107),Z1387,Z1387⟩,⟨(R u111 (R Z2452 u107 107) 111),(R Z5532 u93 93),(R u111 (R Z2452 u107 107) 111),(R u111 (R Z2452 u107 107) 111)⟩,⟨Z3656,Z6763,Z3656,Z3656⟩⟩,⟨⟨Z564,(R (R Z4775 u86 86) u107 107),Z564,Z564⟩,⟨Z1757,(R (R Z5268 u86 86) u107 107),Z1757,Z1757⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z5689 u100 100),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3882,Z6909,Z3882,Z3882⟩⟩,⟨⟨(R u96 Z794 96),Z4858,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5363 u90 90),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u121 Z2956 121),Z5762,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4120 u78 78),Z7059,(R Z4120 u78 78),(R Z4120 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4260 u90 90) u93 93),Z7090,(R u65 Z22 65)⟩,⟨Z864,Z4881,Z864,Z864⟩,⟨Z2030,(R (R Z5383 u90 90) u107 107),Z2030,Z2030⟩,⟨(R u121 Z3055 121),Z5783,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z286,(R Z4472 u100 100),Z7308,Z286⟩,⟨(R u71 Z1161 71),(R (R Z4969 u78 78) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2256,Z5465,Z2256,Z2256⟩,⟨Z3503,Z5858,Z3503,Z3503⟩⟩,⟨⟨Z452,Z4667,Z7798,Z452⟩,⟨Z1566,(R Z5048 u78 78),Z1566,Z1566⟩,⟨(R u121 Z2547 121),(R Z5570 u93 93),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3756,Z6813,Z3756,Z3756⟩⟩,⟨⟨Z615,(R Z4796 u90 90),Z615,Z615⟩,⟨Z1819,(R Z5297 u86 86),Z1819,Z1819⟩,⟨Z2827,Z5711,Z2827,Z2827⟩,⟨Z4011,Z6938,Z4011,Z4011⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4305 u90 90),Z7158,(R u1 Z40 1)⟩,⟨(R Z942 u20 20),Z4898,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2071,(R Z5399 u90 90),Z2071,Z2071⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z5803 u107 107),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),Z4524,Z7507,(R u71 Z321 71)⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z5000 u78 78) u100 100),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u46 Z2304 46),Z5482,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3550,Z6725,Z3550,Z3550⟩⟩,⟨⟨Z500,Z4715,Z500,Z500⟩,⟨(R u96 Z1640 96),(R (R Z5203 u86 86) u90 90),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2632,(R Z5660 u100 100),Z2632,Z2632⟩,⟨Z3805,Z6859,Z3805,Z3805⟩⟩,⟨⟨(R u46 Z667 46),(R Z4815 u93 93),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1893,(R Z5321 u90 90),Z1893,Z1893⟩,⟨Z2863,Z5729,Z2863,Z2863⟩,⟨(R (R Z4055 u78 78) u86 86),Z6978,(R (R Z4055 u78 78) u86 86),(R (R Z4055 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4334 u107 107),Z7222,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z4934 u78 78) u86 86),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u121 Z2126 121),(R Z5415 u90 90),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3373,Z5820,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z339 7),Z4576,Z7600,(R u7 Z339 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5016 u78 78),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u46 Z2370 46),Z5500,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3610,Z6748,Z3610,Z3610⟩⟩,⟨⟨(R u28 Z549 28),(R Z4744 u78 78),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1712,(R (R (R Z5249 u86 86) u100 100) u107 107),Z1712,Z1712⟩,⟨Z2657,(R (R Z5676 u100 100) u107 107),Z2657,Z2657⟩,⟨Z3854,Z6892,Z3854,Z3854⟩⟩,⟨⟨(R u71 Z748 71),(R Z4846 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1924,(R (R Z5339 u90 90) u93 93),Z1924,Z1924⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z5749,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨(R Z4096 u78 78),Z7042,(R Z4096 u78 78),(R Z4096 u78 78)⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4362,Z7268,(R Z189 u100 100)⟩,⟨Z1082,(R (R Z4951 u78 78) u90 90),Z1082,Z1082⟩,⟨(R Z2210 u47 47),(R Z5448 u100 100),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3428,Z5842,Z3428,Z3428⟩⟩,⟨⟨Z386,(R Z4611 u107 107),Z7663,Z386⟩,⟨(R Z1391 u92 92),(R Z5032 u78 78),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z5542 u93 93) u107 107),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3665,Z6780,Z3665,Z3665⟩⟩,⟨⟨Z574,(R Z4779 u86 86),Z574,Z574⟩,⟨(R Z1761 u100 100),(R Z5272 u86 86),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2735,(R Z5694 u100 100),Z2735,Z2735⟩,⟨Z3886,Z6913,Z3886,Z3886⟩⟩,⟨⟨(R u96 Z804 96),Z4862,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u7 Z1981 7),(R Z5367 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2963 121),Z5767,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4212 u86 86),Z7064,(R Z4212 u86 86),(R Z4212 u86 86)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33147 ok33147)
