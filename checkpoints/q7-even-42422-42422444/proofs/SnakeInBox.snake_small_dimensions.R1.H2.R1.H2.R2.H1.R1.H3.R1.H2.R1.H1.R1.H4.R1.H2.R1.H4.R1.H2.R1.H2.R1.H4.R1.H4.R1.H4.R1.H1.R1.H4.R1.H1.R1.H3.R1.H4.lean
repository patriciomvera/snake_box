import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s39505 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211559) (lf 909835981346619424) (lf 57349)) (node (lf 86322065875085) (lf 7895909108658213191704) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819194011) (lf 918839883945574464) (lf 12819194011) (lf 12819194011)) (node (lf 66526963769429) (lf 6051207670890045292552) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 9740205143287027277830) (lf 3342673) (lf 936845485422542896) (lf 9740205143287027277830)) (node (lf 12148056197) (lf 1053925883742339096) (lf 12148056197) (lf 12148056197)) (node (lf 55531042054213) (lf 8634085144969901506636) (lf 55531042054213) (lf 55531042054213)) (node (lf 1843297) (lf 7231790286609372577804) (lf 1843297) (lf 1843297))) (node (node (lf 3288473613) (lf 83571943604235) (lf 3288473613) (lf 3288473613)) (node (lf 130303739076749) (lf 94566053642284) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 1103472077786349576) (lf 1679437) (lf 1679437)) (node (lf 16040943791) (lf 8191237151226128269324) (lf 16040943791) (lf 16040943791))) (node (node (lf 84023517546408279781031942) (lf 105562445430848) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11363446580124630417428) (lf 963869284357554228) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 15101206673) (lf 1103483074916057126) (lf 15101206673) (lf 15101206673)) (node (lf 991297) (lf 8191093041535610290198) (lf 991297) (lf 991297)))) (node (node (node (lf 1204357) (lf 3211569) (lf 828752497295687716) (lf 1204357)) (node (lf 4228128799) (lf 810731503863889944) (lf 4228128799) (lf 4228128799)) (node (lf 12684992669) (lf 981890280339488832) (lf 12684992669) (lf 12684992669)) (node (lf 1558297154224275482) (lf 74772696530952) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 42334217805837) (lf 3473755) (lf 7305793463174249873470) (lf 42334217805837)) (node (lf 11208532105) (lf 7896071240443822080028) (lf 11208532105) (lf 11208532105)) (node (lf 56630151028807) (lf 1008922871475208276) (lf 56630151028807) (lf 56630151028807)) (node (lf 6913040483) (lf 6272586616372495335436) (lf 6913040483) (lf 6913040483))) (node (node (lf 1543675923) (lf 1008889888475185176) (lf 1543675923) (lf 1543675923)) (node (lf 11879702699) (lf 1008900882987483180) (lf 11879702699) (lf 11879702699)) (node (lf 121510062301381) (lf 1103483073171226636) (lf 121510062301381) (lf 121510062301381)) (node (lf 811091) (lf 675621313871790100) (lf 811091) (lf 811091))) (node (node (lf 48929945346069) (lf 963886877550231636) (lf 48929945346069) (lf 48929945346069)) (node (lf 65424633159703) (lf 7822284278442500816950) (lf 65424633159703) (lf 65424633159703)) (node (lf 14698569923) (lf 1103486374658949176) (lf 14698569923) (lf 14698569923)) (node (lf 3178761) (lf 7674737329858134196246) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 7453313359374526644262) (lf 2483101701)) (node (lf 35736342732825) (lf 8633941001194523066392) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738356162593) (lf 1008918473160097864) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832853205) (lf 7231952413996934955016) (lf 14832853205) (lf 14832853205))) (node (node (lf 7527046280383705464964) (lf 3424615) (lf 1071978764487606360) (lf 7527046280383705464964)) (node (lf 1450121) (lf 954848891365916700) (lf 1450121) (lf 1450121)) (node (lf 40136939708425) (lf 117655798054998) (lf 40136939708425) (lf 40136939708425)) (node (lf 13208400238163494748198) (lf 7453223273088327909388) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 46731190542357) (lf 94562832187403) (lf 46731190542357) (lf 46731190542357)) (node (lf 1369129474381430800) (lf 819754095073476660) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 7449747535) (lf 1103489670777962516) (lf 7449747535) (lf 7449747535)) (node (lf 2007221) (lf 6272640663966070390804) (lf 2007221) (lf 2007221))) (node (node (lf 48932092846089) (lf 1053962166686400523) (lf 48932092846089) (lf 48932092846089)) (node (lf 9076653869361651925142) (lf 8265096208204882935862) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269653250196) (lf 1103492972668338246) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3293455) (lf 7674611231267590848538) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221798021) (lf 3490121) (lf 7453277332776530870314) (lf 13221798021)) (node (lf 15235063971) (lf 954846691940007960) (lf 15235063971) (lf 15235063971)) (node (lf 13356277955) (lf 123153356161096) (lf 13356277955) (lf 13356277955)) (node (lf 105785658228184424664121374) (lf 8191246156226359771144) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 1187975) (lf 3473779) (lf 1187975) (lf 1187975)) (node (lf 8633859947400709554314) (lf 810742497637990444) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99740291179273090748661770) (lf 123153758863456) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941739) (lf 8191120057635816423436) (lf 1941739) (lf 1941739))) (node (node (lf 99516339626117) (lf 98965107179572) (lf 99516339626117) (lf 99516339626117)) (node (lf 1466419) (lf 963869282075738164) (lf 1466419) (lf 1466419)) (node (lf 16040845519) (lf 134703462531104) (lf 16040845519) (lf 16040845519)) (node (lf 1693419988264353848) (lf 882786896731209748) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 10671595675) (lf 9060679780) (lf 10671595675) (lf 10671595675)) (node (lf 12416639157) (lf 1053942376819408950) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568553951430) (lf 6493884492663606050824) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3277083) (lf 891803990382395424) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548869) (lf 3326247) (lf 6789149506826970382372) (lf 548869)) (node (lf 121506572230797) (lf 7084324427007554584600) (lf 121506572230797) (lf 121506572230797)) (node (lf 104466222497946) (lf 8265096213702441074752) (lf 104466222497946) (lf 104466222497946)) (node (lf 66526426865689) (lf 7305586267904576503816) (lf 66526426865689) (lf 66526426865689))) (node (node (lf 684626317392527492) (lf 3473749) (lf 7305793459875714990136) (lf 684626317392527492)) (node (lf 56628540137507) (lf 774704905868115996) (lf 56628540137507) (lf 56628540137507)) (node (lf 97926681115943860034904068) (lf 112158239916108) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6510338129) (lf 666609716570521612) (lf 6510338129) (lf 6510338129))) (node (node (lf 5435957257) (lf 112159246352395) (lf 5435957257) (lf 5435957257)) (node (lf 8707709976289488437388) (lf 918828890037256236) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388872717) (lf 1103486371437723656) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960177) (lf 891789697939456012) (lf 16040960177) (lf 16040960177))) (node (node (lf 118209782161559) (lf 123151745351687) (lf 118209782161559) (lf 118209782161559)) (node (lf 103915996881045) (lf 1008905280631341108) (lf 103915996881045) (lf 103915996881045)) (node (lf 6107603027) (lf 1103492970520854566) (lf 6107603027) (lf 6107603027)) (node (lf 3187075) (lf 7305703369191469744150) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335431) (lf 3326257) (lf 8191237164420267802660) (lf 1335431)) (node (lf 6375596059) (lf 7527091320773662916632) (lf 6375596059) (lf 6375596059)) (node (lf 11732417495893667069982) (lf 1008911877701107776) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122610379350171) (lf 7453223270889304653832) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 81000834017453136398098442) (lf 3211615) (lf 7674737355146901635140) (lf 81000834017453136398098442)) (node (lf 1450151) (lf 864776898415689756) (lf 1450151) (lf 1450151)) (node (lf 98531217785703672605851654) (lf 116556286427220) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7181492323) (lf 693631314334793740) (lf 7181492323) (lf 7181492323))) (node (node (lf 10403094675) (lf 83571944390680) (lf 10403094675) (lf 10403094675)) (node (lf 11745452199) (lf 94566456541228) (lf 11745452199) (lf 11745452199)) (node (lf 130306155323533) (lf 1103492968776024076) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023669) (lf 6789095454835348815892) (lf 2023669) (lf 2023669))) (node (node (lf 31337759301641) (lf 1053958868151468043) (lf 31337759301641) (lf 31337759301641)) (node (lf 105015777091735) (lf 864791190858891318) (lf 105015777091735) (lf 105015777091735)) (node (lf 48933972369477) (lf 134702523154488) (lf 48933972369477) (lf 48933972369477)) (node (lf 3293449) (lf 936831191771381782) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630618117) (lf 3195205) (lf 8781478932684030279718) (lf 4630618117)) (node (lf 87046201075363972919820304) (lf 954846689523990552) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691421881) (lf 1008922871206674504) (lf 106115691421881) (lf 106115691421881)) (node (lf 15101305037) (lf 8781478916191355863048) (lf 15101305037) (lf 15101305037))) (node (node (lf 253969) (lf 3441003) (lf 253969) (lf 253969)) (node (lf 10994466657705893576714) (lf 1008892085149630492) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 48933703852101) (lf 117656200872022) (lf 48933703852101) (lf 48933703852101)) (node (lf 1630363545429098538) (lf 8781388846397831544844) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 83418980732527781374738436) (lf 1053936877918584843) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1450159) (lf 7527136372163099492404) (lf 1450159) (lf 1450159)) (node (lf 6375989319) (lf 134700107235348) (lf 6375989319) (lf 6375989319)) (node (lf 8121147447) (lf 7453232284685629177876) (lf 8121147447) (lf 8121147447))) (node (node (lf 101715094462601) (lf 123152013983751) (lf 101715094462601) (lf 101715094462601)) (node (lf 1515577) (lf 963870383869182006) (lf 1515577) (lf 1515577)) (node (lf 48934106488855) (lf 1103512763877933126) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227925) (lf 882790195266093082) (lf 3227925) (lf 3227925)))) (node (node (node (lf 319495) (lf 3293515) (lf 891806190613872682) (lf 319495)) (node (lf 12013887651) (lf 963853889852588056) (lf 12013887651) (lf 12013887651)) (node (lf 13624729795) (lf 8456536136) (lf 13624729795) (lf 13624729795)) (node (lf 123710025195727) (lf 8191291192222633558024) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 1302667) (lf 3375481) (lf 1302667) (lf 1302667)) (node (lf 24741897609229) (lf 7084369473998944649260) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410282221763) (lf 8053899364) (lf 120410282221763) (lf 120410282221763)) (node (lf 1941677) (lf 792710506137124876) (lf 1941677) (lf 1941677))) (node (node (lf 6641530511650192507012) (lf 100064618807350) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12148170915) (lf 98964502806580) (lf 12148170915) (lf 12148170915)) (node (lf 44535388905489) (lf 134706147213344) (lf 44535388905489) (lf 44535388905489)) (node (lf 1941725) (lf 891794095985967124) (lf 1941725) (lf 1941725))) (node (node (lf 14698127515) (lf 8053899275) (lf 14698127515) (lf 14698127515)) (node (lf 12416639129) (lf 963875879145504832) (lf 12416639129) (lf 12416639129)) (node (lf 1108007568553853078) (lf 7453115184498247565320) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3473693) (lf 909820588183601184) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 286731) (lf 3309867) (lf 7453250307880231714852) (lf 286731)) (node (lf 990878240020267148) (lf 774702706844860440) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548469) (lf 954868682575216704) (lf 1548469) (lf 1548469)) (node (lf 66526426767385) (lf 693629111553441800) (lf 66526426767385) (lf 66526426767385))) (node (node (lf 352267) (lf 3408215) (lf 8781532985775163473976) (lf 352267)) (node (lf 10847144912192639614982) (lf 7527082315773431414812) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 954875284410613892) (lf 1053954471044661324) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6510223393) (lf 6493929530858903093260) (lf 6510223393) (lf 6510223393))) (node (node (lf 9731940489) (lf 702645114081869848) (lf 9731940489) (lf 9731940489)) (node (lf 4228259887) (lf 954857687458938924) (lf 4228259887) (lf 4228259887)) (node (lf 1495239061920055308) (lf 1103496267042521096) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1941713) (lf 999876089399148556) (lf 1941713) (lf 1941713))) (node (node (lf 7895918115861830975622) (lf 9060679752) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857884217955877012) (lf 98964503035956) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839151123) (lf 1103483075587145776) (lf 5839151123) (lf 5839151123)) (node (lf 3252619) (lf 828744800714293270) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597579) (lf 3473717) (lf 999889283538681892) (lf 1597579)) (node (lf 10671579287) (lf 819738703118647320) (lf 10671579287) (lf 10671579287)) (node (lf 12953575599) (lf 105561170149440) (lf 12953575599) (lf 12953575599)) (node (lf 122610245001371) (lf 7305658325498614562824) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 95118293082253) (lf 3514795) (lf 8191291225207982391364) (lf 95118293082253)) (node (lf 12416589989) (lf 85769960620060) (lf 12416589989) (lf 12416589989)) (node (lf 118211393151171) (lf 1053958869493825620) (lf 118211393151171) (lf 118211393151171)) (node (lf 128658095751330) (lf 882782497342226444) (lf 128658095751330) (lf 128658095751330))) (node (node (lf 12013723795) (lf 819740903148535836) (lf 12013723795) (lf 12013723795)) (node (lf 16040452263) (lf 7084369478396991160372) (lf 16040452263) (lf 16040452263)) (node (lf 8707800064226900869260) (lf 1103464382010146836) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023651) (lf 765693303332274196) (lf 2023651) (lf 2023651))) (node (node (lf 31338296188949) (lf 116557293273172) (lf 31338296188949) (lf 31338296188949)) (node (lf 105015642841239) (lf 954863182198407222) (lf 105015642841239) (lf 105015642841239)) (node (lf 1531270608053633044) (lf 1103492972131467326) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3244301) (lf 891797393312579610) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000343173) (lf 3162439) (lf 7453376409769309945894) (lf 10000343173)) (node (lf 2617548835) (lf 83570937364504) (lf 2617548835) (lf 2617548835)) (node (lf 106115624304816) (lf 981902372551442504) (lf 106115624304816) (lf 106115624304816)) (node (lf 14832738461) (lf 7453367386077380771848) (lf 14832738461) (lf 14832738461))) (node (node (lf 385035) (lf 3162479) (lf 385035) (lf 385035)) (node (lf 11745468587) (lf 85769960849436) (lf 11745468587) (lf 11745468587)) (node (lf 12101460473106039095364) (lf 119854821310554) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 131407411962059) (lf 7305658327697637818380) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 99516339626131) (lf 94567060717612) (lf 99516339626131) (lf 99516339626131)) (node (lf 1450157) (lf 8265006135112823734324) (lf 1450157) (lf 1450157)) (node (lf 14027448519) (lf 1103489670912180246) (lf 14027448519) (lf 14027448519)) (node (lf 7986798679) (lf 7453250299084138692628) (lf 7986798679) (lf 7986798679))) (node (node (lf 101165338640532) (lf 1053965465221333003) (lf 101165338640532) (lf 101165338640532)) (node (lf 35737953558553) (lf 8634085132875273601078) (lf 35737953558553) (lf 35737953558553)) (node (lf 103367511405016791359471638) (lf 134705073340504) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3227927) (lf 8781559990880253329434) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1368199) (lf 3457357) (lf 7305766433879904206896) (lf 1368199)) (node (lf 55528894341157) (lf 8265123213309972791320) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235375299) (lf 128651317035080) (lf 15235375299) (lf 15235375299)) (node (lf 122610245099727) (lf 5682263784414951669772) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1695879) (lf 3506553) (lf 1695879) (lf 1695879)) (node (lf 1351106279510409228) (lf 7822284272944942678060) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 129206509461699) (lf 128650914381926) (lf 129206509461699) (lf 129206509461699)) (node (lf 61030076833871) (lf 7674674273965792755724) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 7822230220957683957892) (lf 1008911876090232843) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12282388627) (lf 918833288083767348) (lf 12282388627) (lf 12282388627)) (node (lf 12396644407632502292496) (lf 1103489671851704356) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8523735135) (lf 936830092259754004) (lf 8523735135) (lf 8523735135))) (node (node (lf 1286173) (lf 128650914381835) (lf 1286173) (lf 1286173)) (node (lf 12953526425) (lf 1053947873035092032) (lf 12953526425) (lf 12953526425)) (node (lf 48934106603545) (lf 666607513789169672) (lf 48934106603545) (lf 48934106603545)) (node (lf 3211553) (lf 891813885987192864) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 548899) (lf 3457325) (lf 7305703376888051138596) (lf 548899)) (node (lf 990895282651824268) (lf 7527082313574408159256) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12953559213) (lf 963875881427320896) (lf 12953559213) (lf 12953559213)) (node (lf 1794139) (lf 882780298318970888) (lf 1794139) (lf 1794139))) (node (node (lf 1400971) (lf 3227993) (lf 909828285704781880) (lf 1400971)) (node (lf 12282355879) (lf 810733702887145500) (lf 12282355879) (lf 12282355879)) (node (lf 116561924366468) (lf 963886876543598676) (lf 116561924366468) (lf 116561924366468)) (node (lf 123709958095056) (lf 7674521151578461880332) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 14026940553) (lf 954846692946640920) (lf 14026940553) (lf 14026940553)) (node (lf 7449468971) (lf 1008900881242652716) (lf 7449468971) (lf 7449468971)) (node (lf 121509793849541) (lf 1103463281961631756) (lf 121509793849541) (lf 121509793849541)) (node (lf 130857723101360) (lf 6789077440436839301140) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 1253401) (lf 112156897542155) (lf 1253401) (lf 1253401)) (node (lf 34638441930775) (lf 1053941277307781172) (lf 34638441930775) (lf 34638441930775)) (node (lf 14295916691) (lf 1103496269726875696) (lf 14295916691) (lf 14295916691)) (node (lf 3326211) (lf 7453367393773962166294) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7158066364012550996100) (lf 3162431) (lf 792724799788285990) (lf 7158066364012550996100)) (node (lf 14966579351) (lf 7896071238244798824472) (lf 14966579351) (lf 14966579351)) (node (lf 864796144030826654) (lf 1053947873974894656) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 999920078253801626) (lf 7453250292487068925960) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 112711552835717) (lf 3457381) (lf 999907975236354118) (lf 112711552835717)) (node (lf 1515685) (lf 7896161312436369653788) (lf 1515685) (lf 1515685)) (node (lf 117661570228358) (lf 981902374967394390) (lf 117661570228358) (lf 117661570228358)) (node (lf 195719848296484) (lf 6125057699778824273932) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 7748434236364146507923) (lf 85770967646236) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416622125) (lf 7896026217641687826484) (lf 35737416622125) (lf 35737416622125)) (node (lf 1695823) (lf 1103475377126588436) (lf 1695823) (lf 1695823)) (node (lf 1859763) (lf 81369766297620) (lf 1859763) (lf 1859763))) (node (node (lf 48932092846101) (lf 117656804851798) (lf 48932092846101) (lf 48932092846101)) (node (lf 135802505322647) (lf 100064014434358) (lf 135802505322647) (lf 135802505322647)) (node (lf 1098999269653364932) (lf 1103496271069052996) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3162383) (lf 6494019610548032061466) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074117765) (lf 3293511) (lf 936839987864404006) (lf 11074117765)) (node (lf 6644097059) (lf 7896161310237346398232) (lf 6644097059) (lf 6644097059)) (node (lf 4765294659) (lf 1008926169741606984) (lf 4765294659) (lf 4765294659)) (node (lf 69825498701915) (lf 8781532959386884407304) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 647199) (lf 3482023) (lf 647199) (lf 647199)) (node (lf 15772000427) (lf 1053928083168247836) (lf 15772000427) (lf 15772000427)) (node (lf 58829174317131) (lf 119855224127578) (lf 58829174317131) (lf 58829174317131)) (node (lf 1071986469458690218) (lf 7305676342096147333132) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 117108525703317) (lf 954862082686615563) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953460881) (lf 864790092555223092) (lf 12953460881) (lf 12953460881)) (node (lf 14966972619) (lf 134701180551200) (lf 14966972619) (lf 14966972619)) (node (lf 16577642678) (lf 828743701202665492) (lf 16577642678) (lf 16577642678))) (node (node (lf 1269787) (lf 123154631426144) (lf 1269787) (lf 1269787)) (node (lf 66524816023605) (lf 100064014663734) (lf 66524816023605) (lf 66524816023605)) (node (lf 135804653068487) (lf 5682227753418909384712) (lf 135804653068487) (lf 135804653068487)) (node (lf 3490073) (lf 891802890870751264) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9739988966106397196292) (lf 3211601) (lf 7453376415266868084784) (lf 9739988966106397196292)) (node (lf 12148056227) (lf 1008889887871205400) (lf 12148056227) (lf 12148056227)) (node (lf 55530236715075) (lf 954875279644983372) (lf 55530236715075) (lf 55530236715075)) (node (lf 1008928926708973726) (lf 6272559594774731063308) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 7600842271574581133446) (lf 3416479) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 103915460059277) (lf 864785694911365164) (lf 103915460059277) (lf 103915460059277)) (node (lf 8634004080183119200394) (lf 1103463281693196296) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13503516619794991923246) (lf 7453340366678639755276) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 47832447049751) (lf 105561169854475) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339638579237) (lf 954862083760619572) (lf 31339638579237) (lf 31339638579237)) (node (lf 15101206735) (lf 134701180977188) (lf 15101206735) (lf 15101206735)) (node (lf 1040505) (lf 891795194289324054) (lf 1040505) (lf 1040505))) (node (node (lf 18143888187405) (lf 6641530511643681980440) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685041835) (lf 7896125303430559924288) (lf 12685041835) (lf 12685041835)) (node (lf 66526426882121) (lf 7305577260705321746440) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326241) (lf 104459510726688) (lf 3326241) (lf 3326241)))))) (node (node (node (node (node (lf 90117) (lf 3227943) (lf 936857579513495584) (lf 90117)) (node (lf 103914386186389) (lf 702645111464624152) (lf 103914386186389) (lf 103914386186389)) (node (lf 12013887643) (lf 918839885153534016) (lf 12013887643) (lf 12013887643)) (node (lf 53332287332377) (lf 6493929528659879837704) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 9731907717) (lf 3375445) (lf 999895880608448560) (lf 9731907717)) (node (lf 99517413499013) (lf 83571340410904) (lf 99517413499013) (lf 99517413499013)) (node (lf 55531042086981) (lf 1008918474770874444) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690018385) (lf 7305577262904345001996) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 5435957261) (lf 85771235328007) (lf 5435957261) (lf 5435957261)) (node (lf 8707709976289488486564) (lf 94566456295468) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388921925) (lf 1103473177297993736) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407344681134) (lf 8781532961585907662860) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 100615582834835) (lf 112155286896647) (lf 100615582834835) (lf 100615582834835)) (node (lf 1387137825643986964) (lf 981883682867068980) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1008921229322190992) (lf 1103486373450989606) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 794689) (lf 6789149499130388987926) (lf 794689) (lf 794689)))) (node (node (node (lf 1335429) (lf 3244337) (lf 7453340379872779288612) (lf 1335429)) (node (lf 6375612447) (lf 810731504266543128) (lf 6375612447) (lf 6375612447)) (node (lf 1564735) (lf 1008911876358930496) (lf 1564735) (lf 1564735)) (node (lf 1558297154224209946) (lf 6272631650169745866760) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 80999653353768227677749252) (lf 3490139) (lf 882809986475393086) (lf 80999653353768227677749252)) (node (lf 1368229) (lf 864776897073512476) (lf 1368229) (lf 1368229)) (node (lf 56630687899719) (lf 8634085149367948017748) (lf 56630687899719) (lf 56630687899719)) (node (lf 7181475939) (lf 6789095450437302304780) (lf 7181475939) (lf 7181475939))) (node (node (lf 1812111379) (lf 1008889885857349643) (lf 1812111379) (lf 1812111379)) (node (lf 11879702695) (lf 94566053871660) (lf 11879702695) (lf 11879702695)) (node (lf 130306155323589) (lf 1103486371706159116) (lf 130306155323589) (lf 130306155323589)) (node (lf 811059) (lf 8781325800401094754324) (lf 811059) (lf 811059))) (node (node (lf 18143619768329) (lf 1008922873824018516) (lf 18143619768329) (lf 18143619768329)) (node (lf 93696104730989123407855638) (lf 7896071254737473241142) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14698569875) (lf 1103489673193881656) (lf 14698569875) (lf 14698569875)) (node (lf 3211529) (lf 891795195497594902) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 7674674288259443916838) (lf 4630585349)) (node (lf 53328528777241) (lf 864774699392434200) (lf 53328528777241) (lf 53328528777241)) (node (lf 35737953509409) (lf 112158239719496) (lf 35737953509409) (lf 35737953509409)) (node (lf 14832853197) (lf 7305739390291907379208) (lf 14832853197) (lf 14832853197))) (node (node (lf 7527046286980976582794) (lf 3457383) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1515657) (lf 8265105201110486532124) (lf 1515657) (lf 1515657)) (node (lf 48933703852103) (lf 117656200708182) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925227) (lf 7674584201973245181964) (lf 1925227) (lf 1925227))) (node (node (lf 46732801155093) (lf 918828887084204043) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702701) (lf 819754096281436212) (lf 11879702701) (lf 11879702701)) (node (lf 5302214727) (lf 1103490770289606676) (lf 5302214727) (lf 5302214727)) (node (lf 8523817079) (lf 6494001592850987663380) (lf 8523817079) (lf 8523817079))) (node (node (lf 84628054252200188107210760) (lf 119855828107354) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 9076626847213796245654) (lf 954863184614424630) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1761367) (lf 1103496271203270726) (lf 1761367) (lf 1761367)) (node (lf 3326223) (lf 7305703371390492999706) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1105927) (lf 3162443) (lf 792726998811541546) (lf 1105927)) (node (lf 11476983971) (lf 954846692342661144) (lf 11476983971) (lf 11476983971)) (node (lf 13624713411) (lf 123153758814280) (lf 13624713411) (lf 13624713411)) (node (lf 105785658228184424395685918) (lf 7674755336560062316552) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 1302673) (lf 3506547) (lf 1302673) (lf 1302673)) (node (lf 1417261) (lf 810742497772208172) (lf 1417261) (lf 1417261)) (node (lf 99740291233316286277107722) (lf 1053965466160939104) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15906726093) (lf 8781415867995595816972) (lf 15906726093) (lf 15906726093))) (node (node (lf 117108525670533) (lf 98964099989515) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691421747) (lf 1008905279020531764) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 134703730999328) (lf 1712209) (lf 1712209)) (node (lf 2007277) (lf 8191237155624174780436) (lf 2007277) (lf 2007277))) (node (node (lf 120407194837147) (lf 8053882891) (lf 120407194837147) (lf 120407194837147)) (node (lf 101717107974297) (lf 100064014827574) (lf 101717107974297) (lf 101717107974297)) (node (lf 999917328870719638) (lf 6789032397843495747592) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3326235) (lf 936839987327189024) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 155655) (lf 3162411) (lf 747687704002871332) (lf 155655)) (node (lf 103914386137229) (lf 774702703623634968) (lf 103914386137229) (lf 103914386137229)) (node (lf 103366039781530) (lf 954868680830386240) (lf 103366039781530) (lf 103366039781530)) (node (lf 66526963769417) (lf 7674521149379438624776) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 1138699) (lf 3490133) (lf 7453367412465659838520) (lf 1138699)) (node (lf 56628540203047) (lf 774704906270769180) (lf 56628540203047) (lf 56628540203047)) (node (lf 117111747289283) (lf 112158642569292) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332689952801) (lf 8191020978444014092300) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 3288604689) (lf 117656804573195) (lf 3288604689) (lf 3288604689)) (node (lf 1433647) (lf 918828890439909420) (lf 1433647) (lf 1433647)) (node (lf 1495239061920104516) (lf 1103489669972656136) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1958097) (lf 7674755338759085572108) (lf 1958097) (lf 1958097))) (node (node (lf 118209782145171) (lf 123154362794056) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002857885867424759972) (lf 1008905281033994292) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5704933395) (lf 134701315194918) (lf 5704933395) (lf 5704933395)) (node (lf 3195139) (lf 792716003695263766) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597575) (lf 3375413) (lf 7674737337554715590692) (lf 1597575)) (node (lf 4228112407) (lf 7822239225953552613400) (lf 4228112407) (lf 4228112407)) (node (lf 11732696719620923899934) (lf 1008911878103760960) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 121510733373595) (lf 738665111585325064) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 86321394720901) (lf 3277151) (lf 891820484265033796) (lf 86321394720901)) (node (lf 12416508041) (lf 864776898818342940) (lf 12416508041) (lf 12416508041)) (node (lf 98531217821732469624815622) (lf 116556689080404) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7181459523) (lf 8781343810401557757964) (lf 7181459523) (lf 7181459523))) (node (node (lf 12013707411) (lf 83570936971275) (lf 12013707411) (lf 12013707411)) (node (lf 12819226795) (lf 1053936878858616876) (lf 12819226795) (lf 12819226795)) (node (lf 121509793800333) (lf 134699570364428) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007267) (lf 7231817312605183361044) (lf 2007267) (lf 2007267))) (node (node (lf 48929945346057) (lf 116557293224020) (lf 48929945346057) (lf 48929945346057)) (node (lf 101717107859607) (lf 8633941017687197483062) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972254741) (lf 1103512762938409016) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326217) (lf 999881586957287446) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630683653) (lf 3227973) (lf 855775194571587622) (lf 4630683653)) (node (lf 87046201075363972919787536) (lf 963853888912949272) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115691389105) (lf 116554944118856) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101304989) (lf 7305766411889671651336) (lf 15101304989) (lf 15101304989))) (node (node (lf 385041) (lf 3457387) (lf 385041) (lf 385041)) (node (lf 90068884478223274941366282) (lf 8634085118581622439964) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120437257) (lf 1008926170010091610) (lf 44535120437257) (lf 44535120437257)) (node (lf 1630361895557480490) (lf 6272640659568023879692) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 83418980840614172431630340) (lf 94567060668460) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12953460911) (lf 7822284277342989189172) (lf 12953460911) (lf 12953460911)) (node (lf 7449731143) (lf 1103503964429336596) (lf 7449731143) (lf 7449731143)) (node (lf 8523800679) (lf 8781397857995132813332) (lf 8523800679) (lf 8523800679))) (node (node (lf 101715094446217) (lf 123154362826848) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953558581) (lf 963870384271835190) (lf 35737953558581) (lf 35737953558581)) (node (lf 52232641372183) (lf 134703731114058) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277077) (lf 7453376403172240179226) (lf 3277077) (lf 3277077)))) (node (node (node (lf 581639) (lf 3342667) (lf 7674755355251759988778) (lf 581639)) (node (lf 15235113123) (lf 963853889986805784) (lf 15235113123) (lf 15235113123)) (node (lf 14161600707) (lf 8053899336) (lf 14161600707) (lf 14161600707)) (node (lf 123710025195679) (lf 999873890375893000) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 1695883) (lf 3408249) (lf 1695883) (lf 1695883)) (node (lf 26941055082509) (lf 819749698234925100) (lf 26941055082509) (lf 26941055082509)) (node (lf 129206375243971) (lf 128650914381924) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906480301) (lf 7231952416195958210572) (lf 15906480301) (lf 15906480301))) (node (node (lf 7822122132367603810436) (lf 100063611633675) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12148170899) (lf 7822338320538517733428) (lf 12148170899) (lf 12148170899)) (node (lf 53331750363153) (lf 1103473179177041956) (lf 53331750363153) (lf 53331750363153)) (node (lf 1941693) (lf 8191246162823429537812) (lf 1941693) (lf 1941693))) (node (node (lf 14698143899) (lf 9329115238) (lf 14698143899) (lf 14698143899)) (node (lf 12953526453) (lf 1008911876090298432) (lf 12953526453) (lf 12953526453)) (node (lf 53332287348821) (lf 7674476113383164837896) (lf 53332287348821) (lf 53332287348821)) (node (lf 3490077) (lf 828759092217905184) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 548875) (lf 3326251) (lf 7674611236765148987428) (lf 548875)) (node (lf 990895282651873428) (lf 6715425574329711493144) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548461) (lf 8265105220901695832128) (lf 1548461) (lf 1548461)) (node (lf 103971162662587912732344344) (lf 6272586614173472079880) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 614411) (lf 3424599) (lf 7674737348549831868472) (lf 614411)) (node (lf 10847144912193109417990) (lf 7822230220953321111580) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 112163408068740) (lf 1053954471447314508) (lf 112163408068740) (lf 112163408068740)) (node (lf 123710025212113) (lf 7231799293808627335180) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 11879456909) (lf 774702707851493400) (lf 11879456909) (lf 11879456909)) (node (lf 7449485359) (lf 963864886311043116) (lf 7449485359) (lf 7449485359)) (node (lf 114912724082885) (lf 134699301928968) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941681) (lf 675621310113693716) (lf 1941681) (lf 1941681))) (node (node (lf 7896026202252887867526) (lf 9329115208) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9002857885867424645268) (lf 98964100399156) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430150867) (lf 1103489672657010736) (lf 14430150867) (lf 14430150867)) (node (lf 3260675) (lf 7305766419586253045782) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335443) (lf 3506485) (lf 6789167522324991524902) (lf 1335443)) (node (lf 12819095707) (lf 819738703521300504) (lf 12819095707) (lf 12819095707)) (node (lf 12953575583) (lf 105561572802624) (lf 12953575583) (lf 12953575583)) (node (lf 120410684874907) (lf 747672310840082440) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 112710479126669) (lf 3375461) (lf 999906875724726340) (lf 112710479126669)) (node (lf 11879620745) (lf 85770363273244) (lf 11879620745) (lf 11879620745)) (node (lf 963883583311200390) (lf 116556689244244) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 195719848542276) (lf 891789696731185164) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 14161207443) (lf 954848891969896476) (lf 14161207443) (lf 14161207443)) (node (lf 16040583343) (lf 819754093060210740) (lf 16040583343) (lf 16040583343)) (node (lf 8707854109071898132620) (lf 134700106776596) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023635) (lf 828743699054985236) (lf 2023635) (lf 2023635))) (node (node (lf 48930482233365) (lf 1008923973335646294) (lf 48930482233365) (lf 48930482233365)) (node (lf 100617327796375) (lf 963870381587365942) (lf 100617327796375) (lf 100617327796375)) (node (lf 1531272257522401300) (lf 134702925807678) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3260685) (lf 6789149501329412243482) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11074084997) (lf 3211591) (lf 7674737338654227218470) (lf 11074084997)) (node (lf 2885984291) (lf 83571340017688) (lf 2885984291) (lf 2885984291)) (node (lf 106115624272048) (lf 1008923970718318664) (lf 106115624272048) (lf 106115624272048)) (node (lf 8265136760400524181660) (lf 7674728314962298044424) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 647179) (lf 3285391) (lf 647179) (lf 647179)) (node (lf 129204361732267) (lf 85770363502620) (lf 129204361732267) (lf 129204361732267)) (node (lf 12101460469257547055112) (lf 119855223963738) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 131407411962027) (lf 7453232280287582666764) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 117108525670547) (lf 94566456066059) (lf 117108525670547) (lf 117108525670547)) (node (lf 106114751766673) (lf 864790091213045812) (lf 106114751766673) (lf 106114751766673)) (node (lf 14966989007) (lf 1103490770423824406) (lf 14966989007) (lf 14966989007)) (node (lf 7986798647) (lf 7231916391796985692180) (lf 7986798647) (lf 7986798647))) (node (node (lf 828746454143238280) (lf 123153356161031) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 66524816023607) (lf 1008906380142968886) (lf 66524816023607) (lf 66524816023607)) (node (lf 103367511432038939215052822) (lf 134706147213400) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3277079) (lf 999883785980543002) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1630343) (lf 3490125) (lf 855780692129726512) (lf 1630343)) (node (lf 10773132750418740527108) (lf 981868289704280088) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8338874188302428700867) (lf 8456699976) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 122610245099679) (lf 666609712812425228) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1433759) (lf 3539321) (lf 1433759) (lf 1433759)) (node (lf 97318390292645) (lf 7896071249239915102252) (lf 97318390292645) (lf 97318390292645)) (node (lf 129207314800843) (lf 8456700006) (lf 129207314800843) (lf 129207314800843)) (node (lf 61030076833839) (lf 828739303156154380) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7822230220957885309060) (lf 105559827677191) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1466531) (lf 918833288486420532) (lf 1466531) (lf 1466531)) (node (lf 12396644407632502259728) (lf 1103490771363348516) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523604031) (lf 7305604289999667413014) (lf 8523604031) (lf 8523604031))) (node (node (lf 18143888236565) (lf 9060728952) (lf 18143888236565) (lf 18143888236565)) (node (lf 864792845495992472) (lf 105561169920064) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 53332287348809) (lf 6272559592575707807752) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244321) (lf 936849882931986464) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506477) (lf 7453277329477995986980) (lf 77978150488493595035746308)) (node (lf 1302559) (lf 7822230218754297856024) (lf 1302559) (lf 1302559)) (node (lf 12953559197) (lf 963875881829974080) (lf 12953559197) (lf 12953559197)) (node (lf 52232909905947) (lf 891787497707929608) (lf 52232909905947) (lf 52232909905947))) (node (node (lf 1663115) (lf 3277145) (lf 936849883469054008) (lf 1663115)) (node (lf 819750800901554310) (lf 810733703289798684) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1630279) (lf 963886876946251860) (lf 1630279) (lf 1630279)) (node (lf 15101313232) (lf 675616915825278988) (lf 15101313232) (lf 15101313232))) (node (node (lf 14027202705) (lf 963853892201398296) (lf 14027202705) (lf 14027202705)) (node (lf 4228243495) (lf 1008900881376870444) (lf 4228243495) (lf 4228243495)) (node (lf 112713566560397) (lf 1103464381473275916) (lf 112713566560397) (lf 112713566560397)) (node (lf 974947) (lf 7231799298206673846292) (lf 974947) (lf 974947))) (node (node (lf 18143619768341) (lf 1053954470104891403) (lf 18143619768341) (lf 18143619768341)) (node (lf 31339772698647) (lf 98964503199796) (lf 31339772698647) (lf 31339772698647)) (node (lf 14698602707) (lf 134701986283568) (lf 14698602707) (lf 14698602707)) (node (lf 3350935) (lf 7674728322658879438870) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3244351) (lf 7010591501604692099110) (lf 1089541)) (node (lf 14966841503) (lf 8265006119719660945432) (lf 14966841503) (lf 14966841503)) (node (lf 1581121) (lf 1053947874377547840) (lf 1581121) (lf 1581121)) (node (lf 990912328639266970) (lf 7231916385199915925512) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 112711552966797) (lf 3506533) (lf 1071965570348023878) (lf 112711552966797)) (node (lf 1351817) (lf 8265096193911231774748) (lf 1351817) (lf 1351817)) (node (lf 963883583311200390) (lf 1008923970986836054) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 61029808136231) (lf 6272631652368769122316) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1220629) (lf 85769960259595) (lf 1220629) (lf 1220629)) (node (lf 11215908654132681342992) (lf 8043600170231632674868) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5436465227) (lf 1103478675661520916) (lf 5436465227) (lf 5436465227)) (node (lf 1728691) (lf 1071938082556870676) (lf 1728691) (lf 1728691))) (node (node (lf 31338296188937) (lf 117656200593419) (lf 31338296188937) (lf 31338296188937)) (node (lf 135801968320663) (lf 8265060179407863906358) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269653364884) (lf 134703328460868) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3211535) (lf 7231889373497756303386) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221601413) (lf 3342663) (lf 999890383050309670) (lf 13221601413)) (node (lf 11208532131) (lf 8265096191712208519192) (lf 11208532131) (lf 11208532131)) (node (lf 5033730115) (lf 119854821228616) (lf 5033730115) (lf 5033730115)) (node (lf 69825498701911) (lf 7453376393276635529224) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 647215) (lf 3359091) (lf 647215) (lf 647215)) (node (lf 11745452195) (lf 85770363666460) (lf 11745452195) (lf 11745452195)) (node (lf 58829979623499) (lf 123153356193888) (lf 58829979623499) (lf 58829979623499)) (node (lf 1071986469458493610) (lf 7453250294686092181516) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 99516071190661) (lf 981883680853491723) (lf 99516071190661) (lf 99516071190661)) (node (lf 1581233) (lf 864790092957876276) (lf 1581233) (lf 1581233)) (node (lf 16040714443) (lf 134701314785312) (lf 16040714443) (lf 16040714443)) (node (lf 8121147481) (lf 8781478922788425629716) (lf 8121147481) (lf 8121147481))) (node (node (lf 10404098780955983101962) (lf 123154363039840) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 66524279119897) (lf 100063612026934) (lf 66524279119897) (lf 66524279119897)) (node (lf 122609976533143) (lf 630578716770140168) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162395) (lf 909817289648668704) (lf 3162395) (lf 3162395)))) (node (node (node (lf 79791760533807327459983364) (lf 3244369) (lf 7674737344151785357360) (lf 79791760533807327459983364)) (node (lf 99517413499043) (lf 83570937593880) (lf 99517413499043) (lf 99517413499043)) (node (lf 55531042021443) (lf 963882478497087564) (lf 55531042021443) (lf 55531042021443)) (node (lf 1008928926708908190) (lf 6493920523659648335884) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1187857) (lf 3359103) (lf 1187857) (lf 1187857)) (node (lf 97318390243469) (lf 918828887084433452) (lf 97318390243469) (lf 97318390243469)) (node (lf 8634058124478226456714) (lf 1103464381204840456) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 13503584176538449985582) (lf 7305793435686459179020) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 84022336846697872777953286) (lf 105562445381696) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 31339638464533) (lf 8634031088580233429044) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101206733) (lf 1103503965503078436) (lf 15101206733) (lf 15101206733)) (node (lf 1040481) (lf 82469277925398) (lf 1040481) (lf 1040481))) (node (node (lf 1279039888305635348) (lf 7084252369413516525592) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12684976283) (lf 8043699256020504772672) (lf 12684976283) (lf 12684976283)) (node (lf 48934106505241) (lf 7674512142180183867400) (lf 48934106505241) (lf 48934106505241)) (node (lf 3195173) (lf 891820483057057824) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155653) (lf 3260711) (lf 108857557303328) (lf 155653)) (node (lf 121506572230805) (lf 702645112806801432) (lf 121506572230805) (lf 121506572230805)) (node (lf 104466222563498) (lf 918839885556187200) (lf 104466222563498) (lf 104466222563498)) (node (lf 66526426865737) (lf 6789077433839769534472) (lf 66526426865737) (lf 66526426865737))) (node (node (lf 10268778629) (lf 3391829) (lf 1071953475720118320) (lf 10268778629)) (node (lf 810742502000967812) (lf 7084324429206577840156) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926090784102505085681668) (lf 1008918475173527628) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510338137) (lf 7453151215494289850380) (lf 6510338137) (lf 6510338137))) (node (node (lf 2214731785) (lf 100064618266635) (lf 2214731785) (lf 2214731785)) (node (lf 8707709976289488486540) (lf 8265060173910305767468) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388921869) (lf 1103478674856214536) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958125) (lf 7453376395475658784780) (lf 1958125) (lf 1958125))) (node (node (lf 100615985504407) (lf 116553870278663) (lf 100615985504407) (lf 100615985504407)) (node (lf 1387139475112755220) (lf 981883683269722164) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1728595) (lf 1103489671985922086) (lf 1728595) (lf 1728595)) (node (lf 1729451534196670528) (lf 7305658333195195957270) (lf 1729451534196670528) (lf 1729451534196670528)))) (node (node (node (lf 1597573) (lf 3260721) (lf 7674728330355460833316) (lf 1597573)) (node (lf 2080595991) (lf 7084369463003828371480) (lf 2080595991) (lf 2080595991)) (node (lf 69823350956087) (lf 1008911876493148224) (lf 69823350956087) (lf 69823350956087)) (node (lf 1558295504352788506) (lf 6493992579054663139336) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 81000833945388945089052676) (lf 3539291) (lf 7674737351848366751806) (lf 81000833945388945089052676)) (node (lf 12416589991) (lf 864776897207730204) (lf 12416589991) (lf 12416589991)) (node (lf 56630687948871) (lf 1008922872817385556) (lf 56630687948871) (lf 56630687948871)) (node (lf 6778806339) (lf 7305604284502109274124) (lf 6778806339) (lf 6778806339))) (node (node (lf 1812127763) (lf 83571944243224) (lf 1812127763) (lf 1812127763)) (node (lf 12819243183) (lf 94566456524844) (lf 12819243183) (lf 12819243183)) (node (lf 114912724033677) (lf 1103489670241091596) (lf 114912724033677) (lf 114912724033677)) (node (lf 679987) (lf 6125012668180596998164) (lf 679987) (lf 679987))) (node (node (lf 31338296188951) (lf 1008922871206674443) (lf 31338296188951) (lf 31338296188951)) (node (lf 101717107957911) (lf 8043645207327418089526) (lf 101717107957911) (lf 101717107957911)) (node (lf 8043744303020015894674) (lf 1103490772705525816) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3227913) (lf 8191246163922941165590) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1409392645) (lf 3457347) (lf 828753596807315494) (lf 1409392645)) (node (lf 87045020344130017658339344) (lf 864774699795087384) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 4362543137) (lf 112158642372680) (lf 4362543137) (lf 4362543137)) (node (lf 14832853149) (lf 7674674271766769500168) (lf 14832853149) (lf 14832853149))) (node (node (lf 7527046286980775231620) (lf 3359083) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 828759099600830600) (lf 963856090218020892) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535120453641) (lf 117655798071382) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076604459) (lf 738667310608580620) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 46732801187861) (lf 954857684640038923) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751783085) (lf 819754096684089396) (lf 106114751783085) (lf 106114751783085)) (node (lf 6375989323) (lf 1103492969312894996) (lf 6375989323) (lf 6375989323)) (node (lf 8121147495) (lf 6789149498030877360148) (lf 8121147495) (lf 8121147495))) (node (node (lf 84122774184073) (lf 119854821228555) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651826838) (lf 954863185017077814) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232775721031) (lf 134703462678598) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178773) (lf 7305739400187512029210) (lf 3178773) (lf 3178773)))) (node (node (node (lf 73735) (lf 3195211) (lf 7453367404769078444074) (lf 73735)) (node (lf 12013854883) (lf 8043744270026546003992) (lf 12013854883) (lf 12013854883)) (node (lf 14161584323) (lf 128649974808648) (lf 14161584323) (lf 14161584323)) (node (lf 105785658223678075989245982) (lf 909801897425715208) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 1433745) (lf 3539315) (lf 1433745) (lf 1433745)) (node (lf 26941055131685) (lf 810742498980167724) (lf 26941055131685) (lf 26941055131685)) (node (lf 99740291233317385788735498) (lf 1053965466563592288) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726061) (lf 7305703363693911605260) (lf 15906726061) (lf 15906726061))) (node (node (lf 117110136348821) (lf 98965375615028) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282405043) (lf 98962757976116) (lf 12282405043) (lf 12282405043)) (node (lf 53331750412361) (lf 134704133701664) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007261) (lf 8781532965983954173972) (lf 2007261) (lf 2007261))) (node (node (lf 10537361555) (lf 9329115236) (lf 10537361555) (lf 10537361555)) (node (lf 12953526455) (lf 918839882200711232) (lf 12953526455) (lf 12953526455)) (node (lf 1108007568553951382) (lf 7231754255613330292744) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3375389) (lf 91265370996768) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 548871) (lf 3195179) (lf 8191102056431446442020) (lf 548871)) (node (lf 121506572181645) (lf 7822194189957278826520) (lf 121506572181645) (lf 121506572181645)) (node (lf 104465551409306) (lf 8634031095177303195712) (lf 104465551409306) (lf 104465551409306)) (node (lf 53332287234073) (lf 675614716802023432) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 106507) (lf 3539285) (lf 7674728341350577111096) (lf 106507)) (node (lf 10846928735012479320070) (lf 7084360458003596869660) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 117111747289221) (lf 112158239932492) (lf 117111747289221) (lf 117111747289221)) (node (lf 6510338081) (lf 8781316788803793485836) (lf 6510338081) (lf 6510338081))) (node (node (lf 5436088337) (lf 123154362793995) (lf 5436088337) (lf 5436088337)) (node (lf 3288719403) (lf 8265096202707324796972) (lf 3288719403) (lf 3288719403)) (node (lf 1495239061920104460) (lf 1103490769484300296) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1958065) (lf 8191264172823892541452) (lf 1958065) (lf 1958065))) (node (node (lf 118209782210711) (lf 123151745351691) (lf 118209782210711) (lf 118209782210711)) (node (lf 9002857885867424759956) (lf 98962892423220) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6107619411) (lf 1103483075184492586) (lf 6107619411) (lf 6107619411)) (node (lf 3219847) (lf 7305739397988488773654) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1204363) (lf 3391797) (lf 891802892078989348) (lf 1204363)) (node (lf 6375596055) (lf 7896026202248525037592) (lf 6375596055) (lf 6375596055)) (node (lf 96114251527134608588390430) (lf 105559962189888) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 122610245066955) (lf 6789149491433807593480) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 95117487743109) (lf 3318163) (lf 8191246189211708604484) (lf 95117487743109)) (node (lf 1515687) (lf 954848888547246108) (lf 1515687) (lf 1515687)) (node (lf 98531217821735768226848774) (lf 116556286443604) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15772442819) (lf 765688905285763084) (lf 15772442819) (lf 15772442819))) (node (node (lf 14161191059) (lf 83571944439832) (lf 14161191059) (lf 14161191059)) (node (lf 16040452267) (lf 1053936879261270060) (lf 16040452267) (lf 16040452267)) (node (lf 8707854109071898132676) (lf 1103503963892465676) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007251) (lf 7305604288900155785236) (lf 2007251) (lf 2007251))) (node (node (lf 48932092846103) (lf 116556286296075) (lf 48932092846103) (lf 48932092846103)) (node (lf 135802102669463) (lf 864791192066850870) (lf 135802102669463) (lf 135802102669463)) (node (lf 1531272257522516036) (lf 1103489673596534846) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3178765) (lf 765696601867157530) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630814725) (lf 3260741) (lf 7305793449980110340134) (lf 4630814725)) (node (lf 87046201075363972785569808) (lf 1008889885857742872) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 869299194305118384) (lf 116556286296136) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 14832804045) (lf 855758701897170952) (lf 14832804045) (lf 14832804045))) (node (node (lf 647185) (lf 3506539) (lf 647185) (lf 647185)) (node (lf 10994736874783114616842) (lf 1008892086491807772) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 48933166948361) (lf 1008926171352268890) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407546245323) (lf 6789149493632830849036) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 99516071190675) (lf 94566053412875) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953460909) (lf 7896071253637961613364) (lf 12953460909) (lf 12953460909)) (node (lf 7449862223) (lf 1103512760522489876) (lf 7449862223) (lf 7449862223)) (node (lf 8523800663) (lf 6494019607249497178132) (lf 8523800663) (lf 8523800663))) (node (node (lf 828746454143238280) (lf 123152013983755) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 31339772813337) (lf 981884782378696758) (lf 31339772813337) (lf 31339772813337)) (node (lf 103367511432038939215151174) (lf 1103512764146368586) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162391) (lf 7674737332057157451802) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1122439) (lf 3375437) (lf 909820589123387434) (lf 1122439)) (node (lf 8338730055520019054755) (lf 963853891194765336) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235342531) (lf 8456552520) (lf 15235342531) (lf 15235342531)) (node (lf 123710025162959) (lf 1071931485487562760) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 1302663) (lf 3449251) (lf 1302663) (lf 1302663)) (node (lf 1351106279510458404) (lf 819749698637578284) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 129207314784459) (lf 128651317035108) (lf 129207314784459) (lf 129207314784459)) (node (lf 1957999) (lf 7305739392490930634764) (lf 1957999) (lf 1957999))) (node (node (lf 7822230220957885309074) (lf 105557948628999) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1499315) (lf 918833286741590068) (lf 1499315) (lf 1499315)) (node (lf 101553310987325458780586000) (lf 1103478676735262756) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1810621) (lf 7674755343157132083220) (lf 1810621) (lf 1810621))) (node (node (lf 14698111123) (lf 8456552459) (lf 14698111123) (lf 14698111123)) (node (lf 106115288703129) (lf 105559827742784) (lf 106115288703129) (lf 106115288703129)) (node (lf 48934106603593) (lf 630578720528236552) (lf 48934106603593) (lf 48934106603593)) (node (lf 3522845) (lf 891809487940616224) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 286739) (lf 3375405) (lf 765702102512386084) (lf 286739)) (node (lf 990895282651873420) (lf 7084360455804573614104) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548445) (lf 963875880085143616) (lf 1548445) (lf 1548445)) (node (lf 103972048137830297584074776) (lf 7305604282303086018568) (lf 103972048137830297584074776) (lf 103972048137830297584074776))) (node (node (lf 1155211) (lf 3178841) (lf 891813887195267128) (lf 1155211)) (node (lf 88859811120685952352403462) (lf 810733701544968220) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 116561454579844) (lf 112158642733132) (lf 116561454579844) (lf 116561454579844)) (node (lf 123709958095056) (lf 7305586270103599759372) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 14026940557) (lf 810731504870522904) (lf 14026940557) (lf 14026940557)) (node (lf 3154468903) (lf 981879284820557868) (lf 3154468903) (lf 3154468903)) (node (lf 121510062301387) (lf 1103503963624030216) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906513073) (lf 6124994653782087483412) (lf 15906513073) (lf 15906513073))) (node (node (lf 7896026205551489900678) (lf 9060728904) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1499191) (lf 98964503052340) (lf 1499191) (lf 1499191)) (node (lf 14698586323) (lf 1103490772168654896) (lf 14698586323) (lf 14698586323)) (node (lf 3285391) (lf 855766398478565398) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597587) (lf 3522869) (lf 6789194543922755797030) (lf 1597587)) (node (lf 14966579355) (lf 864774696171208728) (lf 14966579355) (lf 14966579355)) (node (lf 12819292335) (lf 105561170165824) (lf 12819292335) (lf 12819292335)) (node (lf 999920078253867210) (lf 6494019600652427411464) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 112711552868493) (lf 3391845) (lf 936857580050448454) (lf 112711552868493)) (node (lf 1450149) (lf 918820093944234012) (lf 1450149) (lf 1450149)) (node (lf 113263053914246) (lf 981902373222563926) (lf 113263053914246) (lf 113263053914246)) (node (lf 195719848542244) (lf 909804095509102604) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 12013756563) (lf 1008892087498440732) (lf 12013756563) (lf 12013756563)) (node (lf 8781505959783715651750) (lf 7527091336166825705524) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854107422429315212) (lf 1103472078591655956) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023603) (lf 891794094777696276) (lf 2023603) (lf 2023603))) (node (node (lf 31337759285257) (lf 117656804704342) (lf 31337759285257) (lf 31337759285257)) (node (lf 105015642742935) (lf 1008906378532159542) (lf 105015642742935) (lf 105015642742935)) (node (lf 117112149942421) (lf 1103490773510832196) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293453) (lf 7305658335394219212826) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221568645) (lf 3227975) (lf 891803991590617126) (lf 13221568645)) (node (lf 2886000675) (lf 7822338305145354944536) (lf 2886000675) (lf 2886000675)) (node (lf 106115490054320) (lf 117655797940296) (lf 106115490054320) (lf 106115490054320)) (node (lf 1826911) (lf 882780299661443080) (lf 1826911) (lf 1826911))) (node (node (lf 385031) (lf 3309935) (lf 385031) (lf 385031)) (node (lf 11611234467) (lf 85769960865820) (lf 11611234467) (lf 11611234467)) (node (lf 1663051) (lf 119854821326938) (lf 1663051) (lf 1663051)) (node (lf 131407411765419) (lf 6789167508031340363788) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 117110136283283) (lf 918833285130780683) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953460909) (lf 864790091347263540) (lf 12953460909) (lf 12953460909)) (node (lf 16040730831) (lf 134700241453078) (lf 16040730831) (lf 16040730831)) (node (lf 7986667575) (lf 7453277320681902964756) (lf 7986667575) (lf 7986667575))) (node (node (lf 101165338640520) (lf 123154362990688) (lf 101165338640520) (lf 101165338640520)) (node (lf 66524279136281) (lf 1008906380545622070) (lf 66524279136281) (lf 66524279136281)) (node (lf 122609976631495) (lf 5460866824533992112136) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293463) (lf 765702099425329184) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1122313) (lf 3539277) (lf 7305793455477668479024) (lf 1122313)) (node (lf 10773348927598900822020) (lf 981868290106933272) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1613893) (lf 8265096220299510841420) (lf 1613893) (lf 1613893)) (node (lf 1008928926708973774) (lf 6051198665889813790732) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 1695903) (lf 3187075) (lf 1695903) (lf 1695903)) (node (lf 97318390292621) (lf 8043645201829859950636) (lf 97318390292621) (lf 97318390292621)) (node (lf 129207314768067) (lf 128651317149802) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826438324271) (lf 7231979437793722482700) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1237015) (lf 105559827677195) (lf 1237015) (lf 1237015)) (node (lf 1466515) (lf 7896161325630509187124) (lf 1466515) (lf 1466515)) (node (lf 123709085573325) (lf 1103492970386636836) (lf 123709085573325) (lf 123709085573325)) (node (lf 69826438225983) (lf 738672804677025814) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 18143888236557) (lf 8456699915) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819341483) (lf 105561572573248) (lf 12819341483) (lf 12819341483)) (node (lf 66526963769431) (lf 6789068426640514777096) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277089) (lf 101160975794208) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1106053) (lf 3522861) (lf 7674638258362913259556) (lf 1106053)) (node (lf 2214846491) (lf 7896017195049270280216) (lf 2214846491) (lf 2214846491)) (node (lf 12685058221) (lf 8634058116775067467840) (lf 12685058221) (lf 12685058221)) (node (lf 52232909840411) (lf 909801896485847048) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 1155085) (lf 3359067) (lf 999900278654959672) (lf 1155085)) (node (lf 11879637157) (lf 819740902544556060) (lf 11879637157) (lf 11879637157)) (node (lf 47833655337027) (lf 981901275053113428) (lf 47833655337027) (lf 47833655337027)) (node (lf 15101296848) (lf 6051225687487578062860) (lf 15101296848) (lf 15101296848))) (node (node (lf 936845489248239752) (lf 981868290710913048) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 7449468967) (lf 8634085127377715462188) (lf 7449468967) (lf 7449468967)) (node (lf 121509793849485) (lf 1103473177566429196) (lf 121509793849485) (lf 121509793849485)) (node (lf 974931) (lf 7305586274501646270484) (lf 974931) (lf 974931))) (node (node (lf 13745439023113) (lf 112158239719435) (lf 13745439023113) (lf 13745439023113)) (node (lf 30239992635415) (lf 864791188845625398) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430134467) (lf 1103503966308384816) (lf 14430134467) (lf 14430134467)) (node (lf 3514795) (lf 882787996242837526) (lf 3514795) (lf 3514795)))) (node (node (node (lf 872488965) (lf 3277119) (lf 7231952430489609371686) (lf 872488965)) (node (lf 35736342749213) (lf 864774698050256920) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738356228145) (lf 105561572966464) (lf 35738356228145) (lf 35738356228145)) (node (lf 999919527894007962) (lf 7305703361494888349704) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 6346382602072256233604) (lf 3539301) (lf 999910174259609674) (lf 6346382602072256233604)) (node (lf 12416589961) (lf 954848889621086236) (lf 12416589961) (lf 12416589961)) (node (lf 44535120453701) (lf 1008923972329013334) (lf 44535120453701) (lf 44535120453701)) (node (lf 13208400242012121219142) (lf 7231862344203410636812) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 46732801122323) (lf 85771236081692) (lf 46732801122323) (lf 46732801122323)) (node (lf 1369121227842879504) (lf 8264961099116549947444) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 5436465223) (lf 1103483073708097556) (lf 5436465223) (lf 5436465223)) (node (lf 1108019663920054450) (lf 7231862348601457147924) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 48930482233353) (lf 1008926169741606923) (lf 48930482233353) (lf 48930482233353)) (node (lf 7010591510958326464662) (lf 918834387595395126) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098995421161226388) (lf 1103503967650562116) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3244303) (lf 7305676349792728727578) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074183301) (lf 3408201) (lf 1071947978161979430) (lf 11074183301)) (node (lf 11476967587) (lf 954846690597830680) (lf 11476967587) (lf 11476967587)) (node (lf 5033746499) (lf 119855223881800) (lf 5033746499) (lf 5033746499)) (node (lf 69825364451415) (lf 7674737322161552801800) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 81605370723245044590002182) (lf 3391859) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15772016811) (lf 7527082324569524437036) (lf 15772016811) (lf 15772016811)) (node (lf 58829174300739) (lf 123153758847072) (lf 58829174300739) (lf 58829174300739)) (node (lf 1062978719843958954) (lf 7674611223571009454092) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 117108257235077) (lf 98962757812235) (lf 117108257235077) (lf 117108257235077)) (node (lf 1450129) (lf 918833285130944564) (lf 1450129) (lf 1450129)) (node (lf 14966972615) (lf 134702522892320) (lf 14966972615) (lf 14966972615)) (node (lf 8121147449) (lf 7305793440084505690132) (lf 8121147449) (lf 8121147449))) (node (node (lf 85232590831888008332066826) (lf 123154631475296) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 66524816023577) (lf 100064014680118) (lf 66524816023577) (lf 66524816023577)) (node (lf 135804653068439) (lf 6051162634893771505672) (lf 135804653068439) (lf 135804653068439)) (node (lf 3195163) (lf 90165859352608) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9740205138888510980100) (lf 3260753) (lf 891809489148756016) (lf 9740205138888510980100)) (node (lf 12148121765) (lf 83571340247064) (lf 12148121765) (lf 12148121765)) (node (lf 46734412161093) (lf 981896877006602316) (lf 46734412161093) (lf 46734412161093)) (node (lf 1008928926440472734) (lf 6789068428839538032652) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 1140957193) (lf 3383707) (lf 1140957193) (lf 1140957193)) (node (lf 130304007577741) (lf 954857684640268332) (lf 130304007577741) (lf 130304007577741)) (node (lf 8634058123378647646346) (lf 1103466580228128776) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 110621361574202983892762670) (lf 7674728317161321299980) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 84023517438318590189256710) (lf 105562176995392) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1387139475112869924) (lf 954862085102796852) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 123709085556881) (lf 1103512761596231716) (lf 123709085556881) (lf 123709085556881)) (node (lf 1040449) (lf 6493992586751244533782) (lf 1040449) (lf 1040449))) (node (node (lf 1279038238836817932) (lf 702645109585575960) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819259563) (lf 8265060184905422045248) (lf 12819259563) (lf 12819259563)) (node (lf 66526426882073) (lf 666607517547266056) (lf 66526426882073) (lf 66526426882073)) (node (lf 3227941) (lf 936856480001851424) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 286725) (lf 3309863) (lf 114355115524128) (lf 286725)) (node (lf 103914386186381) (lf 702645113209454616) (lf 103914386186381) (lf 103914386186381)) (node (lf 104466222563482) (lf 7896161332227578953792) (lf 104466222563482) (lf 104466222563482)) (node (lf 48933972287513) (lf 7231799291609604079624) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 10268844169) (lf 3424597) (lf 855785090176237624) (lf 10268844169)) (node (lf 30239724199971) (lf 774704904660156444) (lf 30239724199971) (lf 30239724199971)) (node (lf 97926681079912863791333380) (lf 1053954470105088076) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332690018337) (lf 7674512144379207122956) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 3288473609) (lf 9060286475) (lf 3288473609) (lf 3288473609)) (node (lf 8707709974640019669132) (lf 918828888829296684) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 42336231399437) (lf 1103483072902791176) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040960209) (lf 7674737324360576057356) (lf 16040960209) (lf 16040960209))) (node (node (lf 118208171548823) (lf 117656804573256) (lf 118208171548823) (lf 118208171548823)) (node (lf 103916265447573) (lf 8634085131775761973300) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839167571) (lf 1103490771497566246) (lf 5839167571) (lf 5839167571)) (node (lf 3162371) (lf 747680007421476886) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204359) (lf 3309873) (lf 882795692824231972) (lf 1204359)) (node (lf 4228112411) (lf 819738699897421848) (lf 4228112411) (lf 4228112411)) (node (lf 69823350956079) (lf 8634085138372831739968) (lf 69823350956079) (lf 69823350956079)) (node (lf 122610379350219) (lf 7305649318299359805448) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 81000834017446539126980612) (lf 3162463) (lf 891817185730150462) (lf 81000834017446539126980612)) (node (lf 11879637129) (lf 8633941003393546321948) (lf 11879637129) (lf 11879637129)) (node (lf 98530627489893313900199942) (lf 1008922873220038740) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6778806307) (lf 7453178237092054122508) (lf 6778806307) (lf 6778806307))) (node (node (lf 10134659219) (lf 83570936971271) (lf 10134659219) (lf 10134659219)) (node (lf 16040468655) (lf 94566053888044) (lf 16040468655) (lf 16040468655)) (node (lf 121510062301325) (lf 1103490769752735756) (lf 121510062301325) (lf 121510062301325)) (node (lf 1666396739890462770) (lf 6272586620770541846548) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 48930482233367) (lf 116554944118795) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015777091751) (lf 8265006136212335362102) (lf 105015777091751) (lf 105015777091751)) (node (lf 1744981) (lf 1103496270263746616) (lf 1744981) (lf 1744981)) (node (lf 3260681) (lf 7674755344256643710998) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483134469) (lf 3178821) (lf 8191183122324250886182) (lf 2483134469)) (node (lf 87046200935750735069642768) (lf 918817891968155672) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4362477601) (lf 963886874261880904) (lf 4362477601) (lf 4362477601)) (node (lf 15101305045) (lf 828737104132898824) (lf 15101305045) (lf 15101305045))) (node (node (lf 139275) (lf 3391851) (lf 139275) (lf 139275)) (node (lf 1400875) (lf 981870488727535644) (lf 1400875) (lf 1400875)) (node (lf 48933166964745) (lf 1053959968602800214) (lf 48933166964745) (lf 48933166964745)) (node (lf 1630363545429098570) (lf 8191093036038052151308) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 46732801122309) (lf 1008900880973791243) (lf 46732801122309) (lf 46732801122309)) (node (lf 11879702701) (lf 864790089333997620) (lf 11879702701) (lf 11879702701)) (node (lf 7449731147) (lf 1103496267847827476) (lf 7449731147) (lf 7449731147)) (node (lf 8121147479) (lf 7231871355800711905300) (lf 8121147479) (lf 8121147479))) (node (node (lf 101715094462613) (lf 119855223881735) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653868811560468630) (lf 8265105215404137693238) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232775720983) (lf 1103503967784779846) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195157) (lf 7305793443383040573466) (lf 3195157) (lf 3195157)))) (node (node (node (lf 188423) (lf 3244363) (lf 7674737340853250474026) (lf 188423)) (node (lf 15235080355) (lf 8265105198911463276568) (lf 15235080355) (lf 15235080355)) (node (lf 15235326147) (lf 8053882952) (lf 15235326147) (lf 15235326147)) (node (lf 123710025195735) (lf 936823495189987336) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 1695889) (lf 3252619) (lf 1695889) (lf 1695889)) (node (lf 26941055131661) (lf 810742499382820908) (lf 26941055131661) (lf 26941055131661)) (node (lf 120410416455883) (lf 123153759010912) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941709) (lf 7453277316283856453644) (lf 1941709) (lf 1941709))) (node (node (lf 117110136283269) (lf 98965107228724) (lf 117110136283269) (lf 117110136283269)) (node (lf 1482931) (lf 98964100153396) (lf 1482931) (lf 1482931)) (node (lf 53331750395977) (lf 16442392608) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007229) (lf 7674737328758622568468) (lf 2007229) (lf 2007229))) (node (node (lf 120407060603027) (lf 8456536075) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115288719513) (lf 954868679756546112) (lf 106115288719513) (lf 106115288719513)) (node (lf 1108003719927611542) (lf 7305541231908302716936) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3440925) (lf 891806189405683744) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 155659) (lf 3244331) (lf 7305676355290286866468) (lf 155659)) (node (lf 846763051944411276) (lf 7895981166252251250712) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1581245) (lf 954868682172563520) (lf 1581245) (lf 1581245)) (node (lf 66526963769369) (lf 8191029983444245594120) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 221195) (lf 3359063) (lf 882806687940509752) (lf 221195)) (node (lf 10847144907794593103878) (lf 810733699665920028) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 116561924366530) (lf 112158642585676) (lf 116561924366530) (lf 116561924366530)) (node (lf 53332287299617) (lf 6051207673089068548108) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 5436219409) (lf 702645113813434392) (lf 5436219409) (lf 5436219409)) (node (lf 3288719399) (lf 954857687056285740) (lf 3288719399) (lf 3288719399)) (node (lf 1495237412451287052) (lf 1103492968507588616) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16040730801) (lf 8781559983183671934988) (lf 16040730801) (lf 16040730801))) (node (node (lf 6715326495144419672198) (lf 6711476235) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9002839869819446395028) (lf 98964100382772) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839151171) (lf 1103489672254357546) (lf 5839151171) (lf 5839151171)) (node (lf 3227907) (lf 7674674279463350894614) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335435) (lf 3424565) (lf 936838888352776228) (lf 1335435)) (node (lf 6375858207) (lf 819738701776470040) (lf 6375858207) (lf 6375858207)) (node (lf 12953575607) (lf 1053947873035321408) (lf 12953575607) (lf 12953575607)) (node (lf 122610245066907) (lf 7231871349203642138632) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 112709673787525) (lf 3342687) (lf 936856480538820676) (lf 112709673787525)) (node (lf 1368201) (lf 85768618442780) (lf 1368201) (lf 1368201)) (node (lf 98531217821735768159698950) (lf 1053958869091172436) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772442787) (lf 828739301008474124) (lf 15772442787) (lf 15772442787))) (node (node (lf 10403111059) (lf 810733703893778460) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 94566456688684) (lf 12819226791) (lf 12819226791)) (node (lf 8117504253868195217548) (lf 1103512759985618956) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007219) (lf 747678904554356756) (lf 2007219) (lf 2007219))) (node (node (lf 18143619751945) (lf 116557561659476) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015642841255) (lf 864791192469504054) (lf 105015642841255) (lf 105015642841255)) (node (lf 1531272257522515988) (lf 1103490773108179006) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3195149) (lf 828746997589868570) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9463472261) (lf 3342661) (lf 882796792335859750) (lf 9463472261)) (node (lf 1335331) (lf 83569595187224) (lf 1335331) (lf 1335331)) (node (lf 106115624304824) (lf 116556688949320) (lf 106115624304824) (lf 106115624304824)) (node (lf 14832803997) (lf 7305793433487435923464) (lf 14832803997) (lf 14832803997))) (node (node (lf 253963) (lf 3539307) (lf 253963) (lf 253963)) (node (lf 10994736874783047434250) (lf 1008892086894460956) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 48933703852041) (lf 1008926171754922074) (lf 48933703852041) (lf 48933703852041)) (node (lf 130307900137643) (lf 7231871351402665394188) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 117108257235091) (lf 94567329103916) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879686289) (lf 8043645206227906461748) (lf 11879686289) (lf 11879686289)) (node (lf 14027448523) (lf 1103483073842315286) (lf 14027448523) (lf 14027448523)) (node (lf 8523800631) (lf 7231889370199221420052) (lf 8523800631) (lf 8523800631))) (node (node (lf 84122707067016) (lf 123154362843232) (lf 84122707067016) (lf 84122707067016)) (node (lf 66524279136309) (lf 981884782781349942) (lf 66524279136309) (lf 66524279136309)) (node (lf 103367511432038939215151126) (lf 134704133767248) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211543) (lf 891797394520850458) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1237127) (lf 3440973) (lf 8191264189316566958122) (lf 1237127)) (node (lf 1351717) (lf 963853891597418520) (lf 1351717) (lf 1351717)) (node (lf 14161633475) (lf 128650914381896) (lf 14161633475) (lf 14161633475)) (node (lf 123710025162911) (lf 5534689831825006821388) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 1433735) (lf 3473785) (lf 1433735) (lf 1433735)) (node (lf 1351104630041640972) (lf 7527136367765052981292) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 120410416439491) (lf 8456700004) (lf 120410416439491) (lf 120410416439491)) (node (lf 69826438324327) (lf 7453313345080875483148) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7822230218758660702340) (lf 1008911878707740736) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12282388643) (lf 918833286875807796) (lf 12282388643) (lf 12282388643)) (node (lf 12396576851988690042896) (lf 1103483074781839396) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 134156258083004) (lf 8781559987581718446100) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 8043492070650799079562) (lf 128651921129578) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12416622745) (lf 105559961960512) (lf 12416622745) (lf 12416622745)) (node (lf 66526426882133) (lf 5534689829625983565832) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178785) (lf 96762929217568) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 548883) (lf 3440941) (lf 8191120070829955956772) (lf 548883)) (node (lf 8117414155484147122316) (lf 810731500642664472) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559221) (lf 8634040102376557953088) (lf 12953559221) (lf 12953559221)) (node (lf 103972048137830297449857048) (lf 828737101985218568) (lf 103972048137830297449857048) (lf 103972048137830297449857048))) (node (node (lf 1269899) (lf 3211609) (lf 7674755362948341383224) (lf 1269899)) (node (lf 12282290339) (lf 810733701679185948) (lf 12282290339) (lf 12282290339)) (node (lf 954875284410613892) (lf 8265105231896812109908) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15101313244) (lf 7453160222693544607756) (lf 15101313244) (lf 15101313244))) (node (node (lf 11879456905) (lf 83571943997464) (lf 11879456905) (lf 11879456905)) (node (lf 4228243499) (lf 981879285223211052) (lf 4228243499) (lf 4228243499)) (node (lf 114912724082829) (lf 1103512759717183496) (lf 114912724082829) (lf 114912724082829)) (node (lf 1712305) (lf 6272568606372032331796) (lf 1712305) (lf 1712305))) (node (node (lf 7896026205551422750854) (lf 1008918473160097799) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638441930791) (lf 1053941276905127988) (lf 34638441930791) (lf 34638441930791)) (node (lf 14295916739) (lf 1103492971191943216) (lf 14295916739) (lf 14295916739)) (node (lf 3318163) (lf 7305793441184017317910) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597603) (lf 3359031) (lf 7305703377987562766374) (lf 1597603)) (node (lf 12819095703) (lf 7527136356769936703512) (lf 12819095703) (lf 12819095703)) (node (lf 12819292319) (lf 105561572819008) (lf 12819292319) (lf 12819292319)) (node (lf 999920078253867162) (lf 7305676339897124077576) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 95118293049477) (lf 3424613) (lf 8191291226307494019142) (lf 95118293049477)) (node (lf 12416491657) (lf 918820094346887196) (lf 12416491657) (lf 12416491657)) (node (lf 117661100425350) (lf 981902374564741206) (lf 117661100425350) (lf 117661100425350)) (node (lf 1603336999258325028) (lf 76971719786508) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 14161240211) (lf 85770967482396) (lf 14161240211) (lf 14161240211)) (node (lf 1450033) (lf 7822239241346715402292) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898083468) (lf 1103473178103300116) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859795) (lf 909808493555613716) (lf 1859795) (lf 1859795))) (node (node (lf 48929945329673) (lf 1053959967663112203) (lf 48929945329673) (lf 48929945329673)) (node (lf 135802505322663) (lf 100063611781174) (lf 135802505322663) (lf 135802505322663)) (node (lf 121510330671253) (lf 1103492972534120516) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326221) (lf 7453232287984164061210) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10000375941) (lf 3260743) (lf 8781541983078813581350) (lf 10000375941)) (node (lf 3422871587) (lf 918817894920978456) (lf 3422871587) (lf 3422871587)) (node (lf 1597507) (lf 117656200593480) (lf 1597507) (lf 1597507)) (node (lf 53332690034775) (lf 8191237149027105013768) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 385055) (lf 3342703) (lf 385055) (lf 385055)) (node (lf 129204227498147) (lf 1053928082765594652) (lf 129204227498147) (lf 129204227498147)) (node (lf 50033081294923) (lf 1053962167626055770) (lf 50033081294923) (lf 50033081294923)) (node (lf 1071986469458690250) (lf 7231889365801174908940) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 99516339658901) (lf 954862086109429812) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879686289) (lf 8633941016587685855284) (lf 11879686289) (lf 11879686289)) (node (lf 13893198023) (lf 1103489671180615706) (lf 13893198023) (lf 13893198023)) (node (lf 16577650871) (lf 8781442893991406600212) (lf 16577650871) (lf 16577650871))) (node (node (lf 101165338624136) (lf 123153356161035) (lf 101165338624136) (lf 101165338624136)) (node (lf 35737953542169) (lf 100063612010550) (lf 35737953542169) (lf 35737953542169)) (node (lf 122609976631447) (lf 5534653800828964536328) (lf 122609976631447) (lf 122609976631447)) (node (lf 3326231) (lf 882795691481792544) (lf 3326231) (lf 3326231)))) (node (node (node (lf 40133852209157) (lf 3178833) (lf 882802289893998640) (lf 40133852209157)) (node (lf 11611185315) (lf 1008889887468552216) (lf 11611185315) (lf 11611185315)) (node (lf 46734143692867) (lf 954875279242330188) (lf 46734143692867) (lf 46734143692867)) (node (lf 8265145767599913156766) (lf 6124985642184786214924) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1695919) (lf 3219847) (lf 1695919) (lf 1695919)) (node (lf 95119232770189) (lf 864785694508711980) (lf 95119232770189) (lf 95119232770189)) (node (lf 8043708269824413548682) (lf 1103458883646619656) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826438291503) (lf 7305766414088694906892) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 47832447000599) (lf 105562176946240) (lf 47832447000599) (lf 47832447000599)) (node (lf 1482805) (lf 8265096207105371308084) (lf 1482805) (lf 1482805)) (node (lf 14027448525) (lf 1103496268921569316) (lf 14027448525) (lf 14027448525)) (node (lf 14093884494345342271550) (lf 828744798566613014) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 15944730714125) (lf 9329164408) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819341467) (lf 7822338327135587500096) (lf 12819341467) (lf 12819341467)) (node (lf 53332287348761) (lf 7231790284410349322248) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293473) (lf 891817184522125344) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 1138821) (lf 3178801) (lf 792723700276658212) (lf 1138821)) (node (lf 2214846487) (lf 810731502521712664) (lf 2214846487) (lf 2214846487)) (node (lf 12685058205) (lf 981890279936835648) (lf 12685058205) (lf 12685058205)) (node (lf 1558297154224275530) (lf 936823494652723208) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 42333143965709) (lf 3440987) (lf 1071957873766629432) (lf 42333143965709)) (node (lf 12416508069) (lf 864776895194464284) (lf 12416508069) (lf 12416508069)) (node (lf 47834058006599) (lf 981901275455766612) (lf 47834058006599) (lf 47834058006599)) (node (lf 1859683) (lf 6125012663782550487052) (lf 1859683) (lf 1859683))) (node (node (lf 1204243) (lf 1008889885857349639) (lf 1204243) (lf 1204243)) (node (lf 7449600047) (lf 1008900882584829996) (lf 7449600047) (lf 7449600047)) (node (lf 130305886871693) (lf 1103475376589717516) (lf 130305886871693) (lf 130305886871693)) (node (lf 974899) (lf 7453160227091591118868) (lf 974899) (lf 974899))) (node (node (lf 31337759301653) (lf 112159515148364) (lf 31337759301653) (lf 31337759301653)) (node (lf 34638307581975) (lf 7527136373262611120182) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430134419) (lf 1103512762401538096) (lf 14430134419) (lf 14430134419)) (node (lf 3383707) (lf 7453376400973216923670) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409359877) (lf 3309887) (lf 7305739406784581795878) (lf 1409359877)) (node (lf 53330676293663) (lf 864774698184474648) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738356228129) (lf 981896874993221704) (lf 35738356228129) (lf 35738356228129)) (node (lf 15101305051) (lf 792708307113869320) (lf 15101305051) (lf 15101305051))) (node (node (lf 7526974222789667537028) (lf 3359079) (lf 1071967769371279434) (lf 7526974222789667537028)) (node (lf 1515697) (lf 954848890963263516) (lf 1515697) (lf 1515697)) (node (lf 48933166964805) (lf 1008923972731666518) (lf 48933166964805) (lf 48933166964805)) (node (lf 13208400242012121219110) (lf 7305649320498383061004) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 29139004497941) (lf 864785690750451723) (lf 29139004497941) (lf 29139004497941)) (node (lf 11215908654132681342992) (lf 819754094939258932) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6376005711) (lf 1103486372243030036) (lf 6376005711) (lf 6376005711)) (node (lf 2007253) (lf 7453223277486374420500) (lf 2007253) (lf 2007253))) (node (node (lf 48932092911641) (lf 119853479051275) (lf 48932092911641) (lf 48932092911641)) (node (lf 9076653869361651925158) (lf 918834387998048310) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002017000365523092) (lf 1103512763743715396) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260687) (lf 7453250302382673575962) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13221666949) (lf 3457353) (lf 7305703380186586021930) (lf 13221666949)) (node (lf 12013838499) (lf 954846690732048408) (lf 12013838499) (lf 12013838499)) (node (lf 97322144410151951708749891) (lf 123152013983816) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 105784551419033653416149022) (lf 891787498916200456) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1187979) (lf 3424627) (lf 1187979) (lf 1187979)) (node (lf 15771984035) (lf 7822230229749414133804) (lf 15771984035) (lf 15771984035)) (node (lf 99739700883462732043010058) (lf 123153356210272) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1071985919098699946) (lf 765688908372852748) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 117110136316053) (lf 1053941275965161483) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953460881) (lf 954862082686779444) (lf 12953460881) (lf 12953460881)) (node (lf 16040714439) (lf 134703328296992) (lf 16040714439) (lf 16040714439)) (node (lf 8120901689) (lf 7453367392674450538516) (lf 8120901689) (lf 8120901689))) (node (node (lf 10404368998033136959498) (lf 128649974808587) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115288719541) (lf 1053942376416755766) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116066455) (lf 6272523563778688778248) (lf 135804116066455) (lf 135804116066455)) (node (lf 3244315) (lf 828753594659684384) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9740205143286557491204) (lf 3293521) (lf 909823887658270768) (lf 9740205143286557491204)) (node (lf 11611185285) (lf 83570937610264) (lf 11611185285) (lf 11611185285)) (node (lf 55530505183301) (lf 1008918473428697164) (lf 55530505183301) (lf 55530505183301)) (node (lf 1004422578034032798) (lf 7010429357724455305228) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 2214731789) (lf 3178881) (lf 2214731789) (lf 2214731789)) (node (lf 103915460010125) (lf 1008900880974020652) (lf 103915460010125) (lf 103915460010125)) (node (lf 8634058124478159274122) (lf 134699301470216) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943823) (lf 882782498684698636) (lf 16040943823) (lf 16040943823))) (node (node (lf 84023517546408279848181766) (lf 105561572507659) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1387139475112869908) (lf 954862085505450036) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14027432081) (lf 1103478676869480486) (lf 14027432081) (lf 14027432081)) (node (lf 991329) (lf 738672808166719510) (lf 991329) (lf 991329))) (node (node (lf 1279039888305586188) (lf 7822122132363240767512) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12819259547) (lf 918839883811356736) (lf 12819259547) (lf 12819259547)) (node (lf 53332287332425) (lf 675614713043927048) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162407) (lf 107758045659168) (lf 3162407) (lf 3162407)))))))
set_option maxRecDepth 524288 in
private def p39505 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46b2904c8510f411ee606e92090f7148be3ee8852a45b170c33f522b80e212e28edd1db0495480e22e9202a2f745ec06e5151862a4542914c11b2449489e429886591ee2192912c099064203e227dc09b09f5488e03280dd0f7223d43d0807d000e454a8bec35701f119963ba866490ab03748be817c8f7b03743dc87bd11ea239c3d0885500f60024253522186661c0a90dc0dd0f721ef447a88e70f42215490d84a689ff026c27f521f80e20c8c07c521d899615b2040c081235e092a90dc00900f948663408572953f110454f52178aa619fa90ac39f100d484e1968702a4230e7c8d6520f807a029a906c7a5101d46ae29d806508ba46aa905c0652357131425447ffa3561ffa904c8f510ee15ba3e1c7c301b9481e06e87b911ea1e8403e520580ca068c0be52038d8a1392874c68b21d148063d2887aa3ff0b9419d51fd8f7203728fdc35b08a147b6171833ca2a7454c14748f9a3da037246ec8f911ba1c9a8f9c06523e547e68a78080a3ef04148fac065010147ce0208078a3e3068c082830f100d47be2208340a2c71a2c2b9480780ca46244568807051a00540039162a31301943d487d5231145ee8bd8292a3db1efc41ec8d310791e4606e8791049546ae47a91aaa3d71f443ef5169803603748b4878a902322b4408484b91ce212a42dc84110b546668cc80dc8f771eec06e50e981ba15cc87487b8a3d346bc12251e780ca03f4051807b23cb1e943d851e3824a05ea8f0c77f18c5477e2c686570c41477632b8cdc8593024416451db8fa21fca8ecc88110821eda8ebc811115a1ed28cfc09502260bec8cf51d58ef22e623cdc79b1101474e8e28cf4a3a31e0c67247c18f820372442c8f91109442615c83089017202c884833aa39f0f94226480391ce200c8a851cd8af61c628e5c779172d47261e491c786b611528e2c77f19c9470e1ad844ca38304ec10951bf813a08623e3c7c711ee1e8a8dec55501f146ee2b0867aa2eb04448ba426781c603a413351b980de08dc1d4818ea36f03748b4880ca36b23d440551b38f022be28d8c8e7100546be3f987a591ce1e928d2c069234946b603380dd22fa06028d5c81f068146a661c87791875469e40691830679469601f80788f5f23dc3d751a38efa1e0467a51a18d6a456639391591165467e02c80bc8f1303743dc8789103e0cf28cec8f7101945ee8bd8802a31b01a48c6519b843a07d406e80a523331ee447a87aca32f0404175833ca2eb025402780bc8f3703743cd87c28f2f1ffc40387890f2e1e8442c9174a32b1ef406e5175a2ea01f28c9c0dd09521ef48c8c8e710a9463e40388ad10b1463612a828ea31711742e584aea31301e4002817aa30f028c19d91858f5e460e47b8820a303026c2a780f8a2ff45f406e5179a2f203723e8c8e70fa145f63e8917b91ce1ef28bcc7bf21fa05ea8bbc33f104f1e5c4135175801212a2571c6ef15c51f3647a87cc8f1b019c3c6517380ce010408281a322e301e48a7c0dd229e1e823f0c8d30fc1457e8af87fea2df08940bd516d88860cea8b5c8f50ffd1f7647b87dc90a323d4428516991ee1eea8b3c7ef048d45960348443051a09143ff88f50fdd1e468a787ee8f1b049406e87b90f761ef43c4878d0f221fbc3ee87d1048e077432b817c8f2b1fd43ca882506811f4e3e988d31009458e0bd807922c31f348afc8f50f4145763f8915b91ee1f1a8acc8fd11b543de04d90f6a2af1e5c40351558a9e1a62463c8f9118d454e40380dd0f2e1f028a8c2550519453e47a87b884cf015c05e426584ca099c39e514d883644928a5c08703a945260c483c2a28f0dfc475882d91f220b28a2c741228917363a884a30b9945161b2838ca287097c01c483791fa20da8a0c73f0b26193c0ac85baa27f1cfc1b3815f071944f62c485aea277190c3b7513982ee0e8a46fc8df0e4d22762bf8718910f1f9c3f2c8ed110d1f6644e88fd0fc91e763ce87d8a26f2c943bc8b228f3f1e7c44e861ea26b220c899c8fd113944c62c0869ca25f220c447c8fd111d44b6203840906e60b82895c37f0fce20be476882e86970d7c1a580f8a25300cc01a86b0a24b1944892512784d60cb4170512581660852891c7550bee05dc2e750d78e56435a890c41b0edd447e19482e0a23b17b488dc5870b59446601080350921445e77f82eb20ed4456203840b0132097419582e0a227176c2ea81388bd311a42f451118136155c23484fea21f1d041f58417071544360938168a2171ffc884c8f5103d441e209840aa20b038c073867aa207157411c85db0ced20e647a8838a20310643b744b580e612d287fc85721fb234c3e950fb88220d9c1c550f981d603c401c425f84be098439e44b380e6155c25950f78ab213fa87ac56101f143ce3248532a1e31cc439b85e4a1df14ec2b848a791ea229a876c12702d543ae3248536a1d323d443b427b829a09ec01c45e98136155c27b45e38bd21ccc2f150e78d261dba86fc09b08c6437a872c5510cf301cc23084b48ceb19e407a8674a1c7154c33d50e180da046404450df8a26153c27b50dd8aa212ca86dc6eb0e5a436632884210edd435e20d90d58ca21dba869c8eb116b23e445a50d18e5a1bac867c6490edd433626d862491f723f447d50cb826e07ba864c5970b3200e2863c26306520a6a862c6570b1a187a861c4a309a1) (ReplayFast.packedGroup 6 0x432a97ec39902f54a9605192a5048d4bee220822123d14be61f48196a5ef08ac1cf817aa5eb0c5412a91a50f4246d416752f38b3618fc3338634a5e3075c0c752ef88c2176c94c52ed8206012428480a6a34f0b9412991a6a4b71abc92d52eb806a12ea974c6b10e794b9e327876ea5cb11b4235873ca5c7216c25352e1883e0e2a8dbc091062e46da96fc6490a594b061cf92c0a5bb154425a52db8b2616e296cc8d1113e187a96bc5890c3d4b5612891f322be0a32969c36507153f467e886bb1f954b4629f88b0a59f01bc11b80f8a59b00f42658509259701ec964d1e501494b1e3d588810ae54b1611c818ea5871b8c36e51678f9a459a960c12102f61f548ab91508e2b1c543b752bf8d421ada95ec0fd007a01e295dc31923294ae607b8582a56f10e41b6840aa56b10cc07c52b3864a08ec91d52b1847643d2957c16b02e604ac1c552ad8d1e15b2955c459094d4aa637f80f8a54f049c0cb5261846e01bc93052a58f5e1fc2951c465092921161cd916e88bf117c42250f5866643d2950c55d0bb612e294fc7c90f614a7637086dca53746bc12352998aba12ea85fd0bf0a9a42f2905c7a50f921f44905807aa3af042c0fc804523ad4a5e28480a4a3af0b9c8eb52958bb612ea949c68f048d1e4e0be90fd0f254a462a88582a51f1c443b7528d822a083429380bea51700dc249528982fa1f343e252878b960602942c8b122cd4a0e2d58148a50305f48f581dca4ff118425d527d85c6030293dc64d0edd49e612f8284a4ef1e9403e52758f3220aa939c111009e0222938c6e5060549be11b926d824e063a8d3c30d234e0b2a935c8770ad949a61998438a4cf049410e87ad0fb6076a931c0790f52209c1a052558f4a01e2923c1150a4a030291ec4610929487622391e8a41f1b9418251d78146475c165480b81220b94129880aa41705242f6817ca40b458403c446588ce119439e52038602498a8fec229116147c603c916122dd479e080804705d645ea1e2c3c50321466e0d1916e878b1d5c1df43bd877a1cd41e251998526462e8c784a8a2cb042c8b2478d84521e32040c0650101202e186880aa30f009492a517b811a461a8b9c08d2331454e0349152a2c701a48bd48ff81fe466a3cbc06b0f2d23f610f917284f7056c13d48f78212487247ac53f22c523b618891ee91cf024c90146658a9a1992472c5452315238e04691e691c3087c92348df80e648f246cc21f2409235e10f91f091ab14f490548d3811a483a03ec06500f901e6032807880ff019403f407b80ca01ea0edc08f03b50a36034828c814f023405342cb81220b2a0eec08f03b9077e04781de895701ac25544a980d612a2051c08d0145138604984e0894f01ac25344af80d612ba256c06b09590a460348290852b01a414a429380d20a4a0c0c067030105f6033817c82ff019c0bf417b80ce05ea26fc09309bd138e04984e2814b023405240a9811a02a2167c091059d139604984e4859b024416648d191da237a460c8ed1181224e4768892916f23b445b478f91ce1e3a44cc8e711311ff647387fc8f93239c3e448b191ea47f23c3c8f50f0d218e47a88d0908723d44314835908620d240ec84310391fb642187ec914722c4451488b9162222a439c8b110e5218645888608fd722c43f5445f91b2117a465c8d91195230e46c88c290e32364438485f91b2217a45cc8d911711e6647e8798918b23f446248bf91fa22fa420c84111ad22be42088ae91032104440484f9082213a456c8ad11a922ae46988aa9137234c44d47f591a61fd23c5c8f70f15212647b88488ff723dc3fd478591fe1e12393c8e50e4d236e4718726908b2384393479991b61c9a22fc84508bd006e3cc801a8f271e4c00d478f8f1e006a3c5c78b00351e1e3c3801aa3d3041403291e8a4cb019410e8107035e00fc0f991e8a2a301a48a8516f824a019c8b7525d843a4972915c551245544fe208913ea24f0264893511f8132447a86ec07321b913de04d84f6818b025406240c1812a03021c7c741071d0e463a0839089f3026c27c44fd813613f214dc07105350b8604c82e08b771cfc2dd418f80de063a0cac06f0329065e0378196817f025405f40bd812a02f2061c0950185064e0378192832301bc0c845c18e7e17022dec73f0b7916e639f85b88b7f1cfc2df438d8e820e321c9c74107250e2e3a0838aa197025c86541ef812e07ba25bc073096d12e603984b8a1f71d0487d44b388d212ca863c071218d498e17f876ea4c30ccc8de480b90160b2a92fc1bd048d47a68f48078a4bb023c09181f303b5020634784cf0101496e35680389033236440c51a5820e4692108c4190605083e108876d041d460e188810b08820cea406d18310194966375852ca3c7089c034839f23c5495e2308492a4ab00dc14244bb80e612ea929c7d11075494633d867d249f166c31d483f915a20fa926c1070352201a401c31b00d2089c4018428a4970e6c403486b908221aa3edc8f50fb54926046810105d6011c05152478242066c0bd5245812e08d491d5243825200e28dbd1b7059d490602a90e08f7f110c1a0428f80d20a3a044c06d011103763df80dca47f01a41cf917aa47b046c2a880f8a477046c91cc55301f146668cc80a6a46f0d2407c4803900620ea3e5c8d30f9548d60329170a467110412252318122)) (q (ReplayFast.packedGroup 6 0x19143b754a5924a245c251891aa9471e9c42b84c52943129c004807aa6270884989549f8eae4b92a4ec30f22a5492e0d4924a8f2f1e5c147549b85c252661b694978826101aa4ac459097e129aa49c25129230c74147548f8c9e16e2a46c56d24ef49dc43d45bd804a00ac0188037219216f2a45d0f9096952262af84b493f728144fd83d913f1521e07380e50e05521628d948388c613daa40c31302024652434c4e10df222b4434547f817a0304a3ec41521a951ee30e81dea8f308940928180a8ef1674a3ac4710e7951ce07080df08c6017c01c54718c6217a2a37c31505294c0632184e7260151b6a34873ca8d715f434c54698ab61b4423884f8a8cf23144155391881e4e4255ec83511e61d82501d46728d2280c0a18abca8d304fc0a28a5ca8cf287c54a814116f1255e015801d0d3a15ec2494915921e24640a28914925f255c49781431265255e0a0813f12ad221e0508886a8cb103c3b754638b2651863ab873ca8bf165c2494381890216cc444888d117220d435b872307015176240945b8d461acaa2cc7570bc91c7638e871f2819515e3258698a8ab0f8c9c9545388fe1acaa28c48126c1513e3b58769042a084c02b80c0a89b21cc45d544b8d4651269b986c6a88f2314363544588421bac05d8304910f07fc44385b0a887016c0625441a06641043629048a87f1a8ca1ec6b526db4db445e543b88ea16f2a1cc965028a24f2a1bc13b0b5d3e6e04d80970c8a18e274ccf9b1d32140c7494f9b8a0a141c7cd478591621e12a0ec649283927763bc89dca86b106c8e35433890650c646d942f911616b2a16c88b11b550ae32885329e533ccc79481f51cf95076373941ca8531ad4a13c8b91061501e20c809501320d54a03542586c604fc1bf542386c60dfaa10c41b27f9507e3239356a83b026c04a857b0a65506e35186b49e4f0264793941b03ea07dc798541b9e4e025404c8e7903e63ab2a0cc4db0c3d505e301913ca82b026c04b864113ed44e63aa9138a827161c2f885aea25f1d540bb85f10282173c89785aea823136c365540f8b12180c0a1940d8b5e502e1bf9409906a22324fbc5950c7525ee4bd877d13ed501e3748304a80b22e43594f27812a026404b8ea11f5a07e47935255a4aa1fcaa01c02d003e1d0439f8170a803196431053ff8836113a9fec095012e192c10a49818f021de44c053fb8eda11529fcc35b08a54fde8b0817aa7eb016c06053f38312164c2dc85e50bce4fc62ae867884d309a4135873ca7df024418687c0a7db4dc421080bea7d7150c22e84af244e13929f4c06904a21e1a9f3c54708ba1aec25753e58d7612b29f1c12510a94f8627c84ff0c8605ca9efc0930a8a22c29eec31b045e46529edc1010216376a9ecc6870d1e39a2139c25104e54f5e02b93d2a7ab1a0c33153d382260bd406053d18abe12e29e7c05301114f363bc8781186d4f2e3bc8a62a79332cc3be8c0e88db16742ec846d0e794eee03793baa78f166c9a353c58d461ada9e1d3af01f2025c20553c18a0a140c74053bfa61a129a9dece89035639ba9ddc0730bc54ee629e84c5263212b27a5c30f06263d2a8d3c6c5234d4ede30e84dea76b01740b753b38d8a13820edc225024a076a9d8d2550f614a0e02592828df71b1437d53af81320cac07c53ad820e01e23e3c4cd0b561f1c03d53ab8242049473853a9864a10e23e3c7c702914e9e3c587a290ab019c42a520da41a0b229d2c2e72747095416453a180c200e29cfc35308321bac05a8304a73b116c22c9078901b0c3419d880d05914e6e186825305ca0b2a9ccc231025e065a9cbc55d09714e562ab9376a2ff087c8bf817ea7270d9420f838c85fb0bf408980c0a72310bc1b68404a71f194405d8218a71b4e3422a53758c8e4dd29c6d2b30d394e2e82283991f0d4e2635086b4a70f22fc45951a18d4246829c2c64b0d2d4e0e0ab838ca703191c3b749ed8c8e16e20b9c59b0c6d05b60b9802102d927a64f689e8a6ff0cac21c537d8cd213e29bdc5950b714de6370876ea6ef11a425a53758d3a1a5c22a92b3089d4dce359934b916e232224cd34b0a1d123e247802509314dc608a80c0a6df016c28d846309214db641a837ca6d7199c34b536991424d9e438850ea6cb19042ca85baa6c70d9c2055361910a22d435987210b594d7e2ca85bea6bb1d5c1e0535b8b2616f29acc8cb0d954d5e2c985baa6ab231440a535385b2441a9a8c5630d294d3e32184ed0c694d363229346a697231443653498eae06242f2534783d218da9a2c5950c6945f61a3917ca687104c3b7534182b216ea99fc7eb267b05140fe533b903a0bba99cc35508a14cde16c86d8a66b0b64202533386aa1c62998c25d05c14cbe0498091265511361a6844c93db1de44f6532d8aa6160407c532b8d461b2a994c5890c491fa628688710fd14c9e03488592322455c8ca8011051d4c96049854711614c8e321863aa643016c05f531f89f613fc23190eaa63b1ebc429531b89524c66904807ca62f019c2e588e521fe060298ac1f901454c4e188844108514c4618884410f8220fc214530f8c960862986d20900f54c2e984907d099a41d2984c4c1098e41da983cf0f0d763c1270ed3071c3a03f475a5307820a03fc6f453058c7e19240f78021017d4c0e02780bea60319c42cd8634a5ff1bac29a50cb8c5e) (q (ReplayFast.packedGroup 6 0xe1c7a18e3b097e38f27a1c09d011a01cc037806d00c60c3c9ed88411c9e381c70c8e590b92069c10f854b10aa3d0c00b84ae908301b404e93db00e601bc25f80491c12386c0d3821f10824a9417582b91c4d2106076807300da009c00e81f103ea05c470a90cb13d91be6078869301da01cc038806f00da018c0158e5f1a2638347198e21043e3c846f6808d01fe3ff472a84590e2e1c2c71f94b91cda0c3c2a591950f761f0c8c88865108212bc37c85c30d8619fc27c86191cca141c26f4ffd805600742494f2181c200747904f718dd21dba7b5c30f04a20bac7b54f6f81c20074a744f6ba2e6029c25087b123620a3a7b3c07300da344c68684bf1a153d7e2bd8f1c9ebb00ac00e873f09293d6e039806d1cd6398426184bf1cd2395c7abc6971cc700ac00e85210b6e12426f5ce630a0e37aa7a7cffb098a3ff279ad29b23e53cb63c089d49e3b3c944edc9d50ef2276a70ec07300e24154a609052939f40b4267902a84b30964039806d1bf2273c6fbcf67099e3da24e7c06d00e609646fc8d431ed601bc78e80e1003a273c3498f69039e06ac2668f5d1c3a246c2f6891926ca3d3c6fb85251e434fb49474df780e63cb46fb8f349c3b01b40398df900de3c747b481ab039e3cd43498d4300560074a0f866709223d3c2928f2d1bef083c6fb8e82939f3c9412c856300da01cc6fc80f101c227542c189cb139e387426686050bf23d744d189b30a424d5a70ec9d50e8a1d8447788e910be223c26884750902268c32685bf0b0a164c2e689b284b309642608f251e423d4c70e80710e1621a47ad8f450d76273a7a9c4c71e9713147b84f2184b213042638f4b00de01b47908f39039e068ca524f4f81da009c0f78415251d3d360fa94e69e97507ca658f609bef07d448742599e4a0964a6f806d1e9612fc6fb8f4d124218444ea4f4da83e532a7a5c06d1bf90966a6f806d00de37bc6f88f471bf9095e12c82570f313d263b0879911d13d1e0d385c9123537ee6fe84c31bf53d0e42b919121fa4654007817c9e831cdc39885e69e7b009c00e816f02d61d0486a4f3b87e2376a47fc08f11fd3c963bf8f248ff72194400427584a20c3c02081050346235c03c839d0f421e8c1bf916b0ff609d4a69828e9e6f01c4037903920ee42147c5901f0a26152c18e907f012623f2797c31b24293cae0378fa90346401a792c77b13e53c8e494877912593c7e1f781709e3719349ab4e1d8056007439f84951a8121a607880e10b06140438b870b00e238747a38f651ea6152c08388691ebe145c740808d1e3e0bac15c8f3c90d301c47a386bb063a152c0378f1b01e203842c18501296203bc0768063004e00a4049845d10d21b0c3628f4f05c20b8c20987890ede44ec112865103de3caa70ec5010e2e144c29285211c3a4a3a78fc06f00c6041c1878789067a20843d788d31e2b39cc10f8e6e9c3b01c40378063082638747978f431e2a3d2473b8105043e3d2c0498543007a45cc47f82e71e4a0fec7a04e1d80de018c70e8f231eae3cec7b78e8d020e0c3c0d1821f0126150c01e91709c3b01bc03680630a963d3470e8f371e3e3d5474281a3043e023401e94ec9e9b1aec18e854b01de01bc03180290126117443486c30d8a0b8478b8e791e9a3cc401e80fd0346087ca76c0790f4a5202a75cf9103463fd2a74c20b0179539e01e93b1a762029294fc1f9253d3ec6a738fb103ee3acaa73c1f903e63a92a62c7cd02f515aea6284cf0ad601cc3489004a9cb068c79054e380e601bc7bc819d1e69538632189e0a9bf01bc03681cea9bb13b436b54db873e0c6c8bf54d98872429aa62c56b00e601b4a62868f1c3553162b5806d00e6397aa4ec251293952de22e93e7244e137a2b5c4bd098a130c036856b1ca94f8e22e84de9c2308949f149e181da009ca3e81ee8ad700ac00e856b0929241607780ed1c2115aea6a84c5098615942b5806d298a391c038806d1c6601bc706873f01e203bc0768027003a52dc33e867b0eae170c9b286410ede0e1c4f08169033238844828e4d1c23112421c490580c60e7c18d890522fd27861c3841b02b20fca4a5c94b12c209c44f04ddb8efe1e0c4bb4dd99bb2376c0fb8e109bb307e40f98dd8a9af09c435c54d5805600743738492a53f029494f8148a99f533c721531b8032001c98d54af882a52baa69c6a10d65534620c835508a9533e26284cb211153363d08851094d4c7698e80a4a99700ac00e8494a993222ca63c1430b655316039806d1cd6131485c54c380e601bc2628fa303464012a60c07300e201b426184cf1c61262e4c585eb0bfe261a4c5c98b0bda26caa5fd27506f952f6a1386b2a9774db49c454b980e601b473686bb1cbd52de07880ed00e601bc33e94b70cf53f767bf8e2b03463f7248bc917297226cc3068986a97317dc2fd898a922f248448b85f31235383e039806f00da39ac70785c91cc152de2cd85e6a96b52d4037806d1c4206b66ff81ad1c2d52d6037806d296a391c0d38e04a96b01bc03681bf034a3832799cdf5034a37ba78cc19b1c0906d60da81bb034606bc78c41b5836a3ccc0d48f12836b06740da8f76a9670a543e98180a27703c40708583227652c607880e10dce160a9c7c421271d52be32281e9042552b6416837ea95710443b750d5883e4352a54c40f08a124564978914a94f) (ReplayFast.packedGroup 6 0x1cc0378e09024226e470a822525123c724dcc04500da01cc0378e09024201c471880ed004e07bc0f881490f8a1f243e687b125ee05f472580c90802028c4dc8e36934301cc03793651342178c33389a39346182c4d54f1f9c5e1a7278ec04503ee0522731c7c90fbd38be015801d0c8e38ba720c06d00e601bc704821f024201c47188e41048e1fcc3f887d10fba4bdc72583f724ba3852720c07300da07e46f38e2781c200740f88e1f882602f270cc04501fe4a7a6fdc25900da01cc0378e091c36066c09d806d00e601bc72f81cf0bf224a26fbce191c3e12f470d49cf936a1dba4dcc2e705d238f41588e26936b14a479049b3873e235a4c5c1a3122f4a6c03c490d85d6029a485c39522c521a63cd85708df30944146438781da009c20a81ee84eb223441a838484b303c4070802b003a0e1c13a82590df221a429084910c8e160a434c07300da1e3472184cd21111e3626384bf1c811be612c8275070e01cc0368f591c8e425473184c1211d09661c382590caa4eec0158027003a1be4324864b0c8e1244434878d02e20fbc0b548699eb6268430289b88df309d41c382590caa4eec07880e100de01b42c185210df2245c3c6c07300da37f47b484c11ec11be61c3876904ea03c407085830eca1db489d89e10a4e194432685210a02096432a93bb00de01b4013801d1e7a05c40cc83ed0f1a1be443485cb1c1a13047ce48699bb626ca3c6c98b1eb6268237cc07300da397c8028f091f9e04147a64275870e096432a93bb00e600ac013801d108237dc34d86f904ea1e3485a90050996530c34590ab124216dc24886511e3d1e36039806f1316133426790a91f4216dc2e389a08df3195434d93bb00da1be44c584c70986171425f89a10b6e394a37cc655277601c403786f9098a41647d49007034641fc15f9080870f096432a8f67070e1e34434890b0d2a1be2485c8690caa4eec03684c30b8a1a5482689b290d301cc0368655277601bc72e8e5f1c121a0c2e3869513651e364208655277601cc037878d10d2133c7d085c713721a6c30589b290d301cc70e865500de42d483e8fa30a7e0c3c15c89cf0d2a4014345890d11f91e3632a93bb00e201bc26384c520b23ea48408f2b20fd0e1e4da82591ece3c746fd8655277601cc038806f1ea61c2c1c38f6920fa37147d190552176041c187928f045a153480281a3242a429c20983f507ee3dbc8348fcf1e1202440fa878c870f1c2c32a93bb1ea603c40708583004e0074260885d251e21a41c38f37121642140cc841502d1242e2a48655277601c40378f8720ba3f942e582b90626242c47e900aa10b041c26085010caa4eec037806320fe3dec7ce8223057214947bf8e9b00823daa83fc54900c608b42e5890b1ff93cde2608fef05723cda7fec107061e22c442a87a1000a01e27a9cdf91e4b17cc2fc89d49e3b26d403982591e4a3c7484a4f2580e6096432a93bb00de01b42638f24936b096432a93bb1ea626d47fe85c51bf13ff6039806f00da3ff24dac655277601cc037806d1cbe38342e5806d00e238cc38594b913693d4e12c8dfb8caa1a5a6fcc9b30c1626e248bc1cf122d37de0398df91ea637da6fcc07300da37ec6fc504d8d0e387a7fece091c36171c34389b29ecf096432a93bb00e601bc03682bf1ece390c7028e4703aa3d1c70b4f678caa4eec039806f00da3c7484a8f259f1a171c0d581d512353c7632a93bb00de01b42638f910b960754a75891a908301cc4208f1d098e131484d4f1da12a133c84949579b8a13346da49059b86132c6da46f98caa4eec037806d1c42399c706868b0b9626ca13ac655277601cc037806d1c36397c9ec8e090b8e26ca12cc2591e3a1be413a84c50982131c4ab89050e2e0afc84d4e45857e423a4abce4521661a4c85749059e3a1be413a8f25098e1304038806f12ae3ffc8478f9d209e4c2408281a3043e235c1879215072a24148514f5f84aa454a4abc9571e393d0e1388385284e1ae2792c4c1098e217472cd28f0d3921767ae8dba84eb096478e86f900e609d442e84cd099e3964854485d80e642d42658e592155134618a918c84eb1be403780731e863e8c80281a3020a425479282752156010c03c806f00e63e8c802821f03460414038905501de03b43d387f5049610ec15f907d11ae11041ca94d884eb01bc0398f431f461be4802807120aa42542b1847505721344816885d116a20b415f827520f93d0e78e86f900e613347a190890af63ff27a1c6f9099a3c7412c8f430d263d7c4ab8f66a0731d5c9f94f678d2601cc038806f1ff63e5c8268db511ae0e7c9478395120a42827afc71700e6255c9854f5b8bf217b44d54f57807a47c27a1c0732172133426790ad1eae42da791d09d057e420a37ccf1d04b201cc03686f91e46397c72e84c91cb2393a791c06d1e46399c25e8e591ca93c8e03684c3097e394c72cc69d1c8b00ac00e85b71c5f1924248484180e601b47218e470986391237cc06f00da1be40ea94b51e451be678e82591eb63c947af86f90d2601cc03688411ffa3d9c7908de7097e3792420c6f900e601c4036802b003a210471884bf092638ba420c6f91ffa210271dc2eb0f112106349807300da3d9c38b870b251e38ec1c388411c9e1aec72c484180e601b425f88411c7938ee7b3869300e601b438b870b251e)))) (q (q (ReplayFast.packedGroup 6 0x1bc1438e0503b6096409d81cd1c2e3d1c72344dda9aa03c4070801d0a4a160c9f68e2f0edd0a1e1438105020e3fac38b8840850f096401f8079050e137224ec28505890a1e3d087cd0f46096401f81db098e04ec038806f00da018c0e68901093a3fd47c8904508ee238410f81212132150c22e8286893b01b412c813b00de073448087a10f9a1e8c0ed84c5007e01c40318ff31f1e410c470821f024205f424e849f050f0a1c3c54693845a15ae2e5817c850f0a1c45844dd83b61304263908e88ef00ac00e845f8a26437c17fd365092109ce1758251061e479c17f843b0f621ff48d88273051a0ddc1ca83f285ff0bac05141db80e6076c7f882ff057e3fb217fc25900e601bc0ed8f79024201c47f08ff102762684a7191a5061e1e848da87cd25ee3fdc17f845f1d663ec420093a51fcd117e12c89a103b601cc7f882ff03e204eca7180711fc246943d48827061e041c070801d23da02f217fc07300de3de4090813b29c601c47f091a50f421e8c8ad87af020e00fc0a485a705fe400c22f8ffb08fa11dc0528eb305723f649f480931212145c800445f80e600ac00e84910a0214940528eb285ff01cc015801d0ac6132c24a8f4e83b709644d0807300e201bc08281af05fe076c22f856b043e3e147d08f8909ba46943d387f5088e09322b5c9a104b206bc082803f00e601c4037856b20a63e8483d8121234a1e844c587cd0d02236479290b48ad7268412c81af020a00fc26e891688bf076c4d0810504b200fc039806f08be137415f86931f191376340856a88bf0bfc03982bf21250e86082807883b70bfc4d08259035e0414070807300e201bc00e81f103f207cc0ed90531f423c1c7e6821f017a0b8c1d0919f05ea40ac83391f304a20c5490643a180de01cc7d0807120a641ec49b91a5242a1e8485291b508024e8c83341db84b207e40f889a1035e041403980e100e201bc031801d099624d40ed8f8d1f0a3a547cb80bf017a146c17182bf1f3e3e2449b80930a7646943d087a91162209c1cec23d0675076e17f8e1d043e096409081f11342132c49a81f9035e041401f807300c6076c77682bf1dca24dc8d288d7242a1e843d183a1073a3bdc3e6840111b23b6404892f51bce22c42c784dd0d56117a482c6430a65076e0ed82ff1342255c070801d017e02f437580ed004e07bc32180730a3624143b7495781c2007405f80bd0dd603b401381ef0c8614b47ae876e926f01cc187831b062a41c4200905e926b07cc0f881af020a01cc070807100de018c00e8fb11f6a3f147b98fc7017e087c28d8fcb057e024c29d8fc312674694187914e83b70bfc3b6869d03b51a4e10f898a83b70bfc49b8693134209640d78105007e01cc03780790f421f6c4998fa11f9a07cc0ed4933934209640d7856b12420fc4796896e8d27268412c81af020a01cc03889330d26087c49a8ed1057e3b941fb830f242a3bda49bc2ff134209640d7813b00e601bc0369093039a15ac490493584b207e44998693043e26840d78105007e01cc03889350ad6414c1fd83f720ce429418a9214926b087c082898a8d270964039806f1f423a542b586929267038400e82071c3d1a4e0fc841512690bfe039806f05fe087c10e82211ee63e4c1fb82ff043e01bc03982231f4a08747b98d53134209640d7806d027624cc87386931bf6073c4da8219121d24ce03780731aa603c407085832962538494742ff934209640d78105007e03c407680e100e6009c4e785832962140417f89571c2a1dbc32686510c8614840f78fb1126624dc039806f1df63e5c7e392671371385609d807300de1d947ae8d531b6a349c10c812103f24a7c49bc481126d255e07880e12962160c03985250a4e255c3b74e098a4e4a3a17fc0f101c2273c2c185011342096417f8717035e041401f807300f21e843d187a90fb61ebc41389b91dca23b477b83f724ba3a9217fc0f101c2273ca588583134209640d78105007e007401485250a2e01e43d087a9104e382417f80bd083e0a12704c717020a00fc039807100c61c2c7048e1520a2415c18993249c2b1d9c08280e1003a0c3c19e82e328fd38260399079012601cc038806f206e3e2483a901902424e749f449cf934209640d78105007e495434089a104b206bc082807300e201bc12381f9139e3b447d88e951bf60fdc1fd8ef725823b626fdc0ed03e2009c03982591342273c7d881ef0c7e07e46fd94d51df613347844dfb80e6349c3b749cf83e201cc070801d017e19242928e271bf636d44e74dfb80e613346e280e1003a02fc32489ce934301cc03682591c8637ec4d08e5e8ad71a2c2b549b983f226e26f3c09104aa1e2a4dcc0ff014926864d085ff137201b4039806f1c12068409d80ed004e073c78e891b124238542f1866703dd26e64d085a700560074039806d0b56393c24885ff00de38240d081210ca226e403680731bce04ec70d821901fe39024dcc02b003a1244038807300da38c40378e0926de149472d8e5d012614ec15f8e3d061e043c42a821f1c352686036807300de38240d0813b134226e46f38d0d01c2007472580bf017a1bac79093429e571bac9a14f2180e601b4293852b1cba13247274f1d80da01cc0378e09034204ec70d81cf03e6243a725c06d00e601bc70481a10276073c48c891b1c6f193c9ab49b980da) (q (ReplayFast.packedGroup 6 0x454088906b1fd238e48368447037a0202725c091012640440468edb011e3efc4a18501018e000c06780c3018207c4100804f1fd23d4471c81af1e6a1e0c8f44e439c26255432a86e91202390c07282e1004600dc1ae8e4581ce024c0468e4502f21c144f484b5260d391607389430a021dac0478093018a39047db870513d212d47e84e4188023902721c9550dd2384c7218e449c3b158419680f8927f024c0468ef91dce3ad422884411c3a24fa722c08d0126024438289e91e1e1aa437786cb119e207470d4e438caa250c280876b0186030401182e106560c84a278e4183d211440478093012227a435486cb119e233440e88a31c3e188c3c089c49c2725544a186e90a02031c00180d1011e0234048855909f213ec01b802508c611a43188e411d423eec7de80c126e20bf40888fc11f723eb470984bd00fa1ea4413844706813906047808d12020b84072832d018238f67558ea51d3e38c635d89e892931ba44a44e2f85de143c40e8874928b120c4a24e278ed21a7270fc08d012224fc70789749c3b09c44ba49b7812626dc86289c09c37023404889531c1e279a70ac7690d2d383e13882ee93a3250c3b48093011a02444e886e5128e273413882ef102a206c89988730a1e11d424189a50b7226f604780930b0a165431289bc933307a448c494392861b9c4cc49438dce250a4cdd32f04e2257e99d88ce92871ba4046809112861b84138899b05de4d54997495d86da0efa4adc1432825256645b86b492ab2574370895f265e232445b86a30dce255435988cd11461da4047809308ea120c4ac85b90b0a1654312895a9c171044202414b8b56052a3dec7bd0006004c9df4e0787361be26fdc1a31e5d37e639d83c29bcf458403d4de3835e00fc97d4dd986ce10442034dd7832a4a9c0eb4d53822a030a636c2e523051e5e98d8796847f21ec18991950ae615bc11f850124fa0cfa4fec56113c308ec33d49cf84aa51ba4dac05d02e1267e24193c4927b25944f2893d133e26c60a284831a81268e0a28a170c0a28824d0c9ff13fa1814502498b8c8e16ea179c40b05e644524b7c96f168e0f6c51a496f87b20f7450b49578eae176c1e1493798da11fc6474935995a120c646493380da044487a492d899e1a3c2b949258fa605fa490c25106360a3248ec1112605246e0288127038a05aa48cc5950c6d245e23090dc922b28cc51183cf1505244e22d850309bd243e21c840f0815242636a93e09203098c88f48e186360e5c8b143a183760e8242ec5590c6219ea420c64b08423dc23fec03f27591e3616c8302850f47ac0ef425985ea095e02d80bc83b7015404440ef8d765242076c06f00e203bc0ed8259050e03b42638f8700da13147d484c11f3a0afc7c582571d3603f401f813b039e3dec15c81f904e63dfa076c06f00da04ec70684c3097e382c70394d504ae0afc6eb8e0301da38bc34b806f00da383467d813b21ce073c6ff82b9036607e4700890f05d6108448940ed81da3d4a3c5c65104311aae25e8e6889bb16242d6449f8c6207ba23bc21f021621521c3c2c910224fba12bcf5d09b905e604680931da503be35581db01de131426384c102f23c7c85741798d560964077819d03b6130401f84c7024204ec038806f00da018c0e789010ffa11dc0bc891b283e199c48c892d123a16242d688832266187c310854308ba08940be87cf0fae1f743c5885b095e1d2c12b925d1fc905e612c80ef033a076c036813b00de073c48084c1098e01c4031849f02f2413c7228fff2612041410f893282f3076c24f84a30d56096409080ef033a01b409d806f039e1ff423b8901098e130442e828700e2018c26e94d521ce0e1c75b8fe501fa0afc7f791a5061e1e848b588b102f20a4a1c3c06d027601bc0e7819d0f1a0e1c9b28415082224523c6c06d027601bc0e7820f121e07e40f98ea888ef076c26384c110ba096409d90b308ee13743c647fd8caa172c9dd891a8f1b076c12c803f098e0a1c038905b1e2242f4791808d08ba46943d093e9057240c2355c6ab13aa03bc12c819d050e3cec49446ab8efe276a077c1db04b204ec03680ef098612fc2e486ab1ca61ff46fc80ed81e203b4039806f005600742f1878d09224d9433d47fd81de09640d087fd00da04ec03781cf12511ff60ed80ef04b206842e4813b0c0a1ff4a0f877913611ff609d806f00da073c48d46ab84b203bc35581da8f1b3c6c4d185ff0c0a2752355c1a10b9204ec039806f00da073c48d85e30ffa507c33386ab005600747ae84dd29aa1e344f084908ffb248430589288f1b04ec0368dd9041e243a355c91b02764d6c48c8605125103be12c81db027601bc03686ab039e03bc250892481df1aac0368259027601bc0e789011c4201c4719828703b61e341ca839f1c9a087c038806d1c66048407880ed00c60afc71f830f0216037442a87f50b86172c707867d01de03b4340824b087610e23c6c901043e01b409080630ffa45e4085878c8ffb01c40368e33061e1e3615f8e3e8d5701b412c819b1c410a1e12c806d050e1aac0ce81a11c8d1aae0ed806f00da38142638f90850f2104036828703b61aac3c68e468d571ff4280825900da0a1c68384dd1bc601140378e050242385c355821f1372170c3d887d102f91ff612c813b01e20384015801d0b061244a0f86ab80da) (ReplayFast.packedGroup 6 0x3aa6084948c9d4f03fc9524ea584724bc2750c227236d020608480809d3f04048bd414b8096052a496c109125924262ad89089d2b0424a514e5b811a5202726c10f0681392e03493dc9c8b041492f4e438a7e4f52720c109277138f6085916c9c7308b498b4e31861a475a714c30f249924ce04a89328f1b1b943c6490d808e243270fc22928f5384e39f94629c17152c9f24de382064a5a4f4c587225d273632593049383011498a49bf84564bf24dec103259923d608688f491db042c47648e78a86239a332c22f0cc9239603588e491c700f447149b98c8a27024ccc6411331244e29d891290bb08d442e49a5846a127a4c7c41f27050966089825892ab01144dc4953847649a24a4c11527d9250e32293c691a703f4469493f86ce382a46ac15728a91c4e11a90ca8c4b015c94642fd8da6449a069c6e90dc21b9c06780d301ce030c06089b7004a13f2069c6e90dc21b9c06784fb09f226dc01280c4819f111c4a280c081571b8405540c780b20a12055c0ab011e023404987131d4e024476d82fd1e1a255437480c701ee0b8412e84011d823be438280d2818f0bf4055871311aa023404989551292250c3b480c7019e158c286886d1382189246ac6e9011e02340498ea701223b6c7868955006e00941708401050a0cb477c8ec101a73c3c3ba89e704e2254a063c0ab0e26023404982fd1e1a25544a48943018e158c383850d134a3c3a063c093011a3c2c374808f1d4e024476d8769018e3c140678037006a11ac170863501e607ba067c08d01263c2c06384b51e09031e046809101263b6c374890102f22554063801301a6033c068849b127e3b0412e82e1050a0cb402993071bd24c9c46a493f893605e4049808d127e4c1c4f4493f8dd2023c04680931d4e024476d876b0e12100449f494789f613e42ca894188c616fa389c95505fa1ba405589430a021da40638011000602340488713131e25042a7855b0aae3b747718ed9128e3aec15d8ddf098a01f43d0916b01de0a8c7654947811a024476e8ee11d5a1a64345894704e227324a0c0ab012202343b489551286140417e86e90e26263c3b5876309f200dc012846308d20a1476b8ed91d764a3c046809112823b724c7c08f011a24044c780f70ab6155c170803709fa07a471e498f89f613e423793468e2702ac4aa82fd1292250c049808d01221c4c770898f0ac61c1c2868ee3134b21b4462932f0ee2279a4c7c95501560bf404680911dc2250c2808edd131e009427c85571db226946ef805300a23aec73c837b05863b524c7c0ab011a024476e895505fa1ba40478ea11dc2250c2808769131e03d42ab8ed9134a377c15d8ebb05863b541bd8e79025207bc0b8863309de124c2dc49a5818e000c26289a500f9263e04680911dba255427c803708c611a41428ed71db23aec4a0c4bd131e09c44a049a58026034c04680910f42214425385c51dbd1c4e4aa86e9128614043b587690ec625149478712928b008c012881585c203dc27c471392aa0bf43748949102a1dac389809301220b0c22a89e9134a251240ac95505fa1ba44a489430a021dac3b48699137a0b8401b881509f926f6195832108a2269499789cd0ef6279a4d2c8cf103a386c3be8e1e902b255437489010156250c280808d006e097427c855b0aae205475f8ec91c623ae240ac0ab12aa250c3b488150b2a16e42808492928b1aa436548158a02031c06980d1011a125c4a28ecf1e06379477e8efb098a1e5e35d87968157255417e89a5137a04543b486990222044c07289490dd2250c2808093011a02446f180ab102a41bc8358fe90d16251c4cd89cc902b03944a4876912020b8401b89c10c4a024c046894310da143440a80911c8a1a244a38e0f139918960478093012244cc462932f0d9626fc39086249bc7031c00180930122510c062802305c241bc8328e3920d63fa4265927711e926f64a486e912861dac3b487630a02030402b804f018607c40638003019e024c04889bd20de38e47a88fe9035e01e44efc7a70fea27463468246937b1404060802305c20cac190928f0a02030c060804f00b2015c4ef93f50126023404889d10b7e1cec4f484070d5239043658699119a21cc451850d0d1226f24efc1f10126406c7148f3f2046378c7ed49d18126023404889e90d52251424c86ca938307a431c49a592aa0bf44a185010ed22704073811509f613e401b802508c611bc31b86e9088e031410085bf12aa250c28080c5050a26924e0c9430a021da437493f501860304011802500b2384c27e84f901ee153c17089a4936f1dac3b489a983d2269e31b873b081526964a18769012226a44a2901720261a647ea868b139a120c4d24945928a263c23e89a6928b09c44a249a9811e02440f48fba9293250c3b48093011a02444a489df04e20bbc40a881b226621cc287850d08ea120c2b189a9138227442dc85930b2a26da709c02500ae4d7c27e49c18ed21a52223c0e501ce0b8401b84f885fb25544a18769011e024c04680910caa0bf44a489df04e20bbc40a881b226621cc311850f138211d4241937b13510bf64aa89430a02000c067808f0126023404886e91c26390c7df8edb088e016406082fd018a044483081f10402392a223c7130dd2111a725cfe91ea238e40d7921c888f024c0489061011a3b6c06380cf1c96))) (q (ReplayFast.packedGroup 6 0x10ac31f8b21190a09c44cf442b887651943968d431a6e352c68c863700d615240ec840103f634fc11180ff08560c6c47c4ffb964a33746458ff78c7e028468c94649e4b4754792877916e62e447dbc0a1090612649954f2595c23c9456e4fb5888a033c7db8fb51fee2aa43228ff29fef3e343be863f15b63fce20a81e904293ede22282c709aa3ed47db8c0318722d646188af71fcf1a8c241932b04e24d2c35b4fb7888a3ed416384d51f963e4c7c2877d165e33bc4afc2710142257c9954fb5858e13547e38f92902b00cc01a88149df3016405f444588263edc77c84451fce3ed47714fe788263edc77c84451fce3ed47c94fe79df23f9a7f8d42707053f9e2098fb51f0a3f9c0a28fed9fa23c8e3c08f229fcf3fb47e58ff10efa3f9c6184ff19fce33ba7f6c7810ef230146198fe789063f9c4cf8feb917622f441a888b1fd33f841c14fe784de0d441814fb586aa3bf4181830500b202fc07281151f693f963778b549fc31c942d84fdb911616ca7ecc74718353f564cf944d0a1d11167db844508263b8c1aa8efd09f211bc76e863f0c6e100499c4edd9dba1dec3bf8cb29f87120c359447188e21ac27a3c77b19c526c6a3386ca888b3edc77c84451f260d5477e84f9006a00942318171136233ac67a8b9719222b5c241877b028a35047e18ce293631dfc3bc8ce519da2e646498ad913623f0a222c2c71f6e3be420984d51e8e18fc7e1872d0c6e076420093391f0a3f1c7e584451fa32b6c7e7c77d155111162228c312656120c46688731f9b4d442854445828a1df4677932b09062324467882f0fca1fb42d881fb0e4a11141bf4fcb98061df464a4fc78ef21e046028f2518653d8e45b86b29e8f3edc77c8f8d06aa3bf427c8035004a118c0b88f471f8a3d8c0a28f6595b61dec5664f6389f2118c16384d51f8e336c6418ce709063d8c3b892131ec93f1e3bd8cef192a4cac24188c91ec61f9434285b29f8b2e6c3bd8b889e8f0b5416882c709aa1dfc3bc8b8b190a2b3c66e8483028a4cac6a088c9268620bc3158ed11e8e2f527e1c63f26853bf62a78efc9f83153c27c4fbb8906446a548ca91152a3c962418f249f7311a42ab84f89df319140f48ef88a3b018c209851d00c63edc7dd8f9e8a3b14747dc4fb780c6190c7db8f9e9f7f07bc95b4fbd83b2188a561c5ef15853eee209835506060c1478d851d240613fc3978035220e101411981ee9f730d441824fb78c86139c209910106aa1cbc18284050a2e10c47dac70326651f663ec93289f630d4438c4f6f88323dba0a9c09b219216e42dd846302a600e27d6c65d0c3d250604d803902d225027d4c0f508713e9604d85b90b76118c9214cb58cb632d27d1c8c91f4322dca2d4f6b825205a24b4c1011ed514564c88969079603b2031c0630a293e7e7678f8c984330843be8779183d3086610878119b13b8e7cf877d1dc53e7e60887811965145628a8f8d1f2f19247674f93a34646a27c6cf8d1f1f1dfc3c0877918553e367c6877d0f06339a7c6cc3d0ef630a27c2cf851f131e047554f8597361df45ac4f79806a00940b74f7391964caa7b8c13b06fd3d760158f5c9edf0d341844f678b3a00e27aec0f109fd3d6e44588ba9eb308c47a9c12f03dd3d36475882d110a0dfc39285ae9e8f10bca4d43c1886e0f0279ec82f0709281e0a28143140d24c630189309e7717d43058c469e6f00e41ba8f358b3e1cf2796c589265244d42d64f258d463c1e78386b29e471de45554f21821e1ee278fc57b263d1f663ec933c9e3b1ca43b74ecba6b2228228ac41305a2026c1aa8f1b09fe00ac2318f1d1e3e3c8428a8eca9e43440429b872f0afe4ad4a4b4f1f86aa3c6c04d80b50a3a03e488084330e5e525a78ec40108a13c6e2bb8efd8ab61c62031cefd00c53c3e6eb81d49e1b0d4c1844f0b80ba0c22784cf090efa1e0c66e4f0998661dec6114f07a6961b2a77ec64303d2436c31b406380c63bf2782cf050efa1e0c6534f0598121dec6084f0391a223243654eb99d722e2c3be8b509def120488e4c27984e1df48e84c279dee309a77ec6431df318dc39693429def1dec61d4ed1879e508a031c0630c863b3e2bd869893b70cb438c492fa3962e621a7ccdd0ef2336a031c2d503da104c0318ecf09ce13a404d834f13b63b444978038869f0b540f6841300c63b3c32184e709d2026c29b89db1da20d3c01c4eed80ce45fa773c5ff0c02319a13ac2750b653b8e3bc8c0e9dc32dfc3bc8b7c9a471de46194d1b86aa26ae20c845092cf04a40b849398bfe18042f58c54926317fc2f58a4a91c72b043bc8abe80c73b3c32184e709d2026c171841303da100c20082d50ede018c768803911c624be08d827f0611238e29b834f80c20d3c18440638e52140400e806f00e205c41e38ee10a26259c4d5807300e201b40318d1b1a4624bc0a289391262238c1e780ec9a47352c69f8d411a6e350c67c822f00920c6c2a480fd22e5346e038806f1a46346468d8d1d028a0e7c498496792ce1de44b04ee19eba14da4d5c77f1355238e038806f00da238c4988d091a060e7c67d4ecf89ce145c7674edd994a1de46534edb959a3b5e3bc8ace9dab2e24769c77917153b4616881eb01f13b3e17a8ecba4261c6275dc77914453ae63c18eac9d6b17fc3008b669d67357c3458dbc9d5b2d64755c77916b5) (q (ReplayFast.packedGroup 6 0x22dca2e8afa952b1ba489b49b7813e1ba437380cf09aa2a544db4add86b62a5e1f88454952b2a543518add090631fc54d8a9715c34dcc7924add952a1b9c5b98b6f1e4a232445b945d16b92a563738b6d17222e3454a8f25014223344398b64936f027c37486e709aa2b8456e84830dd22b843518ae32891033e3b480cf136d3b3e5b9877916e12d96287847d16c92566351827112b111161b187530f31027e222809f0c863b3c76e4ed186c60df24edd4270709111604f8643088a233c7678951902a3d92467c41503d2233a222c09f0c8611144a8864319ea1dec7678ce292a31de43bf8ecf19c91bd6480895c888b111404f902b0c8625444ed8f3d1da209c476786a3028a41443bd86f517a5414635186f517c5413621d8f8c9e7b051426a8ed104e23cf47cf50378d4650a279ed465272210bc39482c712024cac4ae88c907923cf2768cecf03f5276e3218ecf1a95254632184d50f021de43bf90370d4625444ed82711da21bb44acc6c712b22322768c6a3028a50a47688baf17aa15ec7f349db8c863b3c59049518d461dfc3bc87810c86139c04d895104e2256426a88c926560b1c9c88f9e92a3190c57c895113b62c8281bcecf19b940ae32190230c8640aa818d45d168d40ae7678fc4a0471de43bf8ecf1715406e5cd86ef1725405e1ae923693b74e4447c857b28d607ac91289db01f13f967f28b5a95cf0ba49954ae395c62b9a808c36307960df2805c363079609c41be4ffb8a1e513435b450d8906028443a442b8a1e5134a2d409f88561fa404f88e3013e14346588779195d143604f842b088a13547fd8b7d19521a8c587827118ee02844ac881710de2324178850d0d8e0cdc803c563200b1bb438c500180b203127fdcee30ef24e445bf8b1119562f147fbc6a304e23fce1b18fb7879e50f204fc42b0fd2027c7db8ad90ef22b5a7dbc44508561fa404f89a709aa3edc5448fd1156a2b4435182710906267c45988bb118a21cc363850b0dda158c7f3c35b0e313ede3f48f230ef24e445458ab715a62a74138836317a30f3c4e5d36d133d26a61b183cf06f9269e54d877915311fa632284151351027e222842b013e24bc0a284d5134e324459580a113961df43bd8fb7272233ac138848310ea143c31f886f17a220bc3f44fb7984e30bc31f848310e9272e0a28ced0906272c43a93910c7e309a717c46f28e9269e0a287791f26324c67693910906272a2c5c35b1df9027e717842b088a13547db809f0b161dec4d3863f1fce02847ea8cda9fcf1dec64149a7888a10ac717809f09aa3edc0a289a701423f5443a847d18cd269e2158c890d4609c47e59391177a1bd61b194290705162e04f84d5088a10ac7178fb7192a02847ea8cee813f1354222842b1c5e3edc04f863f03f72cbc3bd8b1e813f11142158e2f09aa3edc58481451fce2c8c351848310ea023404f8ff32722103ca328aeb134e1cbc1b1874f03b2101421191c906fe20c4415883310e2232c41b87990fd6222c28586c70746161c2c581fb0b66150437a821f034e21527f9c77d088a2bda7f3c445165d21d60a2850f10de21d43f287ed0b624cf42c281d90c6d3ede0a2877f0f021de47b18fb501423f5466e863f1f6d3f5613884831fa93ede0a28c332722103c5ec89a71da2076499f88329f6b301464593910d4609c4a148b189ec71de43c0814515f22c9458593910d46120c57694bd1da13c9635486ef0d8d38be717844509aa2e3c5b88ae518ff1a8c63f4ed78142143a769c77f1da538be22284d5128a1a8c3bc8ae716e631fe05084830a1e3d8c43749458ef22e42067c0cf1fe5233e31b87858e5a1dba215c42b119e25147718785157d25163bc8ee30f0a2b02467c42b088a0b1c26a868d128a32bc16384d519524cac467881d18fd386e588877b161931fe5878c77159309c405082ee928b135422282c708562df4346c68d128a257e3bc8cb0928b1de463c8b1112be32aa346c77916fd10ae22282c709aa3ed421587850d1a2b5c3c2894515312a46569877b1591251655a8ad11fce2a22346cfb50f0a10ac222868d0ef22b623c2c64503d2519439686368d1b0b1c26a868d0f0a18fc32288158efe3b5a3c2d4650e5a18dc0f4877915162adc7f38ad28d1b0b1c346864515211a36a32872d0c6e07a4548442b9f6a111440a8945019e111c48082c71f7213540f881710856386c0a2878518fe18fc315868d11f2320424189cb0ef62c7413880a11c5d272e59689cb01424d9c4184c8199021dec6494c7fa8ca2cac7928c9093972cb44e58be0960b20d41c14785828a0b1c26a87850c7e18ac47c868d2656232441788b7160a2eee241945a960b2c643bd8bbb13962c1258ccb0b177e272e13887e986c60e0a3b9cc830ef63252346c09b09aa31fc346877b13962c640508e8b0ee61dc473f8e8d086210cc2ad80f88d1b3fec59280a11d161a3434487e903fd352e677877b19b531fe63f877b19151e1621d82c728ca3edc3968d431a6e352c68c932b0c6e01ac2a4808d119e076420087ed03f634fc34680ff04461dcc18d87849f6f51945918c891e4b028468c4e1b972e13545728b8f1f6e2dc2215c0cf12020b1c7dc84d51e4a0514215877f0ef22cb46498ff719c923e6207836d085e101a215c145058e1dfc3bc8ffb26562324467882f116e1fb440e8ed11c36) (ReplayFast.packedGroup 6 0x2c845ea86a304e23eda792c73f0dce1934a324f1f86da384a783c02b1e3e13ec78380629e3f00ac0318e9d1f193c1e7c6864722a932ee32e8cba9e031ce42024e9d8c9a386e342869898f320bc45b838318f21ada70ac363027e0f3489581fc99db1de454d402b8056018c320873f28ca1b9c64f4ca3a1a61d8264fc6410b2a16e49b28c9388c6017c2494c87980a028457c4c8188ea16e263fc3cb15d5276e4ed93c48057018c01586411f3d00ae03185950c8218dc7c6915509f200dc01580251f4931e623a813b0b7d31d61b68435080931966738f2519bd2e3609d936492bf19042ca861b80c201742df409f8f023032031c063013e32bc04f806312bd027e031809f1f2e3b7204fcb8d00c6027c27d84fd01ee039c2a7855b006e00d40128c23050a0b840608ee10c3632cc6548c77161e09c476e9457157e028476387711d91186e2a7855b27223b840738c2301820a1407a87791dba327c6558c7916222f14a2b86a304e20d8c1e7874903de2b041be80a110563a74763861b0f31308e3749332971b018c7714b87887210125bdc36d08192de61a8830896df2b9ca2d4b6d8b0e2d96240945d15cf50bc45d4ae389062b8a56bc3d714211a263bf87811845018e04f80630ed21b9c27d854f0d2a1a224acc8711196267c573850e8d131a3403186e9013e1b9c27d80f709fa00dc1708689163a3e343bc877b2722352c3b981fb199a2f4c351848304e216241b1874f12b11a2627d80f709fa00dc1708025050a118c2a78b1d1f1a034c9c88ad719ce3254597848304e240a4344902495af1a8c3bf8b21199e32145ea82710b12120c1b1874912b345649e240d399de033e3bf8cdc80c7033c03180d3013e1a144ac877928ae2b5a548c1430b5d2566a2b8ad881a71a34031c0cf013e018c06986851522034c34284fb09fa3bf401b802508c60a144ac8b6d06b62dbc3be8fcf15ee3f2c5b28c3096df32546778b2f16ca2b6a5b6c35b0f021de47f68af9180a30cc5b2c4150c96120c1388d710edd2566a2b89a681a7254420a8b1d01a619443b789590a9e437c27f8037004a0a145b281fb1a9609c46b8848116d731cc3bd8c6096cb1de43bf8cdd18c62c8413884811ae1256658e8f8d09aa25643768fe692b32d940fd89591a952d963bc877f19ba256459040d381a63e325aec6890ee2339a58eced31f89018e067809f00c60d547c686851633515c7f64b0799de2b7e3be8c3080c7027c77e806309f51a162a786849597018424a4ab583b20b1c205451d89064d82031c51d00c65112543c78118091a368e987791e8d033e04f80cf150e07c44978145156a1de43bd8b2b19d6338c7cb84fb09fa1a346484ab5819e027c543892f028a07c46768b2d19ea1dfc6728f9709f613f4649868d81ce00d401284630906028406181711d011a162bd84fa8a1b07dc28740cf819e2a1c7cb868d0a1a1a143bd81fb1a9609c4571848118c11a1604f80cf150e3e5c346850d028a135466c81fb1a96339c13886a30d6a162445988bb2266222c30f86850b5d2a4e2408bf49523192434a40cf950e027c27d84fd01ee3bf401b803505c20d6c2a780f501ee07c4067876d0d2a3e32543c1f1013e147427d83511df91a36286809f0d1a2a1c7cb877f0ef23374590827115c612046314a878f021de40a284d509f613f407b8efd006e0b847b18fb501423f541ad8c328d1b07c404f84d50826147427d84fd01ee03d42a7855b006a4ccc06782c71f8d162e17084048a1b07c404f850d0b1614747c2868d1fce15ec7e2468d83e2156c3468fc4936f0504511468d89fe00943248f1f28d602f22c5c09f01a63e12286c09f0ef21dfc7c28b8b01a6192481140d38b1613ea067c1ef1f7e102204fc50d013e033c658877b1c2a328a067c09f0dd21b9c067850d01a62b043bd8e151575034e069809f0a1a135434689b70d462a1c1388a9101423fec23f8c4c95231b9c63c877b1c2a31d2543c6e91c2a386a4dbccab0ef63854650468d81a6143404f86e70dd21354771877919562c4435182710d1a4e447f98bc48d1b0b1c34640d3813e1ba437380cf0a1a034c26a8adf16d62dec5498b7f16f20284351848f16be11fc2878f0110da1dc4a234875858e4caa286c09f0dce1ba426a80cf136e143456c877b1c2a2b2a286c6e70ed22a1c54888750a1a38546404a95879a181c1c048758dce1da464380a110ea11f46324a918dd22cb43bd8e1516392a1e5cc877b1c2a2e1a4dbc09f0dd21b9c06784d5136e2a1c54a8a9104e2120c4cf8ae3117621cc28585630ed21a544a84a91813e1ba437380cf156a38545484ab7a81616ca55aca95136e2a1c04f876909aa028443a847d156a1de46334ab5813e1da44db8a87152a1354050887508fa31a254ac09f0dd21b9c0678a95156e1de455a4a95936e2a1c04f86e7152a2c1c1388ae309022c6258dc5870f312c663bc86e718852c1e3bc8c88952b051437386e9191609c454a8c9495c70514570cfeb27892a5635184d50f02301435a88b3117a231441a932b16320b1c9c84a87936e027c37486e7019e2a1a545cfdb11752a1e37484d5152a1a8c5718483160e2a1c5708a8a960f120c374876909aa2c1c3bd8bbb116622ec46288731e4a142c9a88b1a960f1b9c37484d5165e120c3518f63058e3c1a571c6e70dd22c1c5858f251192))))) (q (q (q (ReplayFast.packedGroup 6 0x19c658f827119c61a8c4ec8ce7082a07a475a88f9081644547838c8317a62404135899f06c61d3c65e8b1b116509b648a81fa84d710540f4840b04d600dc20384330c8a250c2cd86710c7609b48a684f8922b3e3476e8603082a3f5c1b0872f06da2c74346877b04e249343b98483133e22ec45e888b106a3fa41be814315ba24527ebcf8d1dba180c82c8b1d0d1a1dec1388fd716ba40945f188f903b244ec3b9912f20f144ee47c81e127222404926907f8e521bd41e350259fae2d743bd8603163a3e3476e841522762b7454146918d2235da7ebc4151f1a3b740f48645222a3c1c01180371d6a1dcc24b90d5090640943488fd69d6b10540f4840b1e0e09ac480840708664454811914d249a09b439693011f8925663ab83e92291180e76e84150e823e3434681fb0d46180c9268c830906432c88e84db1d6a07644ac907ea1970d9c3a0841503d23764865840a8c070d9c7c683ed0d1a1d0476e84150ef649f466c8a83249a180c64a5289a49a320c83f912fa25e267a29bc6e70a6d419e1b383ed20b21054833527d86ce10540f49115221d419e9c8842f07be24047b2875720cd49d68ec856c92b3227c45088b712b13ad61b3906b19c6102c88a82c707221b2c09d88c90fca3ad27adc483133e3d6c26e526990861eb27d1cfa30d910e1e18683869e930d8c1e78f48a4cf0d8c1e794bea4bf0f9c7b2498f87de263a926c6e728f9224e3aa8892a48720c445c8c81278948dea0485b0a43b44bc9e2520da4ea0e0a901d159133d224e0bb8892a3a3474467251ed8286181ca0651eba84e4f12449c8930c41475e7ad93c4a3ab154c33b479f8f3e22ca573cae7133d474e06e88ab0cbd3d961b68f6512b947466678c8510ea329a82cc41500664162852c4152149472e1b183cd02860dfa8dbc3630eaa23428d4c1d90425469632792da8c07180c43a51a388ea1ada532c6590cb62992364c6a30d910bbe13882ef231a506a7e2c64503d210549a6863b01d23f128cfc27129ae0bbc8c6c81d117945fe138943e9127224c2e7517b8ab219da2d2c0370b4945b62d88f5b28b544ee1b183cd281d27de32781e913ed44de26d850a9e5b09c4768401b915e006a43ac4db09061374796888903b2232c43a840aa25f44cc459512ba5ca12ea893c48309ba447e7ad86b8a23b333c3bc8b5ca1eb0d8c2c4940ca1b7015c0b74c4782862ada2fbc7510b0e50c22f9c5f3188e17dc52450d5a6e20852853d0a718a617c452650d381ce19f2865c64503d210cca32944f01ce111c92889b88c1b183462650bd81ea160a1f6c3ed131d42ee2ac84faa16f167439e50b38a9e13ea858d15b10a5429e2f6860714cd17ce2f9860d14b1429685180e3289d428e205937f080d428621c912ca13b156427c509b88fa4472844c143282d42164388888a103050c528507f990641ac66690cd19c541e683c9329192a136c67a507b8b12433283cc58928012e861ec8ba0a0eb41d47da4b518c0218143048a4c967b2d441e98b3ca0eb180c3038c60a0db329c3058c4e9fe72f4c2ff8bb698133fcc604506b999a16246524eb58b6232925bbcb7716ce2e242ff8b7c96ef2ddc75a860b16bd2dde5b1860516ed3fce3058be697832f043028bb492df25bc5b38a5107ae2fca7daca77142b29442ff8a60942740445098a1507a628822e6cc1b17ea173461b40e981d23ed27e2c5590cf92cde5be8b4b07a62cda79dcfc51fe524e683689391e7641aa838d02b080909b6014826d05b603e2836d07520e241b283acc97194a17e462450718bde1814629506f94a61de45285023812e00bc7835011944a408c808506d98c217b465e506b993217cc62650698e861d243a28bdca0cf23e421781e103220ef2832c3bd0eb141862038409013240aa82ec09701321022525c60f0bea182c525505983ca3c1a82bd0570bfa18446295057949a17e4533505381ce19da828cb1523be2c4a815c37306ea00e210bc097012a085a814c7490e8e2e8a811c3d907960f5c5185011975a0f345214a25879e0f6c1ec8a249fe72f4c1e58c289fb70c841704bc78e8e1d245e342fd880a0bf439e4fd5829245741234fcf88c613e27e3c3db12293ede3278fb69ee316143928f710b7d0f1e217836d078e25741f381909f8b0f3c1ec8ba69f7f157c25d4fb581e608ec8964fad8b1a3eb237ac42f27221d5c1f286f49127224c44f4e1b8e861d245f0406380ae02f2015c0630056386c7da4e69a16242dc2608e689f6f05642e04fb581a61a327d2c6e926853d766758c39165633c45ef82712022509c9c44f4786920b1265ac65919693b26320937a81a7018c01580d31c37191c70d40d381a62c72763c6a919d1034e0158fa509f6156c2a780d318463e32069c02b1f4a13f401280371eba018c7a380d296bb33343bd8cd881a700ac7d284fd004a00dc14284fb01ce03042ad854f01a6352c3b9895103f602841388ec71d922d747614fa580c63e7e7928f8c9d3b197432c8cbc81a700ac74e84fb0a9e034c0318f6316393a76069802b00c63c9474e8eb89ecb24042024f078816101c19582e081a700ac0318f071e4a13ec2a780d31ec7191c34c40d39e4a13f401b80251eba034c7a3c64f02a53cf61e783db145d034e79284fb0a9e156c61184fd006e03dc170803501ea103c0f788f908160d843bc877f01a6) (q (ReplayFast.packedGroup 6 0x142e805940909b90fb61358415204627641f689ef133e3e4a1f6c50b07da276420a8ae7138621d45848c43090222441378271221e2dc24e1c4150a1627641f6826b12862b9c81189c3133f267c2bc858118ca07841a58b1b81f210c42284ae784d6250c20a8c81184221d43be8c028a170fb44ec826b12862c3c6578c77193a136c4ea85631dc6313423f850b10de22dc9e2826f04e2443c5be49438cce250a4cfc9d504d5258657b877d165d236e63988938efa2fca448d1d709b9188688b90268a2b14544b043ed93b22c6c4498bc707da331c6488cf519ae161c241865d0b5a220c899862103b231921f6c26b0c9610543518c8107da31940ec889110ea120c58a8cb715ce2e0a448c41518fa31ec5b8857d0cba1d3431088db113e2ef43f2842f12b6113c1f38a5687db09ac325841507da419c4488875090632dc2c385ad111222e4806899e912331f463d8a57177a19744484c8199b221d464a4bc784d6276420a8bc69127276458d8c99196632bc63b86a318ca07640f48c9d0afa197426d90cd113e2284465932b058e4e445e18893236e29841f68b7c98cb09ac59fc64b082a2cfa58dc4151dc62c6c6108f9310ea3f2a5e3c64b03d22cfe783802316252c6e20a81e91e0e008c20a826b0c9607a4589d0d50d392b9e2c3827115cd03a620a81e101d1236e8db8363113e236c310888b03b247042d748918b0e1d540bb88930b9e07644488213110a50da50fd18d05e12766135857b13ab192c34e45758c964e1433f85750d39272e073867e8eb710540f48407086210cc393c415204609ac0f48f07224a00a407c84e70cd226e237ac4811885145628a89768afb16242c68c98869f15f42ba80f884db193c2dd426b84d609b41a742ed9e7a2cfc1ea8a1e84db1dfc6a5826b8d1a1d6c136864f05da09ac1b683610e761bd43bc8b2117aa09c41e787268ee347ac1be475b84da193c35182ed04d60d9c1b0873b163e2e241388c7911923e347928c830eb6333426d8c648eb70bb4135836717121cec136864f163e0d84351827118f223240f4863b09aa3192136c6f504da0bb4135836d0e5e0d843bc8edd16422f549268271079e272c64246f584d60d9c58e42ed85da1a321e3c2711fe24f12176c77f05da09b4135836d06ce3202176c26d0c9e1a8c135836d06c21cec20a8fc5078e2bac5898b150eaa195c2c688dd11a2224444f912320a20bb450843c7882a09ac1b0836706da1a8c1368f8d0e763f141e3864f04e231e444f877b16ba33248628f2509b61dca1e3c64f16862e043aa8b830cae163446e88d11122227c89191df14420bb60ec8159042509ae346826b1f1a2c6c32789d505da1a8c1e387790dea164c8a08a79223a2c841ed8f2504e2376c64288c909b61b2c163939117aa0d8c393d24306f91bd61e387790d460bb41358f8d16361c9c37a8b208e4f4e4447c82c703b232fc88e8f250b1a321426d8ecb21991bd64ea8271078e1a8c176826b1f1a2c6c5e38779197e44745ea858d24cd0f1e351826b1f1a2c6c32789d505da105458f8ccd04e20f1c2c98ce71e4a320c26d872718f20d8c37a8bd28e4f227c46486cb0d8e0b1c3b88fbd08150f1e4ea82ed163e09c41358f8d163633343518cbd0b1a1c9c5e98755078d1c9e176826b1f1a2c6c6668cbd0b1a4e4447c82c703b2339c74e8f250c42320c45084db1ee50f1e20a83630e4e20d41be83cd15ba29da135c68d04da275417684150d463e341e3826b0ef23b7488e875b16422764304858904e229e49338fd717a909ae1e38f8d04da0bb4135877913b10f1e7c686a304da27541769059082a329c3bc8edd223a4744590924d0b1209c439483c70dea2f547a4c7491e910f1e1368cbf0e8e499c5ea939111f224041e34ca79f1a1a8c13689d505da07a413588f91f8a2f1c2c287791e922f524eccca70bde32fa4eac9d50ef2276258dc26b1635276681282ed171610540b289d9071940964ea82ed082a329c5c58f8d0e820fb49268a79219618248e8500d84de443a7f4c48b0b7d275617689d5171127661f58f8c93ab0bb420a826d02ca0e4432789d520462762176c77f05d93f5e217875724bd3e0644087f8878f07841e3460387ca470a176c60304da0bb47c686f519031dec2c991410c9e2f8c5418b9b19ea2cbc1b183cd0d4609c41be88311172320435b4eb5987a0f5c5414ddb916e20bc1c2837d02761c8c8d185be85db376c30184151f1a3ad4217939111f20b1c0ec877b19922e6c59791df04e2228440c82ed066e473a75ac77b1f1a376c3019059082a3ad45cd81d91992477c44f8cf50b1a1a8c8db8be29d6b186488a8407081619d46648b9b19ea2cbc5f184331202195c2c686a304e20d8c3aa8197201a1c9c7c0883507360df26edcf8d1bb62d74135c415204607a488a8f07081624041354ddb8ef609b458d8cd899c7307c1e58bcc963716547e246038c0610540b2838d07d610540b283910c9e408c6ed89d9850209e486485ba8ce309e414080388c071dfc136cd4b082a3b74301826d19ce338c58f8b890d4609c4338873b0e5e0db45e9877d185249344ec8c8320d6267c0f486450c7622cc26a88c518c919c61368b1f0c062e241388ce30d46339c76e841520b23e34338906b13b22f4c47c81d903c24a249c8890120fd27661b1874f0e4e245641a91c906f9) (ReplayFast.packedGroup 6 0xdbc82b4b6f8aa619f20f3c1e716dd415e2cd9460a0a3038c85e502584620642811cb9d07aa28d26f1c0491bc540861b3838ca03708c4097818ea017118c01c4f39a0163ce4a728dfca01b04840be500b9ffe38340d78f7a9fff066c0ce8e209f933ffc72a90771ec249947e44ecb82263b2a7fec77914cd3fde36282ca9fe711bc27b4bc187860efc11b819097632f043058bb09397038c4e54ff18402075a7f2c55d09693f5e2e58e109f8b178c49c43c5878a0ef25d0c6450b46079c5d08fbda13a18ea5d0c645174218dc27c81e721f12ed60f1863697632ec45da8601176d3ed6090821f10a93dce75281cc9497292c82b4f5d87863d6e099873c9e6b1d5c79a4f4982a200e279ecaff0c022bf270dc36906d600e21b7c36f1c353b2ea4387189d6b016c9234ea996022c7c2ff8b0e9d4308e40ea4e1b86e200e26edc5530b05183e6ed8a490c1e31226edc6090c02293267ac0691ff9331e32d8cb68c1b41d47da860d19492d5e7f28b5694e31d5c2cf83710e79299e5388a6720d932fe3b7864b1f19329e3ab9148992302eca154c8183120ef263dc1570725319639d83be942731945098eb5173531965228c3d07b62d6a509c3d9142530267f98bc297f72fec5f98c0f0bfe30a25fdcc090c0a18045f54a7198e632cc2ff8ce694cf18143008c6294cb10f421f8fee92632994538865d14cd17ce49885f297a329d432b8a6e8f7b01ac3de4bcf825604b439e4bc78dca1dba5dcc65125fd2e863228634973309547504b6f8b4618da58dc6e508422c5e325876e957b46d43f74a2588624ad22f8ca250be2181c2f68a6e944b326c53185fb189d17c662b85f114a5054e5fa85f9183503a60a980e90c0e17c462a4a0b8af61a724cccbf507b22da2448cba1079e2cda38ac7150c0a1824505471595fa184450643ed97ce17e46034153993229842fd8c4c81d329442f68a6c81a70fb40698153112209ac325873f082a1dbca1085930d3a1a5c2dc85790b021c5407494d5163522465b7826b0c961cfc20a876f0b2a07a44cc8b850426513c1b9837528e627b20a9c15307d915d65a283d51445054e135864b0e7e10543b7869d0d2e148c07485b90b2a164c2ba40d387da09ac325815301a61cec1b685bb02b2289458b48758bce4b142f040d382a621d41f6873f04d610549268999162e1de43c08f931842301406984db16de450444883f3157a4262069d0bb01a52e5e5d58a4102ee305a512ca250ef21e047c98baf1663245457c4b1790ea3e12448c73f04d64934325941f0b261d5c0b188910b712bd63519452957b192c1e48a252282056458b93990425284e5ad83dd1445252e50983dd07aa2cc2383c2c715e9054e43a83ed0e7e09ac325924d0e0e1cec1b0837306da16ec2dc813b02b2058c23a828507e62644810894b157a054c84c8b8517322cac1388b969733136c5c183c716292e160f4863a8e0f0fb439f826b249a192c5c2941f0b26058c2dc87070eae224623284928e0f21d41f6873f04d649345c2941f0c96164c2dc8475027645044cc9059082a408c3b783f313221a5c34e8ff50a2a03a4342870724824cb40c79099213e391c18588911f22024c80d854711fa276a5c2c3ed0e7e49344cc8b6f84d6192c34b869d01d22cb62bc867e933309ac20a859503d23c1c01b8998962f05640e84b11a43a43324ccc64b13324df431d4af589aa1b2a576c0e501c610e2574cb2704e22e4a55ecb0904e22dc2549c5031d5127be23084b6938715e42c093c2932340444c8499f8d461b1a4c8ca1316b20f445a148919eba2e5a43ac3ed082a0d9c0b2839105720e323adc0ed13210fb643a899f11221d6c1f68e1b0ef22e645968be104e20d8c1e78abc91232ba443a475b84d60fb432584150ef21d6c1b0872f06ce0db43b7924d13862bd44488aed179e2d145e38bbe91232c442c489ef15251d6e1f6877910ea267c574875b15ea2c5c5768bcf168a09c4448848117712c5e588858913de2dbc2408b6896232c5c5c28271079e0d8c3b8848118b92bd65bf8bc51fee2c42574c41507d52b9e4758760952716243518b4515262dca4cfc4150c0710bc301475b83d21d6c63243eb87d6471a43acf9310ea0db41b3872f06c20fb43518ee30f0249344cf8ae715ea16244f78ae9173e2f1e1388f5a95eb2bd45d28bfb04e22f42573cb4f16622d242c48a938e9250ca4cfc26b0c961cbc20a876f249a267a43acf9307da1e041f688750ef22be243ac3ed1dc621d45e3877918423e141388a93112121d63c0826b0e82493432584150ede2b9c3bc8c2110ea3012573c41503d244541c583e121492af655e837c93df1a8c7a4491586c645fa285c67107150fb6135864b082a0fb41b0872f06ce0db4926876f0a1627bc4e18ae718f62cac6488cd704e2120c26e8915111931ee3518c7b0b121bd4448943104e22cbc3a78aea8deb120c37a4c7b962a31f4138848323921dc2573cb71172e2d0c5c18b9b09061a8c2c4874f286127be135864b082a2c3c6578c7716fa09c435189c3193a136c626847f078e3fec09d91be9387192c0f49131289d142e135864b0e5e10543b7924d06da0d9c4cf93c91f0a142c610896104e222442418fca8a172cac6488cd717be30e4241850a933f0db439d826b0c9610540f4934d0c7619ac04d90a101ca513a1c0c1430701))) (q (ReplayFast.packedGroup 6 0x4ec3b287670e7e1d0410b9439135d50363978767203d502e394872d00de01cc2f354018efa33229f9c77b19e529662478d0a94031cfc3a08a1d1402051452c449d809612725e8c73f0e82301c5a68145154124c64988bd114f10bf6201871305f94fbe09489a4a5cf1cfc21092e688df11bc31684fea517008c94553ed80ae03125a7cb4f00714fa627689b8a02b08d480a53e58d1609229eec065020e0c3406e51e788820c448f353db8b264f663ab81890bcd4f5639f86410edd3f56090821f1fa94f2631f864b03dd4b0632792c0a0e7013c839537180b24dc29a4c59326911e7e2c486a309061acc26d879ea78f507c32393b980be16e27d7c58d28313a8e9dc8ea303ee3eba9e1c7830ae54efe094812d0c6d4eee32785bea5a70f8496952df8af64b7a9dcc1f91d454eb63bc8a4498cb1ccc632518fa31e13423cbc54b0f2d4e9e2e48c7aa74b088408687c2a747154425c539d8c9a1702757c7250ba13a8e75781f31d454e4e11c84fb09f2199c01a8196a21f09542a5910ea72327944a7827112c93dfe020807a9c0b1fd441241a59efe38140d381a51c8d38167bf8e05037e38327bfc1bd0376068c7c84e039c0606f40d18f8a9c074e447014e019c0206f47bf5391834e38fa700ce2b034e3802250c06b094222c29c1c03109251c4632387110d394dfe01e80a2a6fb1de453e537b824a05f29b9c4630925324e2898c92a6db106c10a52558ab218c4a41424da4aa09329b3c55929054d86a0f8647047216ec2cc8190a6bf191c34b53598c3207ba233c46709254d5e2e48612867f0c4419f5355807a01ea5d9c7490e8e2eca9a8d41f0c8e075c34b81cf0b760f9c11c8133032d3f3e2a78fcea6970284508533f80424cfa9a3c23903293cce0d881b51e654d0e1da83ab08a54d063ee87f0901b094c172880c901739ec73a880b1cf14cfe01a8492a3b7087c8ed817aa677066c0d28e7ca6730c341a053378c8e282a427c84f0f6d438e11c90e2a52704349495025825e4092886c05122194cd6028816ea6674c9c254931f80264c6e00c9152a55b130c956531788c6427298ac54d0df9113620c844ca62349cc16242118dd20842985c4ed26454c260938192a60f050ca5651558cd2455431a4b35a60e2e7c1ec8b34a60f0f4c1e78b48a60b0514a1152f583120752584d2f516114c0e20d8adca60314ec2b752ff80c20a1297ec41107214bee0b29392a5eb1de458552f18ab213da966c73b0e6a1792965c65f03ba1f7445452c1a19216e295bcefd0dfe1b5a95ac76d0b754a9627a8634a53f167c2f3518b8d4622e4465918b0d694a6e030900aa52f1ba4a32528d8c3a3eca944cbdb186a0f2c5c9512d882a101c3978409013251f437186eb22594a1e087856ea4fb08040f7520780ca481a414c10f067a15bc4408828a4cf00fc09181f3020a07742f8807aa01b08b42e3900ca4cb1524a4a525f8a7a1724a4a5239823201b411d9238a48f026419480f8a487150c22e84a6a43b048c10e81dca417133428392caa3d71a1c1118e44a3bf04bc4d247c7807e1f1a8ebc22d250d127622c84bf0b561212014c1150a9e145c05f802509ed0076038806d003a00a41ad849c9233190448c4f7f83463dfa843c39f210d4746083807ca39f01c4037836d07853d5e07e8f56a3830a2c35f51bf8daa13e2122c105048a46bc03d51b78c9e44820e1c109021a070a8d1d3a700f9462e364826f058e0c0a8bcc413266945968a682d91e0145363729336a2770cb4134949aa1f310741b283e307193a5629e8e949c9b0c4c7264e29873638a263dc19b21f12ee605d8bb8882f107c63d43eb882e0faa5c2c645170944be3279340926708ec499478d88261e32486c1011219270607f89c082e718fc0b941e78c8a079a810c411204108fe411823e84e703f4139496980d625a2892c1a12415448e03494daa23b019c8bc511784424c424d1c30f22c914c60a089a28a5f14c43b4852e85271aec9f3918f0525443e35d918b01dd43e610f900ca1ab132c021807aa197068c74a84c521fa236400b8005277d38460478e1080a7014c8a14353a0c609aa1a2c353068a03e2862c6470d3942f60288088a177107413e838aa16f10743b7449180be12425d5c7811755074e0c481d29e1b02c478650a5812a026c29a4f35812e026c31d4ba58316179c7f285e4969f0dbc79a4b45968a2ebc1e78b5a96772cec5d28b4ea143060c1e14ba5879e2e9259dc3d907a62cea84fc7330e6a04e284ccbe3187a0f2c5cd5073822203025f8cbf11f093fe66648c730bda32ca532ca6520e6110c7fc50118ef2284a599c3d907a62cca5f8c7790f020f3c5d74b3d9e762cf25d8cb7717f60f2c5d849919322252e808894a968b0f4c1ec8b449123224459b4bef97de1bbc5f84c3b986e1aa461d45f18fba1e8a074c0e90ef217c283fc6050bde315a83cc41b261d41d62c485b0a0cf1df48338ee2a0db1df45334c09830e07525d8cbb118113a7610c821502524ed2663ce9d198e33320f2c03903ca4182835c757216d419e5f985ed18313c6638086d887db0fb42f7860517d105ce33381729c2f1de43c08a449beb06d470b8f191be9418e20a8b16a0b3128c664501f812e0264205500b8136402a80ac23b080d3b7e76f90631dd20ba480f4edfa02a0b941758edea02b3b141739014a0af) (q (ReplayFast.packedGroup 6 0x2396472922f1c3d249e6ef8e2305d638d23c3c41305ea0c94205823301f11a4601c81ed20c1125e27386690c690bee16c84130f1a051e1838113017d04f60a3876702760f2422a84970d220f640dc813d06f60f3c17d8bd10e7e301c60a8be9090235e46dd87670eca086402c873f0e82123c24a938f006e031a17dc7670792115423d82fb0efe2e9a348c49706f604f41e4813b0eca1d9c39f87630e821e1c0a38455183230c4607847b028a30a4554821917e6120417d869100b2249c6dc936f092a00dc0638c91091d249e3b387650432016439f8455181e30c45f984810e82159c601938f018e0aec0198037039a3a9424a8eb28d231a446ac4147827a051c1e4813b124d051e0a384968f0f125c0a3878702760f2409e89278566075a3c3c1b9239d1a9e39f8d93247a365224bc47b0e822c7223dc7650d390bee394872f2292062415781cc83630bd48ba413d837204f40d88d66827b04f41e4876705f6115451542fb9406286c09e414786f606e46bc413d83721d0486a8a2106f6366417d8147027a0ad46bb42fb856635e20a3c2b51a0104f686a874114420dec6cc91e5021a1d9c09d87650e82288483f82190e7e298409e8147124e24ac53d81b905f6132c23d84832346295c127938f018e35e217dc74114421cfc530814700f21e8419b876702761d9483f8219013a04f4493892b14f6125c3c386a7231a28449c782fb091e35c224bc3370ece1d9410c809d14f61cfc22b86a5231a28449c782fb016e125c6b8518d85e2463435b51e5856a35626ccc7670e82435451083c9037211546cc91cf9ace110c6cd50d5836206e46b3507fa81e050c0a28a049b331cfc5218143181d35768f288d294bf1df45414a2b8e82404250dc7790e82288a50bc3cb176d28563bc8c1a940706e41bd82b51af128062628dc493f304240838d98934335dc38b8d6c8523094414848918a22513435c45318e460df210bc851112906e60dc82170b5614c40a188910ef206e410b85ab0a62050c448860514a5224639f8a15112124a69049242912329b43b28a7711221a7439f857b091e1c2c6df4891950622443be8a4291231bb428a89290eca1cac3b1835b0e321a5ca0c85810cde4ebc53f86d90dde2a02298d42f0e8218143048a168373085c39f81b914c61cfc3bc8a60837306e410b813b036606dc298927319fd14c63b28767043106e610b873f112214c40dc81b31402503c30889a1027e2ab24d0c7411aba0f947c24531842e1cfc3a089a113f214c450d49f9842e268439f81452796503a4d0c73f0e8227fc50289f90ef2281a448c2170e7e22445008a03028a2682506d1590d65280e50087410a6227e2500c7410c12050c0a08a989123085c39f8741140622445008a1a94071cfc4ff8a01837206cc0db8d5d058633fa448c217281e1cfc3a08a03027e28ac1e7836311220b0c15c82bf0e7e29243058a5b14be1a84500871504e252ea500c73f14921d9c3b18309013a28042478a5508fe514c68588bb099e21cc2884a018eca282a448c2170e7e04fc515940f079e22443a08a030ece1d8c5008d0705760b046b78271141a49cc1844a018e7e292426384cd0c1636946d18a5b08c2145425a48918e7e1d0450088910c122ae409f8b74a0cf04ec0eb501f899a133c6dc4f538f5e255278cc525091d363e904807e98bf21444234b378a4a4c82599c6a108892cb608192430a0a4c724c3c10921a922463a09446842f1d9c56e82168ffb224459b8bc30796303a342c7650cde1a5a28ac7650cda15e434a42ef8e561d8c78c4217930e502c10b943918be04ec39787670ec61d0480f8407080a0b1c596866f0cda199c07c9225065a0b7416887190d0a15ec6c7943d0bb63d4c987809d20e6075c1e487fd0a2a1de46338c6f16ce0bbc5804b2d8eca1a5a4ccc697165a1a724c3c9870ef21cfc83349878e7e332483f8c9a842f085c1f48729239e50e4a2a87650e5e1d9c21a89c30d39085ea1c94550e561cbc3b3873f0ec61d0410b8987112216ac30289990872428c200834906661c6436c857b091e36fc5998bee930f50e4a2a940d130e4e4aa2ac765289308ec34b498781da502c4c35393827650f410b94390eca1a5ca1c8c5f0ef24e4c3fed2a10ff94e4e958872b0ec6156496793af06921b6438c857b27251ff6a1c81990e7e363c28a8c4f0b5636dc6da8da324860b0c15f885b1a16364c3d587fc9b1f1d9439f8a0b091d145628a8db51b46131c1618d0a8a2b12fc2668da50586343210bd43918be04ec3b2872b0e7e1d8c3a082170a2a1a5c34e92b1047615e42bd932d275e123c197943d0db24a849c98d8f0b561cfc7714d8f8ec61cac36c8d8f1b0a36dc6da8dbf0d8a1aec678544797021cfc64c943f828a2b12a1ec1cf05860742a1ccf8d0ece2b72a1bcacd028a329262fcc5f0eca44c2773c7410e7e2ddc754827119b732a47738cda98bf50dc62f4ca18c0a328262fc0870276075c3a0873f16ee1d943b38c5f194a336c2d58145159a086405880b305723aa424782711ae1317e39f876715ba1e0c5fd41d387d2074a625cc5f1dce312aa1bc73f0ece2b743c08bfa9943182c650543380aa48f2a18c73f247950be3a08a210c0e2d9aa15ca770ef62a0aa0cc76723f5505e510827114f5503e39f874116fa298409f8abe935f2afc0a18a98842f) (ReplayFast.packedGroup 6 0x46c400a8294a967003c00894b2a217043c185832f065639dc73c930d1cea1344885940ea9ab0c2c19183251cee39fc12a839f052a1f4ca3c54cba97e092aa61c21f0442530673783b51cfd3d6e0988f5aa433094c18a828ea2bf457c03e50bd822e37540208e7302363a1c07d80e5043e068ca608e77243214ec29e94c31d0a3a0c14d84b3072a170c03c91612179486607d81171baa046c7438e73298239dc0d1821f0082024407380e51a32486474194cb05360e5403c88fd0f420c5c3e68e7f02fe0ebc1db85c32255486673981171baa068c08d8e8701f6039c07184c52196172c7bf85c31d161eac44092190cf9532e01b80e70969530e68c853b0a7a14fc7428e831d16099425954c18122068c10f831525aa23f49258f2f072a14fc2a08e7d1cfe3a2c746844b8896254aa5fc1990346063c73742c9861a0b22a35c5c30b9651aaa5cc5db1d1543a629f90e8a96b06f48fa4d7784761b546bb867ea96301b408b80f8a95b477c9e5c415261d37ce0c4818300ea038c6f9522984420c44458480381220c5c8ca43ad90060eb24d1c30f062a39ec9148e789007062468c89a31d0e200c73f83b107725294741854b24720ccc74649a3831214f429d8e8309663a121d6c1890a7234640eb83ad074a0ea473f88031d0e14f49e548038312060c0c28803023237ca401c189030a01bc0cc83951d1234644018dd503ae0eac1d683a51cee268c74194a5a5ca43724d1c0cd01b614e426385430a963a14746809b01f20cb473c8255051a457c8fa48039ce606240c1818500de06641ca80d90a72072473e843f27463a0c2a185490a963a147458e8d013603e4198832d064e39dc73c8e7b04aa268c40181f1134a39c2a51c46921b94e8623293a0a94301c468c91f300f239d401d825b008600e42328e80a937070474454959cfa0eac73747bfa21e04341608e7b0f7e21ec8308e88a9230ed473b548d847206423dfd47b2322490c2e191b10f7e088410f821d1cfe39bc7389399072a0ed473b86f929030aec73a47bfa8f601ac049853b021a22c440f947b05861efc73e547b861e5182a37c30f0a7a01ac08785610ab63a2c74280931ce6088c8ca9191221e51baa3ac443049551ce8878e7b021e010403e87a110a2473c74685610ab63a2c742946fa81a490aa35c1971cdd48e62a492391d15519e1578dd490b3399c35d885922ae524aa31c2c11cf551861578e76a8ab17247445447a81a3a2aa1cc10900f950be196855b0daa13e427d80370c563e94170540f85ca0cf2a06c5c51d114f2e8958e8288df15642374f5f81223d7a9e1ce792727100473853638122024c73c8e850a9e4eba98ec01901dd4c3697c93018576375297cc10f063a49de26287969f9f144c7e752398a8614f47428e87013648e2917c22f044e3a2c3188e70a42b39bc9de9214a413087c10e8e6f1ce2477c3c5c4150f15479622e8e8508b23a0400b80130626043c29e806b0f8603743dc88810fc214042b9868123ca3a2c9b3885d0c32077c73851e5821e15cc3418e88a39f39ec189810f098a1e5c73b853d054639d4020807d0f521eac413888127860d02887c4c31d11128611b84a1031e008474484c3098e3a1c8708dd48943023c11b806f215e39f47be8dd51d1239cc261821d1d0e046415d855305824ebc73a82af1cf639e41728e77061e042c71e84d10942207a857c1c91feb37547bec4c71d113dee1998df524413dde739821d044608847388e8b1cfe406c9cc81990392170c2ed8dd51d123a0c2638f7723221e94a504f77880239e440788231eee39dc14f82a51cea39ec12982c985ca0b227bbd3990bb6100473c8e83203607246ea8e89098e170c0cc8f771d1a254c21d844b068239ea7bbd10f1c1600249864f2981de3a0a733c6bb08b2152c2574b518a82042496391f48c1f183c72a84c5215d183e25e84c11ccd1836306860f16a218443058a5a9433286479483db07ae300a794cb4907ba2dc253bca770f06290a751cedd163a05144a84e219d463ca2132c5d50bb209920d6c1ad1c423fd40d48f7a835b06b40d581c11eed3c4e0d581b7037a3c4a0fdc1fb0ef23a463bf8b20940f104c5034e8f9d1e0ba41728e909d1f3a3c1738f7ca34711a4a44518d981e2aa40a28b58a29326dc53151078bbe1cf286cc18d28b12ed63228bb49433295c50c83d9146d3db686c8f6d0a0e3a1a86cc5090a063a1286ac10924ee3c5a85ec1a302fd41fe10f85c902fd418629e868f098615ca500ca011b9d3cce02b81709e63140c78b86c510f221942704f2780be05c278bc503260137766ee83069d6704242678573240201ea71ad1d90add389602d94308df70c6437d4e2383d6376254dc017094d281e8838233080926de50389b7153537d639c86d3121d189e08c90bc836b19c41c7419f836a37d47998df1033e37fa28cc5190c4e4d9a6f9c1d725f2073a2d7c5870bde16ba6f0c09b0132025c204840d0eda1cec31d49dd8efe27726eec01f005e37726efc0950132483a6eec3510509244604a8097041e02644888df29b731bac86c4d9981421442488c0991e4e3cc478b81a31221249e4938d991bba0b946f04d9985ce0ba47124d778cfa18fc31d4c918136026494e4c0783ea091a5e8c85b274928ae04c80970826102250dc099012e280e20784089257026404b841126c5)))) (q (q (ReplayFast.packedGroup 6 0x1fe404916b10b61e84254800900fd379e18c8ff6987f0aa473b4921a8c60aec73a89091d0651ec15782c31cee39f449089838e163a32490ce730886094408587ff01dd24267f2802512120b0c87081d10bb64e8a484c2c11cf651ec739810b08d23a1404984611d023a1c2978f6d0a763a2434784c90ada260c43b88b1043e4a84737456ba2ae273a2b2c21b23fe39dc4848e87224630fc9118dd51ce615ac7458239047608d47378e7f1ce24eac18d839f011e53dc88e85651bcd211697b8e728ad7488c6ea856b1d0603d407188450332022401284b4908b242474392231baa39cc345853f224647fc73b8069043621147378237046239fc738831b011e03743fa93df049521164848e870a7e39cc891856b1d0647fc73b80f5108a08cc73f831b073e12e49ca85c31d0a024c7764845a44637548ff8e77247e0c3c73d892123fe39dc73889091d0e39cc345853f0ad63a0c10d80f5108a1f5c45784b9272a170c742861d0cbd48fe73889091d0e14fc89194e8a44730fc4848e8723b7133c7444c3f92123a1c8918c3f0a7e3a2c8ed950f1ba9476e74491ff1cee24247438c3f0a7e3a2c11d8e7f047239bc1cf8e73046a4eac891868f034e379e9ef91da987f2424743821b1ce630fc73f8237046608ec73793ab1d164bdc74485c702fa466c3eb4c3f92123a1c8918c3f1bce37549118e7323fe39dc034821b063603743fa923f1cde08e4745868b27be53dc12553df888210fc4908e7aa47f47fc73b89091d0e448c911821b063648fa97bc1a71d11488e4848e87224647fc73b808f01a239c41188233046a39bc73f8e8b29ce0a526f3ce7312123a1c89191ff1cee488c0478003001e39c411882331cde39fc0d18de725ed488e73989091d0e448c61f91ff1cee086ca8792231d160c6c73f951123ea4f063d5919b910223d2891c10d1ce530fe8cd8dd51ce615ac74189091d0e47fc73b80f501c612d425c9395004a118423585c31d0a14bc0448093278206640c38e6f224639fc119823b1ce218f4745861d187d466e9ef91ff1cee0c6c1458e7f2a2245848cd53df8ad63a0c07a93df29e319e474053df8086542a8f1c07b001212a283fc4bd255515ae4848e870ad639bc73982391d161a2c744869b29ee130c2e28a4d030e314a2b5c56b1d11392e161933a8ad739cc4848e87021a15ac3eb888120c115ae0d391ff1cee41fc2b5950692430af473e49099212375473991ff1cee0b0473d830f021624246ea82bb1cea39cc8ff8e7712420b0c99d8e6f046e08c411c95011cfe39c474591b1011e468c7254921a3fe39dc8f18e8b234653c4047800f1ce208c41198e6f1cfe4f7c1cf8920a3c7478c11c8e6ea3c708d4738823b1cfe47fc73b839f23c624863e98920a34715248d18e82924339fc8ff8e771212375415d89211ce953c64848dd5057639d48ff8e7700d2086c06e87c121fa455ca8094f11cdd54068ff8e77046e39fc1618e7d072e1be2a78c9091baa0aec73a91ff1cee01a410d93df275608cc73f880529e94f7e4848dd523fe39dc10d817b073653d2484d1ff1cee01a410d89091cfe08dc119823b2a2239cc7378e7127563a2c082808f27be3a0c8d194f121fa211446c8e7d0b860afc48b8e7b1d020c3c0219170a9e3242473f823b1d1654441198e73020a4f7c74191a31ce2023c8ff8e7700d2086c3d391f31cea53c406e51a38a9a151474691a31d0953c68ff8e77061e544a9efc9091cfe08cc738808f1ce6041411d8e8b046e39bc9d5951123fe39dc10d85490b961a4c67a90fd1cf61e9c8f99516921347fc73b821b063654547378231047239c47458e73011e0414a7889091cf654349ef87ef2a014f7e8ff8e7700d2086c9ef88b11d0a15342a48e8d23463a0aa86c43f057e39f2484d4f12a2a39bc739810504723a2c10d84412a0254547378e73020a08c4738808f04723a2c8ff8e77063601a410d87f10fde4674458950d0a923a344848e82aa2b53c48ff8e77073e0c6c739810513664b54a8a5517856a39d2a8ace752a270ad473d5161a2c247d2a88c2372779542ea7891ff1cee01a410d9171011e39c411882332a15543e8ff8e77043608e411d8e6f1bf639faa86c0cd01b647fc73b821b0a9a3a2c11c823b2a17485473f5507873e39fa6fdcdfb1ce5242606680db23fe39dc10d80f50caa151474284690966485411893e112121b0c73c8255059d47fe73991ff2a0e37541558e7d2a1306fc7445507a9e247fe8ff94daaa03540412551ffa3fe54160858e72a3ff53fc8ff84431ce547fe8ff88230f4a5412a80c6871d1147fea8082a31cea431c73c830d23fd15ae10d8237046608ec73793ab0ad63a2aa82d50528cd38f618682e51c79541615482a31cf639d4a81c10723e554061518e7529b60abc6ea8041072a086c08380790f4220e43e6919b1cfe53f4a7fc2ad1cf9466e11b82331ce6466c73754fd887a0c4421454fb854639d2a7cc0411ce953de74494f11baa39cc0df94f5858639f2a79c8ab10ad53c674481bd1ce553be1568e76a9db172c256519ba33639c2a75c2a51cf953a670894e78b8e3a22a72c109240d42f618690bd1cf5538e11b8196a9c30a7473a54df88b61382a6dc2a91cf520161cc825106360a3440291b121fa4654007817aa9b30ccca44855f006203e214ac22b00ce0e7ca599195235a) (q (ReplayFast.packedGroup 6 0x1b44742802d004e03e407d8e7101a2047c1dc84e5087210ec1a58e7b068220843ee8e1f1d1617743c746d18da21b54272873c8ccb060c11392211cfd18f601680270aca060c07c80fb044e39fc1538e77025e39c4068811f0a8618f47458137094301a404791630f824ccc1ca9157094118f6034808f085913961dc890e885b08a406e87e11c3d060e0c1842d1baa0414739442d9fee39ca0c1c12f1ce204dc29c82a71cee01a40978e71011e034406e87c1232a1f848ab9191085a3a340c185570a9e3a0c74386bb263a14e488784a8830704bc738808f01a214e41538e7700d203743f0842d1d1a46548c887c122ae039c1138e7f023e00847428e1f1d1615742a98e831d0e1aec22e91ab095237542508183011110b608f84e4844f04bc738811f085a18f43f0822709cb15842ad89a31d15089e01680270aca03e431e87e1085a10fc0978e71044e0a9c73b81330262047c01a8825138e139474288e121ee18640ef44e5806a10b44e386651d0610fc0978e71011e034411382a71cee01a40988133005a009c2b280f9104a1f0c435845d0e0601a42b28d190d86139430c8a750e7a1b4c4554a758bba19fa4e3c42d087e04bc73882a71cee00d40988133005a009c2b280f9104a18f43f0811f1d16268c73888e1121713fc27c86430c6d238603486c30daa22ae5cc8e78904b34644128e8b0a9215147418e851f7e4f8488348258aca34643328e830a7a3a1c41285431d0920962bf858128d21cf42ee867c8ccb176c7df463d885a10fc0978e71044e0a9c73b8069011e034401a80dd0c7a3a2c332853d0a763a0c74285db0965199601a842d025e39c4113808f01a20a9c73b8069087e037401680270aca18f474588251d0e48ec73991ef1cf518f62a494891d0510fe013802d0aca03ec89180f90aaa3a1a216c12f1ce20a9c73b8027005a1594746842d01f6448c07c8e870aa2154c2a78e831d163a1430e940d27ce53cc332442d9d1a04bc7388227054e39dc034808f01a210b406e91951156464421f85c30c7a3a0c35d931b095d18f62e1812f1ce2089c01a85db1d163a243ba8e4325ba3a1a21fc12f1ce2023c0688227054e39dc034842d0f8222b401a863d1d1610fc35d84b71d0510fe3ba80d1262a1b0c21f463d854e39dc0978e71011e089c216803525323a0c35d863d11c239f231ec2a71cee1aec034812f1ce2023c0688227232a1e948c8863d268e06640e490af23c6375231ec2a71cee1aec0978e71011e0344113890a887f04bc738822708460a9c73b813101a200cc2148e791ebe10b6098812f006a15342a0854b1d163a1c741911321b910a6a4b82e0854f271c74192f7076a39fc0c5812f1ce204cc013802d0aca0a9c07d912301f23a1c2a785550aa63a1431e8e8d1d1618743ba940d19710a9e4e38e8300d604bc73892f7076a39fc11383ab1cfa0e5404780d1085a3a1c29e87c1107e10a421e8e7b053a0a9c8878e751baa01049034429844e0344214442d825e39c497b8395076a39fc1d58e7d138e3a0c2168e8d00d6089c0c1818b011e0344013802d0aca155473980f9087e046c08c93431baa06ec51f8a39094a128c8fc442d80d6089c04780d1004e00b42b2854b0f82037441f88ab14ea3a1c21680f9023639cc9898e7a885b3a1c2a5822701a2153c2a98e851d1618743ba842d0f06198253ac2af1aee37524e3c12f1ce24bdc1da8e7f044e0eac73e81330306062c1ca808f01a200d47df84b309763a3474285390aa215747438e8b0c7a448c30e8775138e29d43e0883f19b20f7421652f780660a6a6bbc2a9239d0bce9029170826f087473940d1861600cc068813705350aae99d82ab1ba904de1b883951aee3a3417980d1019634641548e7b061a0c4473c8e7f0da60ed41db83a70e7a39bc73e81371ce2519c0d491f1240b0104a7d513b808248140bd4d779aee0342179c0d105e63a346bbc31329b5268e70f8e8485e70344185811f00660bcc2aa855f0ac2156c7438e831d163a1414d8395221e268c73785cb23ae43fc92149a380660344185829b1a3204bc09983bb076a39fc89d92f685e70c2c38140d18616009c01680330aca39dc18783151cf639e406882f322fa0b82179ce77062a39e418d8e7f080200d40168027004240ac068831d1d1a00cc2b28d190da60bcc745878f0b3e3cdc2ee81388f1f35dc2d1867e85e739dc18a8e79063a3a3436a8e850d860c6c73f84011ce2009c73989a31d0e036c06b811f006a1a2c30e8e1f0fc621ac45784e50cbe11742e18fbf1d05034673b831d1d1a156c742855f1d0611742b08e8b004e0c5473c830f1cf60c6c73f80db01aa034408f8035004200b4815840107ea39c430e8e1f0fbe1f8c43584e50d860bcc73a82510f1e01041608dd493470c7474685650aaa268a9f0c55b0da24f82a48c2231ce543a611190e8a88f019c03494911cdd4f7e2a0854b0a8e3a1c7418e850136237a97bc3171cf148fe7398e7d043e26fc0bd8e7f072a2bb2911c22b00ce448c3d0800f11620c6c18894db1ced47fe02094e0a37b150418f9194a1c339dc1288e8301de20248d8885b21c2511c4908e871d12448c73b8e8304a203bc404888120c239ca870c54b063a1aec03484af095a004c8708e8b1242443c74350e19ce6088c8ca8ff78216518a7b6c32723793bb608281bd00f5) (ReplayFast.packedGroup 6 0x89e0ef8e77115639fc21f86d11d06047c06e8e6f044e475c3e881df1cee08b42e581391ce204d403380d1006646b44018e790652112414d8e8d26ba1dd44dd443f83be53ba113c1df101a39da0efc4ff03be39ec3688e83087e3a3435d822701ba39bc11685cb01a2047c41294b3235913fe73981df1cf61b44741843f1d1a1aec06e8e6f01a20e6c73e878f020a13fa3c7c22d0b96060a113c6d11d060374737811f06420c9473c8e7f073e089c8eb443f889210fc7394449827239c401a8448887f077c73d8327087e0374737822d0da23a0c2e580d1023e21540d1933b09ff0af46ea41df81ba39bc11686d11d06172c068811f2a0a077c6ea8e7309fe392c42a44ff812239e409c8e710da23a0c06e8e6f023e100473f839f23ae1286929931283bf541406e8e6f045a1b4474185cb027239c4068803503061aec74681df089302440498e791d0a156c36a81ed09fd077e06e8e6f01a208b43688e830b96047c9de885483074c9c98f84ae8273060c2508e8d027239dc06e8e6f044a023c3688e8301a2047c013802d0aca0c9c21f81df01f252c408d8dd51ce63a1c92581a30a7a39f47eb911d1d160e541cf844b1cfd077e2508e8d01ba39bc112808f0da23a0c03380d10a72156c2b085550f863a147458e8710b6077a0c1c4a11d1a03747378225011e1b44741806701a239eca8288450f86216c0c1855b0ac215547428e8b1d0e077e22e85cb221e129a0c1ce7b01ba39bc09c8e7703be0e7c73f83950306076401a8021004e00b42b287d301ba39bc68c856503b2427c2508e8d1cf6060c0ef8395027239dc1cf8e7f073639f42248e8b005a009c07c9505044a03440478067108a1eec3ee811f290e1b544d14449805a009c07c8035004200cca4389531ef611248158f370f1e102a422c0dd1cde04e473b81df073e39fc1ca8e7b0306128474681d90da23a0c01a8021004e00b42b285390a8603e474294870daa1f4e815890e83bf39ec0c181391cee1b4474180dd1cde077c73f87d32472375446b8e728fa739eca82884483bf060ca8281391cee21143688e8301ba39bc013802d0aca14e429e80f91d0e04646ea89b31ce5060ea8284a11d1a04e473b80dd03b2427c73782250da23a0c068811f0aca03dc199832d1cfe39e41cf8183108a077c2a486191d164a7c33f44a1827239dc06e8e6f044a1b4474180d10d76152c25088e11cf65414456839f0fa639fa470c4a10da23a0c09c8e770d76037473783211cf25154a6a44a18da23a0c09c8e770d760374737811f004e00b42b284a101f6448c07c8e870aa6153c74588e51d0912863688e830a9604e473b86bb01ba39bc112808f00ce03443e087c322ae216c45688e11cf612840778dd50032001c257817722e1238606e8e6f027239dc456839b1cfa1b44741854b044a034404780670f82455c35d82b1292639d2456c6d11d06152c06e8e6f044a034404781391cee1aec8b148258da23a0c06e8e6f023e009c016856501f6448c07c8e870aa6153c7458e391d0904e645581d9027203747378825065e39fc3f08844904b023c06e8e6f044a03440ec81390da23a0c08f803305360e5441241398da23a0c06e8027005a00cc2b285390a9615247468e8b06620a6c07c83710272168c2cf89ca91575414a6d48458da23a0c06e8e6f011e089408f80d1104b51548d6480d81ba39bc3f0c39929fd1f4e192832b1cf639e4a828f5e8e0703747378027005a1594959811b1cfe487c1cf8e768da300d436884b48adf010c89190d50ade3a1428094708dfb45840be46d181ba39bc068811f0a7215742ab85511d163a14743822d0126448c3688855108a39ba368c0dd1cde1574a738e8a8ccb54148fa45df8bbe01f231ed1d10bbf001c14644e5843e39ca113c7d3139d065614d84bb072a170ca3c41838fbe46c412a8137873e0a3206ec0dd026e3a341968333025e04c42064137826e200406e81831cf60c8c73b83211cf209541138f28826f04bc73880dd030639ec1908e79064639dc12a813701ee034408f8035233a1f7416781df0d861b1430c84ff1d09060e0c18e7701ba0cbc73f83291cf206542208e72832b541440694fa8307541409b80dd01ee04bc738808f006a060c745854d032a375425084b51d051286a8286bb293a52020cac13700d204bc738808f01a246548c887c122ae15941138e830d7603bc8b18019000e0e5425791710b8606640ca422781ba03dc113442da40e010ca784183806a10b42a0854b1d0e060c741442d80d2541409b80dd025e39c404780d1006a1f044139157085a39fc4768e72885b03dc1958e7904aa03bc94a8e82826f04bc09b8e70854f3df43cb41838bb6437206ec18301ba3a0c113c035096904ce2ef84ba81bb10b474284e51d1a00b40138565030603e407d82271cfe0a9c73b8069025e39c4047813301a2047c01a86bb0a9639cc10e80dd0f82128499391530fc222b4745890b00321b0c25786fd0cba077a216c4e51d1a151c01680270aca060c07c80fb054e39dc034812f1ce2023c09880d1023e18f47418665222610b474546658c7a3a0c0c192ea8c7b139474682a71cee1aec31e44e58aca089c73f82a71cee04bc099813101a2346433286c309ca1cf43698df51cf20e5412a91511002467416744e5830634642b2812f026204cc1138e7f0cca))) (q (ReplayFast.packedGroup 6 0x2484745854d057639d410f806700da1594a82947b055e0b0c73b8e7d07361be440291b11cfe4d8c8ca41bf9d120724743870b1d1a0ebc08c82c31cfa2484745854d09fe0aec73a85c31ce601b42b281bf0d0e12f42a882c11cf615ac3fb87ef104e229c71e86631cf21dd49d78e7e897b072425e8e868ad75414a3a44ff9ce6088c4908e8a83930ebc7398d190392088c110821d1d1639fc73885db0bba3a0c3df8e850ab2482431884f707fe51da1d7ce73075e13fc7418e870f7e3a140e48e730aca088c10e8e8b1ce21564a5686310ced13fe1d784bd85761c2c73a8e8d055e43821d7ce7312123a2c11181c927463a1a0e4d463097a51ec73991230ac6072474182c31cfa110c1d789091d161a6c29f8e73058639f4221819904961fbca3d833709fe22c4034946089ff024404789711cf239c42008452875f39cc8918563004e15940c885db1d123a2c34d81bf0a7e248c48f8790839353d48878e7308861efc74281c91d02118c02a809b0a7a01ac25e947b00da448c01385651a320ebc00991e511623a343f788770ab6092c2b681990a0206440c7946920ae13da25ece730d1e3a221d7ce7308861efc742802703923a0403680552016093c29e947b0aca0ebc8c891b1094e170c0cb8395055e0a3473b43afa2461fcca84824a8393116425e8e730a7a51ec8918e890d1e072473e81bf08861e5412541c99ce6009c2b281c90322063c8dc85c3072a39fc2538857107a4c4a1d3ce831cee0e9c73a825128de3a3497c80ef1baa46c44118e731c9a110ca7a43a7861e01ac8918539004e15949868e8d0ab615847428e8b0126117488794910f8222c48ca91570f424644253946b072a177c9804265845a08bca60419585523a24267855d00ca346473d83a70976170c2ed82651cde4ef433287a10f561e943e68881075e0a6c0ca83951ce205fc06c856f29e10ebe891832f06520cc473f8e791d1a08ac04891bc874f1184740804308d23a1474484cf21a906ee73d83a71cfe06ec04b8b7a874f0e9c1d743b79cf602641d78e7f037706eca6183952a0a009c1b69313107620fc3d2918929420eec73743af9cfa06eca6183952a0a01d401383b5076e0ebc73781cd2312209c27f8e79122252843d087cd22de4e4a27fce3d29f506ee0d181bb29290b2612782c91cf1134602080fb00f911261879505004e15943d291b123ea18f40cc93bd072a063a21fce810086133c86a8323a72a3a12190ce6f04564852155c4c7099a3a0c8728e80852b010418995050f2e01f473b87a100e246d42b2831327361e5c73c92471ced06061108180850f1184a444227856a53e20efd1b5044e077c73c42278a8e536c0499505218e0ed4a238e6f116208949c941df8d8a536c9cd94fa8303110412540d182363db2064ce731baa068c06680d901b6032403880d11cee39ec9258e7d030239fc2258395100d060606680d900e204e67978e76819303742b280c9064e48ea06ec027005e007c018809b1d0a150ca458e8281a3068c06680d901b6009c2b2807100e639dc741924b11ae26cc2a180ed072a39fc74291f512a61e9c21d80d10fea4eac73894cb0d020372064ce731baa39ec0648565265a05d429c85650cf63a240e793650c19037606c85390cfa27f42e18619050e2362068c85d20f22692064c331066639dc4d98e7e804f15940168027006a037473786d11d0604e473880c90a72152c2a485430a7a3a347458e851d0e18c427b885d1ce60d3c1988327066639dc73d8e7f124226cc6ea40c9827239c406e8e6f01a2047c013802d0aca077c74584ff0192060474684490ac203e41138e87248a04647398e7b1baa068c23b42278192077c74581811d1a112411384ff0da23a0c06e8e6f01a2047c739821f219621547258dd483031b4474182ab1cee1aec0ef8e8b0192089c27f80dd1cde03442728182819313fc1558e770da23a0c06e8e6f01a20c8c064843f1d1a1aec14a8e7f064a0cac73d8e7922161344743880910b64f9c7338e8521be3a02064c0f709fe0aac73b81df1d161b4474180dd1cde047c06491232a0a3a1c73d8703064e0c840c08e8d1cf21f5435d856a887f13fc1558e7701ba39bc068811f06660cb473f8e7904560e7c918432389fe0aac73b81df1d1604e473880dd1cde034408f86311d0a024c191843f1d1a0ccc73f822b242110fe19181391ce2077c74586311d0a186427f82ab1cee1b4474180dd1cde034435d829527d639fc362832b1cf10c8e07b84ff03be3a2c06e8e6f023e032489195051d0e39ec3818327064206047468e790f9e21943c742ab83be3a2c21f83291cf20cc4746809101a20c8c73d950501ba39bc033832f1cfe08ac3e1886b0f1e46543e880f7023e1594739922d10aa2364155478f827239c43688e830c3218c44738e84887f077c74580dd1cde034408f8033044e13fc21f8e8d08920a6c1ca84e5235910fe21f82af1baa1b446bb8e8289ff1b4474180dd28aa39ba21fc1df1d16089c3688e8301ba39bc013802d0aca3a1c2a98e7301f2087c08c8dd5034651540ef8e8b027239c43688e8301ba39bc068811f10aa1ef404984c11d0a3a0431890de844f009c016856501f6448c07c85531d0d077e0ef8e77115604e4738822703be39dc2008e7901220374737822d0da23a0c2e580d1023e2154156933b1ce5) (q (ReplayFast.packedGroup 6 0x3a1c039853d0a7e52e474142958d16198a12ac2a900f9060e12a81831ced09562b28027031e03c4453806f00fa39cc08d8e8700e6170c07d80e5037e375412a8e830bb63a240eb8e8b0446390c1f882b10872020473a8e7f084e109496a425581e22144037807d02363a1c03985c3037e37542628e0b0bbd060e2b28027031e06fc03e82a503ad03c63d0806f00fa39cc08d8e8701f606fc6ea80dd9d12133ca5a407d9d1206fc6ea807d099e0aac743407d837e375473d82951cee11243f9807300fa3a0c2ed8e8b1d1239ec0df8dd500de03ec73981bd04461a1c2b5824b1cfa10ec2208e7f07522bb203ece7b052a39dc18780730b8601f43d0885122d603c406e8255051e006425540dd837e0474037407d837e375403780fb004e159403e818f03323df48fa407d837e375473d82951cee01cc2e1806f01f6038406f80271a321d5c0c18e8b0bae3a2426384d100fa47d473a804301ba097c9d08e8083070c3c2a4949100de03ec0df8dd500ca060c12a8e87098a0b2214ac07300de03ec06f81bf1baa009c2b282a7031e1d5c1d583b31cfa0a543d0949b29410b2690d80030c790a5673d82a710721594013818f075639f41da8e7f072a0a52153c19900de03ec0df8dd5054e1e848f994fa854f01cc0c48e7b236a01bc07282a3218e0a6c1648e74852b53f4a618e7280e706fc6ea80270aca06440cb8df300df06fc6ea806f1d0601cc74382950aba157c7458e8d29ee3a24267868316a10a560398e8700de3a0c0df8dd51d1219e421f41df8aae19e2075c043099650e2039c06f1d064e8c03980eb29223a2a075c5db1e2901ce07581df1cee0c3ca8282951d0a024c0df8dd500e601bc7418551085a0aac744429580de09969ca8e8281bb06fc6ea80270aca06640e0818f074a39f2039c06f1d0601cc7468547064501ce14a8e8b01d6077c73b830f2a0a06fc6ea8265064239fc0378e8300e60374958429581d6077c73b830f2a0a06fc6ea8265064239fc0378e8300e6159429f854d0a8a3a1c7468e8506664602132c06f1d06009c2b2829504ca064214ac06f1d06009c2b283ad032e09962ed91a31d15095635d898280df01bc7438983037e375407581df1cee0c3ca8282a680df126c07581df1cee0c3c0df8dd52a0a159497c83a7098a14f474682551cf2026419680f900de39bc272890700ca22c48ca920724361e848d8800723ea05dc146425583be39dc0df8dd501d60c3c26292f91d1a126c1d3825504ca39fc91084490d86203c16742918c5207ba132c1df1cee0954048853d037e375426280eb061e541403280270aca0994458919524361e848d885c323ea0a340cc839f032239ba132c53d037e375426280eb03be39dc1879505004e15941158e6f04ca0a34404916b0f4247448fa8009033206442e192e284cb08ac73780eb03be39dc1879505072a0e5c33241df81d60cdc0df8dd503be0cc474682651d0e0a448e78e82852309941488e8684cb077c1948e79065e39fc1988e8d01d609947419395052a3a12132c1df065239e4048832f1cfe0cc4746830b01d654140df8dd500ca152c13283491d0a3f3c231851321be1b0c249922f00c21f0473a881127350d260ef832f1cfe0ca473c83311d1a03ac14ad505066e1b1415682a31cfa10f4405426583be0cbc73f83291cf20c2c07581bf1baa3a0402184c12a0a06fc6ea82ad054601f473e8e750f5210f4172917683bf01c42b283491d0e4604742826503be3a0a132c3491d0e01c42b2855101f200c496e41df86923a1c038856503be3a2c2a992471cf21c2c74686c50e163a342a980eb037e37547be829529f5077e0df8dd51efa150c04983491d0e03aca8281bf1baa1c2c746831303be481490341df837e3754013856504ca08bc1168e7f1cde077c0c787a1033247d21a4c2911d0603ac1518e75037e3754020863d0f52209ca8283a1069239e21d0c30d281d0d2603880eb066e06fc6ea856528e6491a148c0eb2a0a06fc6ea82a3032a39d474580410a7e13fa075c2911d0e39ec07580730692159415a82a91cea39dc1d087a122d64864a498e791d1a157c91243a1837e375402091db28710a4673d82a91cee03ac2a8870b1d1a159403992251cf20c641a48255037e375415f82b5051e39f473a916b00821e841d08e7281d71c5c07540f1837e3fd2075c0eb1d06159474382911cf2026490f80f11ced19967bb8e7c85230a447428e831d0e30fc1a481bf1baa463c8d5429181d6159404d921f1cee3a1c74180f18e1a3a3418e80f081d73a0c1a480ea81e306fc6ea912324ed03ae07b80f101d606fc6ea8565056a0aa473a8e7700820a447469493101245ac42d87a10c7a3a1c91d854f1d163a14a0693e68c7b1314a1c4291837e375402080270aca1c2c2b08e871d16448c72084c528d60e5414845df8e1a3a3225ec501091d0d261548e77069203dc25e8e87224614e40df8dd5056a39d4020870d1d1a1aec741855d1d1613fe27f8e8886930aa473b85650e1a0d2474683af0d763a0a2b7d4bf1ce513fe2678683258e50e21d7c073075e03e225ec5650e163a3435d8e830aa2237c1d7c03109690a46148804122bd07261899194837f39cc0df8e6f03923a1c89182c1055e0aec1618e7b1cee39d473e947b08860e6c3ff86f88393518c3858e8d037e39bc73981191c96) (ReplayFast.packedGroup 6 0x1e5618e87948c1f1ccc6fc425584aa183c26384c3097e394a12ac255100e13342648e5c900f42a42678e4e84ab09548554805a99e424a1d0c7310e720e823dec6a10bde1ef23ffc6e925cd1fde6dc826a8fc3108c89c47d588360d623dec7bd22351f4e40c82f08f8f192c20d938d27fd1f0e0ac81d68f7f1cfc9c047bda80a22223cbc6a10d7912be24185870282221a12ac25521690a6e14d90c708090a2e5a2909882ff03f401e80790f421f34428808d00ca08b42a486930b9645c400b817f051612ba3cac54b0d7646623c7cc11028a2aaa2f9c5f3214e312452d85fb192d1dd632685b88e1310540f48f0683473f7c7c181a31c590a6e197829a8e0b41cc0e647038dc651f237cc049090a213c05246d184e222d441685318a621ad2078c0f10e6e4c2a33bc47502760f1a2efc34b00f915be92d929c86b30d6422a447b8ade08ec20a85df03d227f42b0867f08f6502c3828b1688f70ccc11d856f0bbe07a44fe8561082a025c910932d08f64de2332c1a3034e37b2331c53d219518a610f82468bbf105410a456f8c8a192c4fe456b8e121dba2b2c1b3252513fe0d9928289cb06bc93344d1851a1ac4894802302d101be2a3806e8957394c2828e5089433a647cc4467804600cc0b54275828a09d2225c05b254503363098895113221443f984a701b2033412342178a921a1c2e284a7042e184a224c54f09ed10fe2a286870cbd10f626691eb235e3bb2216c1b325264574941442782461f1a1dbc4c1076d10962a293b6882f18f429e94cc8783085402b8212876f4c6492143b580ca0c3c8b843b3890645b21d6c12d1ecd06d61f7864702be16ec39d85970b3206d21d5d213244210121d4c4190dd24f521d3c12903dd0e9602b80be87434b9425b438f8efe3212196cb3d06590d266638ce6865b3cec5c443298dc65372191c6af01e10c861f78416862b287c35a42f38dca0b642098306859f1b9c867428382c20a0a164c6e904fe2de2155c18506da0f02153c7012551056e1b283e302b60e3a152c42104250a761b283e3194d0a3e20e827d25a50a0e1418010851b00d4012816884cb153c28b84fa84c708d48bd42558c1e132c72f41ad8dc2119c36b41a5834a06b2113c64303931d0485b41bf8f9205220ddd399080d06560929280830717bc7dd417b847619f209cc6e505b21b72078c4ed2585038614181670721037608a80bc81b704a493e40d782160722064c1f923cd01f620d845080e70434968406f88b64eca013c51b27e9003e0398e6f001e009c73b807d00de39fc188839929d639ea037c0271cee01cc73781bf1baa39cc0d1800f00de03ec064829d1cea010485e80791cf21e843e68401054a0d649d5923e819306fc00780c900dd01f60df800f00de01f4064ce7b023a0c4c4c1407d804e39dc00780731cde01bc03e8e79217a538203ec07d1cfe009c73b80731cde06fc6ea8e73034601bc07d84011ce247fc8f8407d80de046c74380271cee01cc73781bf1baa39cc0d1800f01b6035c07d91ff00f21e8491194c4804f003c18d83151cfe39e49c980731cde009c73e839b001e01bc1878e7b037e375473981a301f6089c8f84027801e0c3c15f8e7a801f003c0df80c900de04740138e8500fa0992013c0731cde06fc2a38545004d0326064800f01b201cc737806f01f603940df8dd50aca046c9ef8e871ce63a3429f80dd03463a2c73b924b1cfa112c7978e7e8193003c1ca80c91cee03640398e6f00de03ec0df8dd5277a201a064c39500fa3a0c06c80731cde01bc07d81bf1baa032473a80dd1d0e39cc0d191f30f421f340bf85c32455037603e8e83037e375429f81951d15032614e829f1ce606fc6ea83b7037501f60398e6f037e14f42a585491d0e009e74680c91d1500461b392fc801f53dc0398e6f09ca003c0088e77004e01bc07d81bf1baa0194179401180e606fc6ea93bd001e01cc737802709ca004473d80731cde01bc07d80e7037e375403288b1232a45c467a87a12362001c2e191f5051e128c25c8e828023003c00880278122023c9e1401180e639bc0378e73043e046c74380fb037e375403288b10f420372007c0731cde01bc07d81bf1baa39fc1158e73034604e40df8dd5240a01f40398e6f1cfe08ac0df8dd500ca01bc07d800f004e15942b79170801f01f473f80731cde06fc6ea8003001e00440708e7501e21e843e6916b026e39dc14f8e7d035226fa078c06f01f606fc6ea80270aca15bc03c40e180e639fc03780fb037e375407083211ced038673f81bf1baa01cc7378183037e375400780731cde08ac03780fb0fc244ea03ece7f00fa39dc078817b1d02009c0488e7904c6024c742806f01c24a6c73a800f072a01cc737822b01f606fc6ea93bd227505ee078800f00060e540398e6f045601bc07d81bf1baa05ec73d811b1d0e39cc26581a327ee01ea0bdc0f1001e0e540398e6f045606fc6ea8e73034612840bd4183835253fa078c39501e201bc07d81bf1baa0194743811b1ce6445c73d40f1837e01bc2b182a9023901f60398e6f1cfe08ac03780fb037e37ec6ea4073837e37547398073037a3a22039c07d04aa39dc039831d0bbd01ce12a8e7701e245ac0c1839522a239e4037807d00e61d5c1538e7301f606fc6ea806525aa0a3473a8011056222c44ae821d27250a9e037807d0236)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfc43e34fd587e23d9a0cdc19b1fa91a661e494d086d70dac34c459b8cce166a7f0c77923c13dce1ad807c9de313d436b46998c964c3c42082cf26e241cc7b9869898a720f432c865d18a53bbe3bc8eeb8f022fd20e4c6490391251e3bc8c688f8f50843e39384913b251c84e435f86be22726f5c363297537a639f91b689571ffc39f864f095525de20a8fe0895710544bb43d187a2408c5f944a1894212ac0d48ef11bd214142818eea9bd3422c2848eee895712ac6f585030a1237a2778cef1212e141c8464fe9993e27da7f0c1590c9e086434e8eb51ce105960b290209c07380c7f74f3b993e2362233c4211e750e4623383909ccf044c061401d803a399a705c01d1c15390e00e8e42969f00745a74825803a209213bc01d04ed26ce00e89b29013007440447c7803a1f1a7ebc01d202d15be00e856e836b00740da43ad803a0eb22efc01d0bbd0a9e00e82a69fa30074a6c4fcf803a46027dfc01d27413eee00e929a81a300740684787803a1e1a348c01d0d213e9e00e92c09f3300748384345803a0d120f2c01d03c93df600e900a944b00745124e1b803a386a1a7c01d069d270e00e89c286df00741b74671803a19c27bdc01d2055250600e89409eef00749124f6d803a4eba7b3c01d26e93d7e00e917c9ebb00749964f5b803a4ac27a4c01d25650d2e00e834a84f7007413d40f9803a03e201cc01d00713d0600e90c89ceb1d0473a4be9856a1c625f2c64b082a21049bc80d283931bac0e44a3590ce45320c1cbe503062fa228ec51d15cd1e0e51a87831499289e1ed83cf144d2fae5f58bf30f0631825f5c7810efe2faa505c64914153cee37580bb060d3cde26d944a8b4b00cc2d24f2f803a4c2c0f6934f09da1b84200856f0db64ac42bf80af12093c0616c8f0102713ca6062944300ae16fa790c415294d3c6e62686f518cd2abe00e8e43254a00e2547ca8f04e22aba78ac8670e793c361ba836702d1219e00e925a8fd31e94433450b829a142a141c2830fd1142e00e850a8fd300743f4934d05aa390a761c6e721d53a66245877487bb00740b08f4887a30f7452883d1176d0f761e983dd144d064609381909d1b3d6c0c844ab89563792745c45909093a263738df8932b106c22a4977a6f209aa076c4c12005007607683c900391d6e05082f0803b25dca6883eb003903b6076875b0ef226523f3c8b70fcd3a1e31f93789d0b049473f4e838a7a129a740c61909ed39fe30c81dc9cfb3f841bf4e7b884202ec73cc6eb061139de44489f38d4250124bbc9f312ed25f637481c892ef25dc3bc897c9ceb10441674e7388061cf21acc3f106b11c169cc87049ce3193c2e04e6f828216ba733c73f179e16d441240cf8ef2033a72ec91d22ea192492c4e538ece1152728c0a1001d2c7e58f8779164118b631685591fe5393e2a584ac847f150411f49c7882610123a3c747138d393629d85050ada47640534b4fa0d62d3a725c06b0a96464a721c5a30b4200e2250ce9909423a5c2848fa69c831de48c64e3d8a8215ca71dc41908a938e609c855b2299387e2c087188be323942f88dd49c3b1b9435782d70db11bf60d586fc924b104c16c920e873f156c8df413784560e7c49281369c17026470e4e05811e47f266ed0131d860b9c80e4cbb997633726fdc6590cae315a6fcc73f24f537d620784049be700ac46c4b3d967a43c257fc6050c022bfa2cdc59b0bc937be2a08f209bdb43fc4074dd5807e04140d780789aef107413e83929a330244186919499c7247c9139242992f120c5458fc284af14cc12b852c928f0a344a34c51980e1a848ac4c3fa6ce437c34a4c078d42514a5e5c42108323f423cbc4a30ea21dac45988bb117e21843cb900721852e86a04913c973324348c291969713007c9c14b7b8ab613da4f9c77d0f0227ca5bcc66f21b12d4609d941e9583069c6f749b7936e4524560813f16fd2d1601a802502e12cf67f28f40951b2a343f94b3b8bd23fcc2f34b3780c248f2555cbaf0ef22eb213bc27704fe00e219dc10b067638141254a8d8fa2203a53ad1191e4d296e2c989ec935f296c4d78141027e2df252dca61140a051451049fb93f6296c54c83dd1519296e4fd83db07ae2aa250fc6671f2d0c6e59a8b7118060f2c5de431786360c5c81949cf8262538a4e3c7490e862f2a4dfc77b199126ee6638cd89367053c0ae80389023087440847f78e061fda272c21d09c910f6021843c826f0c6c09b49a38a9253b237dc5470df5260e086906092e302449ee495d8c7e455249ec541250d248e37092b690b700cc42d492188363c3248fc54327c50e8639583a0922314f483f42278dd6089a070c41d01c1243e3268fe8892f18fc24b490b838a4432484c6e725bd241e07e935484230d5410841a183424032473c5c524c923960f9921c80e301c492348e18dd23dba46cc6412689235e2c993c6919f045459b423f821608fa036c6470b81014e0368052915b1d0449e48ab824244920f2c41503c9221e1b88f5c85270c74149485b80422e82040c1bd0101213e0d08ffe908b1914467483f8dce3c6a41ecc5118ba196c62c483b8966245c29948399676338c5c142638c62098a412c05d2285204607f8c06901f08949bd480d85ce4dfa405c05b08c6146c2494101820238ea404c233275d0a4611a8129040a0a42403c63121ed) (ReplayFast.packedGroup 6 0x1d8447588ef116a462ca2e8282809b1d244a5876111d622d4a0d826f08260fcc02643d58ef2301200dcee30f02006c144c3d52759006e00d8d230e921d8447588b528b611d452d8f8e85072fbc5fa41c398162bc47968b4a813f3cb4a118a09027e2a12026c3510dd23e6a00dc04d17561d1c02682830036070c04f878105061d8447588851482305c6178e6f01a62a9a141c3d307aa29020e1c1c304fa1d1c026801b0ec21e04474888f11d622143a38c0d172e290460b8e6f0b0e2a9c2e7865500220a0c09d913d1839070e026801b175624bc4a5874906c61d8447587810d6501363c0804c80d304340cd404d8ef2306c00d8ee30b0e3bbc5b2906080373e4c00d90b70ef21e041ea8a44803742dc3a3876111d622d434481c31dde4184a2d84750e8e1d84474888f106e23bc46188eb118e22d43bc877f0f02506ca2d8af508f201347cc932f0d46006c73a8bf88037129425186c10d7a01a414486ed0036201451b401b82ee3abc2e885d30b221634117801b0cc1070e3a3876111e21e74474888f106e23bc461885f11d622d43c086a508ea516c5f68a3d182a30b44ba897316a6128c86181770d521bcc25284451d5e1b0426985d3038616442c7828900ee08bc8b446a58e8e1d84344864711d620b43c08a390d461a943788a3b16aa2a947808a3e947723bc4618f7114762d1a51ccc2d14722d4a352c7470ec223ac35280d29477128c5ab86bc8d4b22d4a0d826f0d46231c35291068d1323a444788eb116a1dfc3c08beb0d1228ec6098c2528b62bd40bb84a308ea2ff42e885850ee928e63548f708de328e45a68f011541129635486f1094a1af2379c6a90de647027cdc3030612431c9884f7191d620b44748f710889201676189090af61b9c38c927309660afc4024f999cea30024b4c0fd12d1142e1b3850a86432354190435f8dce0d7a141cf9b050538f60878e3c9e7b18fc9b5480d81fa203214ac53f05292c360868b0c95ff043457f4663820a198a798c0cf1a953c061e694249d8715ec7614ea988263c026f7c66f0d35216e01a885a939f0ec44e7490f8b2e243a17ec40105f9378629d8f3084e700f413943b5820e0ed25dcc3131bdd0936082824c8f0f02543c349698092482a114c229259522b6a0188ac9157011c4b4443f807e22aa20bc4c5082d0ede02183b6884f088c21f41b7836e109a5c3c10b245101ce1118072852b088c14a46919bc21a4217dc6e505f52c3629e92ac95ff088c9f243dd87ba4a22300c6011d511c1e82e8f988d6730349838a408d4b119c3838bb888f311e435286b295771d241b191470ec12ae62098b868c033cf457f860b161917d655d86010bea2ae2886c6112219443e37487be970f281c5c34a55890211fc52a4d779aee42ec0b3873b1d32386a885d10b1ddd298e302861114c5442e3c087791dc6418485b8a45180a18143a483d50a39441e3bc910b0e8e3bbc3c090611f26301452286a3220e514a885c779221544362fc8a38a2173bbc30885f914dd441e1ea8ca28203023408050ffa1fe315c2f78c4ea1ff17e43028c9a8be71a742f94eaf82ee3abc89c50f99e82262a878ca2500f916be60a85af1815078e07181e2a1d7057ca0f50e183264c242cc898a8a170fbc208850b20414366389873c996b10641a68a96956f0d8c55b43c1996a0f0286ac8411f1917c630e85f0a1a7108405b82c8975307ac5a086390e7640525a0c1eb0c750f761ee83cf07a62d521eecba907b22d020b0c161050209e41ee50cf97aa18045e24161883e4b841c981611c350f7620f83dd1c360e32865c367082243ec99884048723017401c436986d20e42864c7210d6d42f63c08a14a16f1e0485ac779175d4216842850ea143199c9af508ba1160c0a55bc145156d408e850902326c942bea0f828d1ffd42a63758df88e0b193c20d914102b208643828212a14307b485050a787a60f5451e50a18c8e165448c863b0cd222723b5c76b1c4e3ad4987509f82da003a13ac47d04e942664ea8eb520f1425e3bc877f17a9424e20986e9140e0c0c182872f10823be21b5c40f15b90c861f78741131e107c0ab836b06413f4e1e78fd294bb18443028a5c9fa70f4c5a94fab824e52324d5d07304310d161a289aa8b3f167c5d24f578c9644824cac34d1329113e22a844f0d2e3d2434e4c878f02321c7914f118b0215e49674931834a24c47888e6b1f563d5c7e94ac3830a10dc1de4abb95862aea5d2c7571749423684e802aa1173be4182507fa90e3d6a838c57f0aee03e2835c6470e7e0564738869d082a3e9475a8218a0c31e046914a71a25229c282bc3510f1940ae80e8256999718fc3b74603881e180a65dc7790efe33821e0ccbb1995078e20d864503c60f04060936ca047400c0b4501d81c6434a2dfc0510b7d405e02b8308a02710d421b80f8a01b0efc1e18435259d13ce0b384f28917193480685bb0b72122c4d9500d8c9a165c7a089b3091a1702805c67d046a18ea225c52d089614ca801d3b90b753ffe46b849314b53fde3088c56978316545e04fc1847603e21efc3df25f513ce0aa803889df10bc9fc437186e2428224bc6690c6a125ca2b84ef09e63f025e0c73f12be49e2443cb9107b230ca20ec12707850f8e4438bc082b70a040ad427b883a0d9487c83e304f60e2a7fac41322c93fce094816a9fdf)) (q (ReplayFast.packedGroup 6 0xd9c1f5827d05b21e341a18ab8946f406c8518237080d0a4680a829121451b7e9988438895f236451b4439880a10e4119c4050466102a120ca8315b62cbc61e8241095d12e69ca84b5097214bc479868887430e8436f4a418ac219fa2c5c0f70cc2162a332c6651fba0bac7014a3f94f612045304a3d8d121e42041c411010528e67508f0e945f1e045cf4a0996de40aa041c0831476192c449c7411cb1189e313869c8da707a432285a109ea18ea330c0f71f5117be35086bd270e1ad2041c0830ba339d451d41bb9896328466d40839476020c0dd43d187a23bfa0c3cc350efa33ca041c3670e8224ac041850b25ca11a401a90fb07d60aec3ac81871bde4bcc51b41bb810628ec89f848f21f624ac285803506ce0fac3a082bb030e095451c81bb21464f249bc801b112506ee80a869a830f4a3c31f8a3703aa08dc0c381ba85371de44494147828e0c0a133c267053632a22cdc77d19dd0f467f6877d15ee02846014393a7124f14678429b88fa1204644426788fe120463b41c18cfe1a6a0bfc73719223d02041c17f0726020c0e082bb0cc1070651d817f07260464862417f86ce408450490fb050209e485d8a3b07d61d0451f816b0d121e4409491152146102c07a821b202a099c34d8a3d034a03a425d8a0b26f218fc224829b0eb22f3c369817f07a217420bfc59b0bde0ad451781c102fe29547148f9c947f28ec3a086471cb128f696e85e28d671acc5d64a3b87d63e32517ca7b214e28ba51cceeb18e528de0f790a29413406c937840693773d640ea497da3ba334a4bac55d0d3512be6648c9519de32cc2578ada8d8f267c76386c692e71dfc53c494b99222d3a275c4eb25851dce3b98779071d1b3e367840a928f1dec66f4657890629821a4ccc7069226ec32b8cc887274f3c04480510725245697285e68b3f00d42cf48f394b611847ff48dd8d3a1a6c33793c88cdb19bc336834a918f140c62047158e2a2c3c3038a10918700d424a488f83a249ca42fcbe30ef62f4a332ce9b0cca3ada41ec94718cd201674484928f2b40941de46df89661b7a2e9c67504aa174c85c90c10f2a416a149c6472201070672f8e0d1cda39ac73285cb07360a4a0d4c1a9208a06ac7c141a9838206a47c346dfa7a21b7a355ce570d5639823cfc6d90db6026c433479d9c5640bc262902c8f23017c24a45d181d229445278a49148e2ecc28e44a18ba21de452884a118851d1e9e4869c8e3f3f845b546f381fe1e42378d0091d9a0ba481945ef8bde38ca359c6b30de2421c7c846f187360e5c7ca46b3a716412a0bfce3f1f1641f4841817f1dd11a9608392628d1300d4012816a8cc34abc1c945efa09e130482a45d398a620f46fd8c628ba3313c6348c45224e31722e7c105049517362a986968b5f3304668865d19dd059e9e7808902ce0e4a2cdc59b211d16a62408a8b28b9090e673824315b50e3601e91e887170e2c1c6805d21d9166e72384c121291646240911f1ded14363ab81890b3512960ac85ce88f3165425284630c75006e00d90b6888b0f645d143218e4216c200dc01b1f250c1e04c8095060d034e5058f8e8037006c04fca0b1f19006e3c080d31f1e006c04f83211e7a43ac286409f8f02027c3bc828b08f1027e3c0809e83871ba404c80950889027e0698f8f02ae16443bc81c3013e14363bc8ee318663c8c6028c211776120c2c484db116622ec1d9913310e6143483d45918ef2070c7778ee316b60a2c6198f230c0a120455b44459bba0c120e1c64b0d2e3b8c6198c050caa199c3cf8c2082af163c7c740d38f02034a0a9c1530c0a17e45ba415396c217bc5af40d3a0c21de40698c1b03063bba069cee301a63e3c00d8153079244fa0a9d06102be1d2432385c10ef211d4a2d88b911de054c3b040d382ae034c1e78fd30ffa2d340c18b4681a7055c069844516a62a8c60581c3028a20cc44585ae888b055c3a483ed1dde1d8447594511dc5070e5a98aa3260a302a0abc157079e3e120abcf8f0e923bbc2c784450bf21d84475882d038604ec2c8815720c116461b18f848b1f191c39f8fa48387508c7c241b58306304a0abc6a3116a2374a2d85852875034e00d8f8f0c96034c1e481b502ae107c109939903a106d65f880d2830717e45b640d39f1e1d2406985a7036a0fb43b088eb116a221473a8182836b006c7c780d3036a1d242d383ed0ec223ac45a888503063e5c32a938f088a161c474888f0ef217320c1c5a70b2251740c141b58b4e1d2409d815707da1d8447588b5105a508c8188b5281a73e3c00d87490b52070c2c781b518160fb406941b5883e4ff40da41c380363e3c0e1906b07d9070e3a485a90b1e1d84475882d20d6070a2c7d38f0b9e0fb4651858e8b9f192c2108219016e4e3c897945f1ce1163e2c78c0a8b531d2409d815902ae2d2ca11883511e60fb43b04591981630545f6909b17fd163e5fb8af517cd12962ca8fbd123111e63bc8f8516624182222cb4d15e6245460a401b8036385a20bc5a928b5006e00d86111ddd0fce1be871f0ec10a260508ef2850743dc015409f8c7e25f200dc781003642d2026c459082d006e7c990610506013400d8781013e1d24144851d1f1e39d41ea409f8e92252c3b088eb116a20b4a2e8781013e2d1a141d06101a601363c090610826006c3a4804d04fa0d443748f9b0792) (q (ReplayFast.packedGroup 6 0xd1e30284dc851f33046688ceb1f5e3222140c465038100c601780310d6109e607190528483354c34e41b594e6136c52b4011836a0042102cc031872136c60f41c184be4ba20d2c0a109b63fea0b3c6e901ca0d1c195908b060a149c38c4165914643320b0c781174d05560aa8bc90ea22f6a0aac7530eaa33120a8cacd157e17ac562414d869e43ca041c3eb013e020a08ed05918e5020e08e83e121f60a0413c8367217624ac0b08741010605345a786ad071505361f08083029a0d9c85d90fb023a40840a8813b04f2263c0b2841f0e82055488a826b0e12199425c8205051e10d44e185f317c905561f58f8d023a107c3a0864b26f104761f08741125610441b390fb204242ec13c828102aa390c041811d0eae2d3c0e091150d624b940b393d91fe5059e1f08083023a1d5c3a0836721f624ac13c81c114e23efc0aa864125b504761f58f8d08220f8487d83672176070488a82812042059c495815503da19c40418a3704f2390c80087410c7e123c08e416787c205542088083146e40840a683eb227e06441208a77193e069446c901d02cd09060e083e121f60d9c85d8155082244540f68083227e12e421a8a370c82270c34e41c187d61d0420881551d0e3e320aac3e101060d9c0e090fb04f242ec810841102aa11220e0c3e121f609e41b390bb204210442248a3f05ba40040a683eb0b161da41e88653010609042ce843713862fa437f81c08b3b43ec6ec8f5913760a841de43d18b160fac3238f8c848313c424780e907a209022c5c3e10e820d9c87d82792176408420893790891156e2ac8fd68a17128c2f744f3993232b42518c4c89e3099c78d44a18e160952239c0a111210eb62ce8914851f32a46448cc114f633ac6748cd109b6504c35488891106232c89986cb156a41ea10dc483162105360a6828f04350bee01c83ad024e17920dac2fb00ae0bca0c1c0410c7905361f0874104360d940a6892b082243ec810911504f20a0409480390cca060c3ab94771eca3efc21a838b089206d432186e720e214b20dac18304360f8481090fb08220d940a691150716076409d826f07d606d21c5c4110eae3d9421a836521f609e43329021222a04a413589c311b9060e0a6821b06ca10441f090fb04f219948109115025224ac14080390e82060c3738e7506a6112432184e91c86282431a418387c2086c0a68365082243ec810911503b204ec13783eb03064bec0dacfed20c21de47c98c8728361f9c0fe4183829a086c1b2841107c243ec13c866520424454094813b07d606d446a826b040a12e421a89c30be6060a0dac3e1043605341b2841121f609e43329021222a04a4495828100720fac3a084492002390c24781b527920476947911502524f2434a93970c6219a42398fd70e623d9415d811d20250e2600f829c86d302f40898368836b1dfc3c08f05184e3c240da8eee8523164c0af855a830741843bc87811dc630ec64b8c0482ff3b8c7c981831835055615184f0829b17440a686df050209e4370821b06ca0e541f088ab09e20a4497d817f200224ac208902109e61efc0aa83891496128421b82bb071512863ca8406871706441d3871085230a441f0821b0dbe22ac278814d05020fac15a82bb01d2123c810841104de1b841b2874120021a247f9838b096e101c1e18437086a1cc47c789c31996248c12a84f7094113c6140827906ca1d043ab894b07861ab40c5892b0ce10e2637086410b162abc27a8b410dfe19f20a6c5d10299056e15386d8829b086c0ad86df050209e41f0814d02be05fc2ad415b82b624ac01a850a829b1b7c10d88d520020a0413c836507c21d044988389029a22ac495850b158613c437f82a71fae021c385811c89e3115c4338ac30dc20e542c5879f0dae0e9c16e8fbb1c5e17a4278840701f23f5c33f83b9010e387c7e28653251e174a51bc4371c4524c61f0902091570a8c36f4893a24e3012388c67512611b7e1f090fa8d7f15ec7c6429d80621254852415b82b60d943a0829d12560a5c4338b4e87df0fbc6484621807213d42b7458b8f3e02644338ef10071156e95a914489730d9420890fb04f219948658299078912be35086be87df1cdc79a43e187c2086a1a1c6e31bf109f652d8ee28437086c1f5827d0e82435213ec21b04fa004420886e906a20c2402b8343147639d405f8369a90e387a10dc369043609ac325841111250da610d829187d610443a086e1197d086e04183ef07d6086c148836708220eac07b80f50b16156c2b086df006612bc1b4429187d61b8420882910f7e3e32148c4110e8228ec9bc8e75091e1b84665808307d60d9c10d86ff07de28dc15c870b002204ec9f68291097218848858b071dc630840c386f51cee44f2310c5e301d1086e1f5808307de104415f82b9055a0b0c10d8a3b0c421c443df46219cea00441b384110e821a241b48f070b16199422486b1025213e49e492f3251e1d6486c869488933c1c33283a68437004409d841106ce28dc49587410dc23e3473a93790f7e387c665871927da0a4451e8689147e15e422492dd05ba03e436b85e304361a7c0748a471dc6442c37a8c970c42409c855904f1dfe41dc4558afa948f03a48308621164528fe2058233074d03b66fb8f4f099603b2332c0f305c208ca310c6210cca28fc5284a4598de310c26d8c5a8687) (ReplayFast.packedGroup 6 0x106c20b81c30c1a1de45168973212e1d241b1876111d623bc4748885106e346c21183a3227205d468d90d326061ba412a87d50572248212ac433091e1ba41aa841b0112289477e84d318461bb47e8918b04aa31c2269d2911bb6178c4dc8c5719720d1c64d438b85de4c0c224841b082e070c1aa807d0ef20e2c5f2843308621cbc4e18c2320fe515a224c2ef0836105c0e1930320d211243bc8a2d12e6425c26986090ec1134e4b988eb105a472c76e4449a6061ba41aa841b0c9601f4420872b1246112449080b11d391126325815b289203e220bd06905de4c0c3bc88d507162b9a1c7c08305150bbe04182ef0ef215a43bf844885df020c17740b988260b643c682f309d6025405c8f7b0e0e19843c342ef882e3e34269838f082e006c32482ee887315ec7d842ef88260b647d282ef0e5e10e22bac2df0e0d105e04184171e4a0e3a20bc5690df61b0476e87790ea620541b187490d464c142ba8831105622e420b87988df70e3c79284d30ef21bec3ae856923891d763bc838f07a2299c5074753953a433c2ba8bc48df7134c497838f163a0f46a0384190c924de4397872b07a1134e2b486c10ef23a4413884d28d833b4c2b4ca0b071d10de16880f887b7210c935413989da04e475487371e5d0f4616c91791c724e7c512438f81060e3a1a3c481068d0e561b382d926a61d4c503803503dd0e3e1c783d1166a0e5418e826f145e0d8c3c094bb18010f461ca838f07b60dac1e843db872a0e3c18e826f07b60d8ca5d8779191d0f6e3bc8bbe872b1f9c1c7c781071e2fc41c78779072a0c7413790b706c652ec61b43959d560e3e3bc838f06d610da1c7c779071e0f6c1ca44d38efe425c1b194bb19c10fb694592fe87b70c7413783db17ba3b4441888b9126e1ae21edd4bb27120d8c45e883506d60e1409f8a32872b1de45168b95063a09bc1ca8745271222e4477876116d217e430883db196a288a1edc36b215e28221cac745063a09bc9c488b911de1d845b4860516fd0e3e6768779071e33b43bc831d04de2a741b1837d063a09bc41888b90d7211fc559438f879e2a7218ec38f20c20e3c431831d071e3e3a18ec77907da0f6c1c789a911ba1d743af84af0df61e040cc83951dde306c61b86a1180e128c45988bb117e218436086bd2186134c18e85630ad201d496a8f63272e1e724d4c7810ef20fb43af8083071e23ce7718c370d42174464b48dd8ef20fb41c780831425224624185b0895f23cc9ed43ed87da12ba431c78107a90fb6041838f0ef20fb439f8f890f023e3479186471f4a2be464386fb1e86535c8cf813b11760b1c439898b26ca3b5c39b8c2109aa4a7426d8f928df711fc77743ed8ef20e3c3c08c1107da11163028eee87a70f4c1e7844487a72d341e98b3887b70e3c0418bf107b512be3bc838f150d0f6e3bc838f0036415c041838f0f0242dc7c28c370eaa2be20adc6e101e60cac0ad43d1879e0f6c514438f87a2033c2578a1d07a21de4431838f04220ea4a6886fb058e0f941f8877f190a2b3c6678ce517aa29e426d86a313623c02431c0831716182c5b446fb86b61e32257c38f08321de446e83d115ba25443bf94d114f20f241f2813f1576425a1c7c3d10ef20e3c3bc83d111ba10ec3bf8951164209c40508c6308fe535c8cf8891116622ec45e8569117e21cc40e88350a1e0bc44d493391046207c8d8886319c2454437d8745095d28b63bf8b8a943b0f447fe860307a223740418779141f1dfc4a88edd089215d246ec08307a22c72455c27101423af22fec94507b64df21e8c60306d6020c1e88779086d0f462fe8211196a283c38588ab0d3a191c1e848ab941e1bb48348cb508320d6c3b088eb105a22d447786e901061de445588dd23161efc16c8be115b24c146584a0f8832501c374835b184615e470f8a2508a1282650e8a0f145a29a43aa8a6a937716ec80185b9267e05a223cc64108f113ae35684ea936f165c74c489d8ab2227217ec3fb05f90d1606f8344931f038c849494b8c7e1a72498c10d21d124ae22d8de08f0f044c3c345fd810624c41ad85fd122b103c54b45fd922a020c2fe48d5916a235248ac08306d624ac834876111d622d43bc88d591aa1b4448a49319e621de43bf8b1d212e2c843aa8ce0922b2ca448a8b02925741a43b088eb105a1de44554915980e2c2a46ec08311ab23545ca45fd87a242bc2fe48d581062dcc6038b68915729f45698b911e022f623f3c77916e51f4e2608dba8f2b103c8fd478f8ef226da3aac2711bd51d4e09c8e3909ed1cc6376918a8e3b1cfc372829289df0f9c27747119aa64312384d42729ad1b7e24186b88d972f4425341cb82b21f1c0e593508c13182476e41cba0e6072c83c4689812e026c31c467d81064042338c1031c9917362e6869c8ccb191c81c85d28bfb1de433285fd0bf2294a332cff714dd194e3bc91b28ba31e3c5ad43ed9f0a3b8c2ba8f2282a70fb41ec815287d30fa42e8444d87ca113210cc64f02c6086225cc579097117ce33e8b6f0bd7158438c45d3a83e235c2c9828d174a05a22e8c18903a116761a683e51c75162e1e487c68aeb051438e8f4d0ec1149e0a29237260913763e9883089731a5c229823b0cfd11265c583cf17a910de7e38574886b357495e441f8622110419d43e1846a03e21e8c7790717298c627860914a5)))) (q (q (ReplayFast.packedGroup 6 0x285a3afc02f173a0f3c5f9475da06e0e0a32ec58d0cba4b62383c82d110a1c1a3a9c3eb05351c1e1bf872515211bee62b877918a917d67a58f6882a317d40a846d39ef61032355c12708ca2092349c2370321134612a801a878313441e08cc28cc31984200828500ba016410746618572198420a91c31f191986142805d00b2083c1fd930e8c8b00bc4c843dd805e0f72142c25d01060a122bac4150c8a1b8c276866127d22ea4396873721ce15d233ec4b3274627bc29645f784e217da332c271257d183e0ac93ca8bef020c5a145eb8bae177412f45d3a1fe3fe22dfc53b0a0623da2cfc5db2731164608787890f720b8c28090728a1b1f3442885cb0a922a6c349450b808601ec4c381051fc513461e0897c896f3ce478984b7109e06cc6ff44b79e262b046f844b18042230a257c0e525711076146816906de1072224d4171421055e3998156887340fc2a49046885702240ed85be805f020c01743e387c639a21f4c78f135d0f8e35584c5099642b21ebc28d0b790efe618877d110e33ba017c3bf07ae00bc83043d789de0efc01785fc87874e5c25984b708d618d21dfc02f077b180c58340c39422295c0b689af01863944502435da2ea0d721ddc779110d0ba6174905e86f341c429b435da7da075a18acfeb0d710c3e656814515a90a5e1878e9e84ff42045b3402f8c0600ba0e9c41b26f1055e39b873b07c5053e30394c6805f00bc0a7815701060a5c50981d312de12047c2877d29a6290c45d86072991055e7c6814f01061cfc0ab8757283e296c13f836d1e3e1194268924d1ffd09fe7c681570c8e1cfc0a7808326f210542e94157805e020c0a783151f1a191c39f8a130e9a0a5c7d2835d02ae09fc3778f8504e2142c4b741578106191c39f8fa5062a1b849bc906313f64cdc041829706ba1a845098a1906f202847c2833702ad0de6041896f180e11fc3be87970bf6290a1aecaf715ae2b9218acb8114da0f5c60c429794fe30d41eb8b9284ff24bc54083d71871074e5308c0f07ae2df20a7c14f012e23e40a7802f12f5053e2778153029e020c1e4831508261ba41a882970b3e09fc0e983e91e660c2214bc02f11b600bc0a78ee3010612040c38f8505320a5c35083790bda17da18ac0831f0a0f24017814f02a63b8c0c389610d4209c414b81890a1a282c61084f10b121adc45d888b0b6204ec0e8429785320a5c2c8829a8557161c2f68b648533500460c429798e61644664429186da45e212dc05901b90866259883b0a6906b63568b3c830b32542418cb282af09c418a414f89de054c50581530c8e1cfc7d28153005e0f240c28297095e191c15781d702ba053c4d98f4113da3df412d81571331061625781ad0c8e16540c241ad852208640a7815d20d627b49458f7d03590866257906b0c8e020c043890b0d2e1a741de823b0af2086433f41ad81060fb423a82c51e8e0d74386815701f206b44ae8fcb030e3fb47c98c211e6e136c377842b01422cba148c647131617042cb8493010a075a12dc29913da191c39f8f3b16820db4334846501f20eec8a542199e7619a4809417f8dce41c40bf94871fcd05fe373907101f220fc12b41538c063e3208ec94719e5034e08e8cf2805f08640a980d302fe007c0178083050a5084a0e831c84332774069417f9302034e30180832022020c3af83c902a6034c7c7817f0a1a1e043bc8f851dc62be46108a0b04e2224a0bfc2a122820a443ab84af063a2f0410c415b8e863f62069c0d30106096c777878102fe1de40ad8ee30f7a306a12dc0831f1e054c1e482ab077e0c7432383ed13da170476485971366096c0c2c60f030a26621dfc64702b226ac3e142ab82a63e3c20a831d0c8e0f241f689ed1d921ccc1558998875f0624653860f259a4f647f284b1075d056e3bc815a86e31cbc6dc42a18c9a40e210cd34927b615744f08c8105424bd205bc0b70431054e1e48153077e0dc4a68867c86e30d443748413010606242cf914b04fe19940e9831d0606434421c8f9716f2382a13fc37125ea0abc65341d38dd2104c041827f05460aec65381d306e205c21dfc3c929a23e3a0adcb9507b230da0a9c15307922654041901102a611240ad417f890211fc5fb415b82a610841e486e906a21b4c7c7864b1e3a056c1518303061202c415580710af217ac34d415b8842434c04181c306a20f240ad817e86e31cbc58b417f8ef21e040bf8eee82b7108432586e91e3a0dc49bc88670e5e248c1e183bf030a056c34d867f03d24d4a0adc58102b63c42369c15320d63e3a0a9c69902a5055e0c281d482a7027c041815702a61de43c088f318091b3e3238fa48d83282c328c2551f1d15d637190f30dae4b0c0598e0a84e71b8c32884150f0a198212ac08304aa0f24a1a82ee84ab0bbc12a827308363a22224c34d089109ce177825504e602ec328936d06aa346c200944484e715d4177827304d519862768b8484e709542ba82ef0dc6435c648865108364de40f8835b26063ff44918da91b360ae415682c31af2362c68982731a5602cc51294188c131f4c6e2457585de09542b4cf970af61b9ca10835b1fce01f47ad80b308f5134e23a806c8893106c54b41e58aea079220bd36503d21b4c4fb81631ef61b3a12ac25505de12ac177838b86b601f4a10843308624e147ae89d484ab0e2c17793030892) (q (ReplayFast.packedGroup 6 0x3f7a001c00d207e411c0019041022238b400e9043208e188412e80132079097629f80431525004e820845d1fbe088c089903500d60074821853f0c4203ec00990331a32464425380eb8b8a4112009c05b02220074821801301d6060e17b828481d738b40c190088007000c009c7ab1102004a001c01d208614fc31080fb000615ca009c621003a410c29f875880073f7c0888e2d00d60074821853f0c4203ec43d8877232203ac03980031c0a004c0cc81a31f66129c2e1902481d7044c81a80e706260c3482490330daa03ac22382f9075503ae0888e2d003a03ac821400d803a410c823853f001a16b4820846904ba3b3408881131c5a40d4189830d0eba4124819887b073e1e94075c51b01d50976823801d208614fc12e87b711021d7212ed047001a16b4820846901be20ec7168117206a3f7c189830d209240cc1cf86d50a02444448689550c8640247a293bf04ba0e4241dc01d208614fc31080fb258e20ea427c1f51f6520ee7ef803d0c4220fa2d6c01d208614fc31085ad10f621e43d28865107640d408981171d9a3f7c716803d107f3bb4822483b803a410c188830d207640cc41d87fb207920ee489861d0b151fee073867881d703ac81e45ad8c42007482180fb0ada14142818ecd207a044c81a83130b59003600e9043208e14fc0068ecd02221d747168fdf003a410c31080fb014e000e032887b10ee1e94039800300f51d76310801d20861d6607d85728cef171c822400d801a3f7a2d6c28720910036046801d2086411c29f862101ca16b42e18677108601cc0328001001a38b408b903509664104282867109c20b8c17582e70d86402499890328cef188400e904301f621dc2b685050c5f12cc82045ada08e088c046801d208614fc31080fb0c5e22c48e988770c3215b428085050b5918be310801d0d362622310c01d2086039c82284c9098640f433c903e8beb3d142f5c39d208116b62f490408b4b07e48b38c7a8b1b1b54a43458b88023eca2a6c4cd098e40f424fc287207d0e760f881f51f6604a424f4261934a3eca00ec01d02371c2c82440a7837a411200ed045003a40f408d9035062604647168065022a3b3401e808d1fbe03ec2668eed0f42029c823854d044622c2053c11b023204547668fdf003a40f4716803d099a3bb43d281bd00ca40d407380a71f6607d410e89691cb641042a59377207d029e3d187af0f42007481e811b206a0c4c08c8e2d00ca0454766803d011a3f7c07d8261170e22c481d821f1f06029c283904123be07c4406834e814f029c173834f880240ca130c0e301ca037c2a58547207e4104a388631069e441200ec11b206a0c4c08c8e2d00ca0454766803d011a3f7c07d8d8121ca40fc2a59045098e3bb43d087a30f5221445c388b10f5e209c81d8223043a087c8238fb31f060074804924905d60e7200ec12f0232037c00e81d71d4a40943ab83b10bd63efa00ec12f01be00742e185dd0bae129c22b8824803b04bc08c80e301be375c4e783b91f7e1194130825f003a18bc2d244dd83223d121c9cfdf1c5a068c0d7926d1e890d0e838890486431fec48f427384e609aa187c23916dd0bc60ce843483a717d46fe4187844222c208ec18713d604741aa86e903a60bc461193f319be387c2bc8a2485e333cc4a382f10ac21c2c34d42f1823a074c1aa841924420b6493882b1857253420e9cd1b0239072e0f68620823b04740e5860317b6020c5c9836319d22ba40e98cf105620c3c3ae42b19e4a0ac215ed41f0cee296a158cce903a633c4351808315d2180c5ed8b9306c62c9c0e58ad5191a02841588cd509b63fec23a884f198a0554036858d02764832158cb2703962b5464680a10c8e33a40e98cf10d46020c574860317b62e4c1b189eb214216546628f2918f2103c40b875915920bc46f98bc1066e3f5453f934702ee3a3a0e9c08319d22ba45c981cb081e074c6468343195a0c3c3018bdb15ba29fc54a8c6a83a7103c0418ce915d2180c5ed8b9306c6072c0e9873f0c8e4de20e9c501195a0c3c49a83831fd620cc35b888b0641072e41d811d0ad20474593860317b633a40e5882f0b163cb20e5cce9164e323408e860317b621bc0e98cc5039632b449a858713aa1f1c2b183c90a223cb404e883320f2222c09d889083970ddc6748ae90c062f6c1b1811d164e072c53f83cd02ee3cb441588372272108c26e93ff00fa406c15882bd1c023dd20e9c37719d22ba408e884f10c232b441f883111720e4c6468ce906ee2ba42e1811d109e2184656883f0b5a192c0e9483f8c0620fc5ed45ad906220cc45c888b0d6e1c8444881b90b59218608e8ce9109e180c5ed8b270396507c53f813b079a3d0a427c47514b624d241fcfef239629fa41dc0831725137603e93ff0c96106c109813b042a02741e4833710762c9c674827109ba0e1241dc34d00f9205608292848ffb19542a290be8fcf020c5b347d5805e1ff23e9cc1f0efa33623e1c36317ad0c560a2831487a700bc1e98b8117920f2c60c47bd8c624bc23cec0ff13a112a62a98fc080ff020c7c240198a961aec03f80ef0032001c6c784a88f2f024495d447b926611ea3c7c2c11c921aec1548e2c8f133d6c04a847a895b4aac25690910d7640f23c3c1230c3a08a20a6c905029a44123afc02f144e00bc5db83cd14a10f66017875f07b2) (ReplayFast.packedGroup 6 0x4a4c3fc888102f6014c2308463207e41042828b0c82f70074821822b1fbe000c009839f25261fc43d7868f032e38b40888ecd022e40d407d8ea7014a05ec282846320810e7e110821f20760bf64e78f8280a7044476680030e6a1cec06f8d81008e01148048f450256014a115cfdf0026000c39c873501c636040cc81a71d1a3e0a0cbcfdf0026007482180e7032e3e0c822822b24fe40fa131c1f904c508ae2e48662837b41040498b86832f000c00980e302620db40cb41818026000c39c873501c636040cc8e8d034505ee00180df05d640240308f7a8103186417e404d80061ce439a873b1b020b9c0c040138006007482185c3010240f402680131c5a261c3d087a70f5621443e687f51102244481f85db208a3e0c0bd880f20763ecc1158135037a3f7a17ec913208106f63478e450b7e07c44d2904080270134040903d0b86000c310801d208603ec08b8111002640d47668fdf207e023428485db208a3e0c3478067043e16945dc8f45209201440de87b10f661f4444c87f5101e184c3148fb30b4e07c41b38966837b000c39a801d208636046f192ed03e207d417182e71f660bf4819404d809a3f7c009903f0bb606a682281a71f05004e040903d02223b34024801d208614242e1891110a621943d78012809b170c040903d003a410c71681a9207e010c02641a98bb606a2040c01d208602042a0853d093e41220c0ce732065035e716862123ed02068228081030238b406b81bd1fbd060600187350e76037c02a81810bce11847bd41819fbe044476680550b86000c39a873b0c42007482180df076204c42ed8875207e07147a281f9008a2cb482084631ef5035e04085c30006188400e90431c5a3f7c34781811f060ec409885db1d4a40fc02f8e950fea226c30985a7073e087406b439fa52607c40c8c08302e1060600e90431fbe05ec3eb8881125905ee2e18003101e035e1ff8fb281033f7c81d80d71c5a045c02a8453208a035c7168117206a1104188822101023b3404685c30006188400e904301c6037c347817b033206cc0d38f451f06176c936903f06de01ac22b86ca82f702344b686f281af08840408ecd011a000c310801d208603ec032803d208a1a3c0de8eed0f421e9c45887f5062e20442018fb2810300748218111022638b481a8fdf08820884040904480070074821800301ae3b341cf903d02f606046c085410a7a14ec824903f208217542ec851b28d9060682281911c5a3f7c0de801d20861a3c759817b0b860e7c81e8fdf032238b4001801d2086037c6c08005007e01047a29009030240fc3318f830bba175c355418182f6170c7ef81911c5a4114001862101f6176c7c1821f0df905ee82281911c5a3f7c0de862123ee007482180d71d9a41140c88e2d1fbe06f43478113206a000c07d87a70fea05ec0c0903a82f7039c4e5894b02f50e7e82281911c5a035c7668fdf037a0074821868f022640d40018621001a142c3d387ab0fea22042df904108d21d7406c85cf0876110481d8aed12ae4a621cec53b2081035e7ef81911c5a00f482280030c420074821868f1dda06f43d187a70f561ebc3fa888110223ecc1ce903d073e140428280d6873f188400e904301f6038c4aa80a50ada3d1429d85ea873b06447169045007a188477687ab11021e8c3d7801d20861a3c00180e30a12378c2df89550be9098e1ce8f44832341140018621003a410c07d80e302223b347ef868f04c640f4284819103e207e40fa8f451f660e741d390410c3214ec1ed891283230444766801d2086098c81e8509032240fc8228fdf0d1e045c81a80030c4203ec6f187b30f6e1fd4440856d127a03648249293034e4f442ed8f8284c706443fd903e832304447668fdf208a000c00e904301be3604131903d00aa064428085052082118c316931726ce1ef430c8fb303ea08741cf88e503ba3d1408f81251e2a3e0c2ee81c529190e7e3f188811305064600e90430a7a3f7c0888ecd208a000c31080e3161a21ec43c919110ca1ebc4aa8f450026002425385c30b923e0c0e28190802704447668fdf12aa3d1407d80e3014a004c0f8839183ea186417cc3a71f65098e7ef81111d9a188400e904301f614240248b0d10f621e48c8884b0f5e497c745849d014a3e0c2d38f4503e2246a06bd2552081004e07d80e312aa029448f85f4801b0444716903f0c4203ec021807b0f421eac3d28881003a410c42889110b863f7c08990350a7a01ac31080fb1e2e15cc820868104c63ecc047821d01ae3464824858d2065000e00e9043208e000c34190448007411c006903f00063b347ef808d00d60074821853f0c4203ec111801300e6465443b825d0ada38b428085050a12410481e805526e5004e009801d208614fc17c8e2d022e40d4188830d207640cc3ae887910ca1ebc1c8904108ba1414212858a8723007482180fb01ca1b541c8890d20124cc41718401109e02a21c8c5010a120e7c231903c85f30074821853f0c4203ec12e887b0ae5097601e86210f4a20fa009d049002640d408b8e2d1fbe01ac310801d2086038c12e88f510f621dc3d282f9114e241c37b82950332068c0d785c309b90be631080e323221e9472789a3120e170c7c18199035e137212ece2d007a3f7c046801d2086188403987a1107d004e046806b003a410c31083131262))) (q (ReplayFast.packedGroup 6 0x40d482481591fbe043c2a083130d1e087c0808ecd2642140428d88690126410206fd045007a410c00080df0992133c81e8e2d0b6a16dc0e2842a81bf411401e904301ae40fc08b90470d0600345268159038a044471680df0965045e9778ec922050446820904711b231647ac928c81bf411401e9043099e035c81f85a7001a170c2ed90470d06184c44a88991fbe229c3f98223052a1df42e740d7a08a00f482184c30e3d02ce3478fde815314bc92c9174809b17142e490471f563e0a01ec001007a013481e80a92082116c9488ddb208e40fc2d3800d208a12fc10b8fde815300f4000854f0b05013601e8001252240fc03590450b6e017c0068d8120a212bc2c18ddb1f9e14e42aa9047208241242e2928f0e2e252481a8ecd0626014c716808105763f7c7c19009043e040201ec03d207e439402640a785d610d2026c9b70eea164c86e403d936e411401e903d0eea3b242c9804c807b3f7c82285a7001a14942898ecd2082117401e80811c5a131c02982170b860c3c8234081838a4902029c4c700a500f628990410a8614940bc8ecd1fbe01ac82285010b4e00047c185c90102029c263803c814f3f7c7c1821f01fe00340ea82bb0582402481a8047121a0bac3d887ad22e61f445c3830d101e40ec2c590328103172422e800d042e490c671904710ae18642a9867b21fa08d4039c80f1f65014e4948906809b437481f84bf0df617242e28f83208e08e48ea400d801a3f7a01ec1db1c5900760818e350149003600681a88027142437c400d801a3d140d99044801b06640538e2d0002076c0938199014e38b4028808302d24cd432791a50d26064c63285b8800f020c0b64003810605ba000c0df01c6000c39a8fdf00023b340888e2d001a07c40038199035e0e4c7a2836500ae1072003c0011d9a04447168007208e3f7c00e90430c424f048fb400d80023b340899035022238b400390471fbe088c00e90430a7e188407d800d0fe61fd43d289712066004c7bf807b201200ec0c1401380060004766811101c606641b68392801b0004766800d022640d40888007208e3f7c111801d20861a2c00180fb01c62bfc1238441033240ec1d883928003001c8238fdf003a410c345853f0c4203ec046804d0ada21e443b887d0f5e1fd40098aff014a0004023803d00e6402471682b3206a0ce4054401380a63d147ef801301c607c40fa82f8809b00748218509009a40f2029c01d2086001c8238fdf0d1614fc31080fb008a07e4040903d009a49d4052404d8026007482180e70a021414a41904080271864009804d1f66014c76681f51fbd014e00380030c32013448c8fb3002607c47ef81f31e8a04ac1b38f32809b00748218007208e14fc00180e307fe40ec201836d045e40cc0268ecd0222044c71690351fbe25c434584410fea173c0cc8392809b000c1ff903b080640cc0039047045e0074821853f01f6013481a81171fbe38b4032825d10050136001801303e2100c819809107fe40ec18b8007208e08bc00e904301f6014c7168fdf0d16013422081f904963d140cc80511e19014e00e9043000e411c29f8621007a5392009cfdf003a410c00390470a7e000c07d80e30d16088c029903b00263e0c059865f115e1fe412381a7208902ce0038677208d020628492751bc5014e0039047003a410c0268aff088240d408b8e2d23d64112026c007208e0074821862123361fe2009c1310446273c1d885c3031e197c0cc88af0ff2091a006c01d2086001c8238fdf0d16044407d8f83034618a43f987a501ad001e0018621003a410c07d80131fbe0e7c003903d00a638b40c0850b00861e843d187a70fb61ebc3fa80811f6600346f18245048e3b34340811304f240d430c844103ba40ec09282fc801b004c4e580b31d9a3f7c0408fb303e63d1402b80030256001c81e805303020034310801d1c5a142c3d08843009a410c06f8619122641042348e1b1d923cca040c007207a188400e8053030238b428587a110860134001904301c604d40f789a5010102ce003903d0c42007402981811c5a142c3d08843009a3f7c001904301c607d41318fb3208204d40f786191225014e02680071fbe000c07181111d9a014c0fa81f91f663d1409a836703de0144764817080a7001c81e801d20860444766800300263f7c1cf8de30f5a1f6c02989cf07fe272c7c18e851f65014e08b804d0c42014a026c007207a000c0098fdf073e188400e904301f607c40268117022240d476685091bc61ecc3db87f5110224f4824847b20761104124868f208901360268fb303e2001c81e800300263f7c1cf8621003a410c07d8e2d0302142c02189bd0f421e9c1228ecd0fb61fd40898247206a1a042208279207618644e781dd024a3e0a026c1f1000e40f400180131fbe0e7c39c87350e76188400e904301f636040268e2d0302019428589bd0f4a3b34089800d016640d473994712066410429d8d18809b07c4003903d1fbe188400e904301f6045c08890351d9a14246f1804d0f6a1edc4138881127a412423d903b08820cfa003c0072089014e81a8fdf2076114c54f4007832e38b40888ecd022e40d400180131fbe0e7c310801d208603ec071868f00a607d41318fb32082013429d86710806000400383872065014e11581971c5a0444766800300263f7c1cf801d2086) (q (ReplayFast.packedGroup 6 0xe42003c04d2082150c0008005074a3b34023903d0a0e012422c9045097e0024340800d0b924aac671885310ae186442490fd1136001c243880f0c2a3ecc1778ac3074d01360008005074a3b3424d904500121a0400680731f06172402684391fbe02049f78fb281032a344084073a08a011c81e84bf000a003448d8e2d120e1e8442888e7208e477c0cb404d800a4114023903d097e0024340800d0b924aac42b90fd1136203c30a8fb3063a04a40bc40478012011c32485b7000a020c53a4047a08a00140048681001a0004039903f00d6040482188cf1d9a02340be90410a86011c0408e2d120e03f402987a10f4e170c2e285c9009a1fd48238f830aa608e47ef8a3910223ecc04b80f920260c2c0c3903a8103011c039903f02fa41042a180050202410c4678ecd208a0024340800d01023e0c7ef85c901fe04ac37d81f525e6178c33782f8808f01cc81f80050202410c4678ecd208a0024340800d1b02131c716808105760b047c18fdf201240d410f804705d6107c753903b03ea3ecc1fb928e82fb040464990428203158c0c040d781062d12039c05f208a00140048681001a0004230817d034638b404480d7038a169c7c1811721ca410c34d81010c261bec44a8def0cce1f341d380728347068c87290428347068c766817d032a14140ef9040832b003482284cf120e1eac44087a70fea03f400280090d0215b429f853b208e41044d281951f65068e00288cf03031a74004417d88c2017c8228005001a0004019802d023e049c0948f831f6608940c08ecd074a045c0be87d71102068c7168089091612520d1c005119e410c00083a5208a00243408109099e055a0c0c461024e3e0c0948fb3044a047c82280090d02003408b817d0fa21fcc0ca4125800a0024340800d01be261c90088f6800b00244ea8181207a00147668fdf04023ecc10e800903e21a0400681251c5a010c08282470fe61e9403d84cd208904960028ecd04023ecc105805703e200240008d81208a02240e28f83034604943408d810a2e14a482090e7208e18742e385450451068e42080c08303001476680091b0206044208eb482af140428d839d0ad9001600489d503463ecc7ef80051c5a055c81e8009208a025c07e81f10d02003400090e5207e131c48387a30f4e1ebc3fa824723d60884823903b0aa620247a49033101a40d20d1cfdf000a38b40ab903d00121a0400688110fe61e9448389d5208a131c0c9d0e5207d0016002818193aa0022095c21f0c52172409587ee800b055c81e924102b20014059903e800b055c81e80811f0607c400680090d0206047ef86290fe21ebc3f987d1043e49040ac90450b9205f400284bd0149060e82483132069055e0c0904508ea00243258d8103063e0c0c981971c5a000c0e28a5b21c2055c2dc41979f660024340800d099a241c3d387f5032b20447ef419383063e0c23a81f100121a0400680011b0208c41018fdf032640fc25f8459032a14042848507208641047e781971c5a10f448390470f421e9c873863110a21fd4859824705ba1b3406c8c75095a170c95341978006071452d9024832b0124006817b0df238b42d3800283273f7c0c18f83009207c40048681001a36040c98501014a1ecc3fa824704460884823903b0bb615742cf89cf077244aa0c9cfdf012e01240f880090d0200340008193014a1eb43d988430fea091c06c82230442411c81d855d28e220247ad90412882537a0c9c507034641020c1c1830b86172481f8009009207c4340800d032a02940c987b2832b141c3174183801201240f8800d032e215c3d98183014a40fc2808507208217a430c81a31f6608940ca41a39f7217a40048d8104063a1a0cbc1f100121a0400681938fea18a47ef418388b212fc0248681001a360492f84a72486410c06c854b208241247ef86291d4e1fcc3f887d10f5e1c3c40780a5206a3ecc28082e7285e40ca0c0c0ff1fbd05ee48380fd259105e604189b482630c2c07c412b90a21f34253801702f9000e0938051038a000a088cded1221037e00085010a1200f61d28ecc8013002481e9045007a38b4266871e807b1c7c06f9043000200f400490450c1a07147ef81110aa6376c0418b77127240f46c084bf207e0aec25a9009037611b45a2837104e21802088d0450c1a24e481e8001208e3f1496686872522329c0dd86c118c2120465240dfa08a00f40048fdf207a13243478a670ef23182004c03d001224e482240098b86037c81f9045022238b409585010262410c7ef853d098e2c3443d91910f4a129c0048eec8263003429285131d9a014c820412b81be40fc263803d001a000424884632082014c9218ecd10ae4c8410087f51fbe07c47d991eb043a411c9498ddb2085044602f80010112017c01e8111010605c4822930320da2fea088c03d0961037e02f803d2479035e0418f268167017c91e403d801a00f4821904501ae40fc06f8f830202044405981d51499045e2e185c70976157482340b3807a410c0599044822300f4821904501ae40fc06f8f830202019c7ef810d0d1e087c4c68117207a044423489b7118e410208bc03d2086411406b903f01be3e0c0808fdf0d1e263410f810d00ce1184088c2c1291240d48248e3d0a820c4c3cd410180ce000426484cf207a38b42da85b705760b04143842b2012) (ReplayFast.packedGroup 6 0x410c030804f208a1a0c29f809b000a3d14006800103e22474280851b207a012c2d584c900c615b443d91910fa2212c44c88e7034212142448617207e3e0c22b82ef0aae04cc1b7900c80c700a4821810d1fbd0186716810900c100a600e8ecd09aa00046c085170052411c03181f1123a03067168061020a3f7a031c0630c663604000801d1d9a00a48238517208a03045da891d119e3f7c716843d20790306031800526ca000400e8ecd0a2e41147a28fcf0182233c77c903d063a16ac55f40c180c63604000801d1d9a00a482385170a9e411404d84d503ce3f7c11180c109f203f4716810500c103f6361830b009e41cc01c82e305a6093c70e903305962af403a40c18d0e00147a2800d08ae118c234903d207e16ac25f85c50199018e6c08001003a3b3401490470a2e153c82280051e8a0034a4285e909ee40f481f84571fbe16ac25f82168053145c31882350f7a099401480250d5a081c06086e5229a439c8dd401da08a00147a2809d008a3f7c07f81f9003a004c82380631f6618c486f903d0b5603f47c1819b0d02217207ed1df082a4c3c42e40639fbe00147a281f900264114091821d01021f2427f8063207a1fc486f87dd1cfd007626a80fd000a3d14822800d01fe088c0fc86870026091c03987f3207a4644473801c81fb38b407e8060822338b403cc2c1206901868229041000a3d14716803f001a018482186830a7e3aca030d0451c5a00042a780610b0600147a2803f001a140428b85131d9a40f4266812902f501863409045000a3d14716803f001a01e43d087a710a2226c030903d099a16ac4738613207e170c259407b800a3d1401f800d0a9e1544820903f098e1714494807a80c338b40309009001a000438b857b0e1640d482481070626540c3d48827232e0cf476682e327e901860308005024a123c5c48110824b00147a285010a4a3b34092812983f23f7a092c0fd000a3d1401f800d2761044694590f88207402417590350e2e004a080c46305fe17a2052c4c3003b4e5481f401789924112009d043020600147a28045001a411400e903d099216ac6f180130f62005c0df401da08a410c08180051e8a011400e846102024104282853b014a1edc44085710d063f948234101a72a00768229043000a3d14022903f098614f400e85052082118c7ef853d000a3d1402284c3003a1414820850102060034347898310fa1fd4123881104463ecc3de904681bf0004002851b264238dc9b740db8986411206bc78b1eb1032610f80051e8a07e407f800d000231ec2d287cf0fa21a043d787f312aa14046ed879d208d02a60028dd51e89018e0028f4503e6048c006904500c64a0c7168073207902060028f450fbe497203ac00d064e0ccc81a8053207501ce231805508bd018e0028f45043a15948218063020a47ac0db9047207a4bbc86f903f0c32131c2724063843a00147a281231f06018c7168105087e06dc3ef903d03ba186486f4063800a07447c18f4502460034920903d25061f143e693a7101e40fc2e194a280a7042c919404d91ce42c49414049800202647ad9047000a3d1400685551fbe202408582231f6607cc30e824726822392013c0051e8a003400080c90882107c766824b05c6009c0de87ee800f001c23089750975011e0028f45001a08e411a8f831fbe3ecc0f986288013261c90085be800f00147a2903d2086000482280071f0604847ef869b043e10b40fc81f31d9a3ecc11a89cd0d39001e4ea869b1fbe40f48219045099200147a285ab000e075c5568239000a3d1400081f903e63b347d9804f017e27348ef80a8800f00147a2800d204a27fc0f98fb2800b00040048005008e40f4003903f00923e0c093804d2086037c862891b1c5a06540928ecd0a7e14ec04a805700c63ccc823904102d6176c234827b14710136003903f0aa2013400384b5207d0136003903f008e0014004846b13da035a024c049009a001c81f80090d36014601a8fe4809b012401a800725ba40fa024c007207e011c81e9045000a002402484c9099a410c7168051010605c43238a5b0b72165c86e404982ea001c81f8047000a00246c080491f6601347168051010605c43238a5b0b721ccc39d94a5218901367ef8047207a411400280090d0200340008075007a07543d387f510223b3404a805700c60e940b58d7702d101260269047208a171c0ba8047207a00140048681001a3f7c0298e2d03aa00f43d3889b0c26169c024405380a21bec52d8190809b05d4023800500121c4c4f6804903aa01440c8404982da05ac02e90fa807b010c7764007808e40f4822800500121a0400684bf000e169c32385b9025a00f47c185c926ae225442887cd0a1a490c407904704c2410201ec009000e191c02385b9025a3b2452d85a7207a116482284bf000a1a0400680011eb23f7c7d98217208e52340e28e2d0086041403d87a30f4e21243fa8e8b1022140401e4007800a0024000800700923b34031804d1f06049c0e48f32809b4114023903d097e172437d90450b9205d40038001000a012476680630dd6126c023903d001200346c085e30cce19bc20980db21ce3ecc08890428093001c0048047013a3b0a003d045008e40f425f8005001a00041d28ecd009a410428380071f06246c7168969120e014c3d085c51086411c48f8fdf0472))))) (q (q (q (ReplayFast.packedGroup 6 0x7cc05e8fb305c608d407c8327230640d2029c221000e410404988b10fde00340298078808b08840028f45001a07e400980530e1e40d200ac069207608848229047000e410404980051e8a0034376831f002a40f40608ecd008a03fc0fc8013019a037c716924103a24bbc81f806b08ba392c992878f0fde014c81a40df80ca037a066c0051e8a030476681f901fe005481e806920760c7c1109045208e001c8208093019a38b403284c7232a40fc21f92ef1f0503360608ecd000a3d140fc80ff002a40f4034903b063e088482380072082024c000805501120744977903f00d61eec3d782bb02062702060c015207a411482380011b02030407e8e2d00c6033207ec4cf098e064c82140c180d240ec18f8221208a001c8208093000a3d140608e2d00ca00fc08280dfa29e3bb2060c015207a01a481d831f208a411c00280011b02029481f806b0182033682185531d6a233c29284210dd2439c2c140c18442001c8208093001a0004086868f274a4a1444081f102ae4c82052d2ef111d0056034903b063e088482280072082024c0028f45001a16ac01e8e2d002a002c035903f010201cc76640a3800e410422d80051e8a012c0068485108e213442187cb09be052430c81f103e63d647d940818a0e386200ac0072082024c82280692076088418f803d1c5a00147a28015097e40fc0398ecd01fe141c7a987ba80e7411c0029273254250f200ac0072082024c82280692076088418f803d1c5a0054037c10b00f1005600390410126088418f803d1c5a116c0028f450b56012c00691950f764c943e4884b233a1fbc24285010a0e3b34027891d20e607c41718053250640d400a93d31bce40ca01ec065099a04148a7803c80d341148238007208200147a28001047601a42a98f6d206601cc81e804b0b56116c0378e2d03ae01942668105007a1e8c3d28849090a141c76680951eb641243cb821d043e3ecc7c1812f20264b12037c0051e8a4114039903d0b56411c0039041001a0004037904912663d6c76680970a0e38640918fb280df00147a28073207a012c823823b000201a42a98f6d2066001c820831900de3d2404b80951f66083c7108ecd1206141c47f406f800e410481986c5207a00147a280011b0240d415d900904a64e6c71888131d9a21ac0378501003a160a039d04700d201cc716823b0002154c7b6903305760b0480490350236042c00391a7208101ce823823b000201a42a98f6d206641140039041012600147a2800d020a01cc263854d207e412448b92ef0632170c7da8f8280e704140028f45007e411c11d800100d2154c7b69033208a3bb43d187af00e63b340fc80a3101a1bc415a903480e71e848da823b0002154c7b69033000e025475a8f5b09520b8ca20830b059901a682280051e8a0034821868f00d238b401f8eb280d30b0400280131d9a49cc0e88083208e410c08690450d1e018c034903f00d6013c00080951eb6412411d80072082024c81a8e3d062608fc2c8887f2322087441392431f660d0419e82bb0b8604bc11e90090e8e2a3c33a89f7127101a600080951eb6412411d8007208215747b69033125619e481e4063a08a001426484c324e640f481f8061a5de074202cc8ed170e207a009c0051e8a07e40094029a01619d200ec91d108241ca003c005003a3b34030804f00e6001c81e851b0201001e0318073003a3b34030804f00b2411c0148fb3208a00147a2800d000202fc28b851b273a410c81e84c90d0616ac04086130b86001c0348150810300147a28123001a225c8ad8069250501ce00e8ecd00c2013c02c9047208a00147a28001207e171403980bf0a02145c28d9043207a244462f849c80e701648239045207e171403080051e8a00a47d98123003a3b3400681f1009a40f406f80732086029437d406180b2411c26a80c080b3018400e8ecd00b202ec0028f45208a146c81e85ab0a2e410c264939d00523ecc55680051e8a01a60f98fde80b300147a2801d1d9a018428d903d0a2e410c9ce850100523ecc091800100b2018c05e4059800a3d1482285ab00961324006804f00b238b480489870f4621248ad8489029609c457e4061800a3d14030903d0ab200a47d9801d1d9a41140348025009e13dc7168619099a13947ef406980c240f400e8ecd000202fc031c1f11fbe00147a2904500523ecc091800d25061f240404061803a3b340008d8127ea146498b932108422f1a014c01d1d9a411404d80010052410c03090470ab218c411a80f9290a0c2c81e84c900c607c44d28021006a04d405f80bd100e45e428082e31eb60c9482490350a8220a2031c0292086411400e8ecd00c2411c2ac8631290a40f40028f450b56012c0318f831fbe1a3c034406380c2411c11a8559003a3b3404d80050002477c09780631d4a3fc41b690130789018e00e8ecd00c2411c8ef8fdf040e18c40978559290a40f411a8001013603e40149043208a013c03185010a3e033440382dd03ca3d6c3cf40cd899200147a285ab0096115c2348485207e212c43d8b0c80c70074766804f208a00a48218061208e3f7c3478631025e1564a42903d099200147a285ab046a026c006907325e251c427d8457207e28d406685c3148101860149043208a003434180611fbe088c08682470ff2220405288f480c3007476684d50052) (q (ReplayFast.packedGroup 6 0x7639f82e1006e1252003c6e70c86104c01380071752089c0e18351003a0c2418180b505a2382c8388718803b001c373864308261dbc11381c31752009c00e82d105ee0d0a00ec3510e5e104c0e186e7060a271c05a8f5b0e3215ec2bb8a251f19001e01384130dce190c31884e7000e1dbc209872f06a24054a4b840b1eda02d42bf801c800f009c27484e70c62026c32184130dce00cc01083750d2240542058f6d1ebe0b4405a830906f2008400340278c861a24013864308261b9c3c28634804f04e4113802a803b104c3738305061214dc16a8fba802f0664004840f239100560418b1c8027106c182840126d90036017825505d9002e4d7909e8013020c3224007900a2b2a000c0011fbd00162b0922080030034000800b044600548218013021a1a2c7668005207a001c280932103e2091c3f98017002a004c7668005207a001c280805b24ad001e00a80131d9a001481e800b20861a2c32a8001000e01940358e2d207e49cc230869b132e12d407b80f513a627bc1d786c11391001e005801520861a2c086800720821514111809310d200540098ecd000a40f400590430d16043400390410a8a088c0068009002e0a1c8248313063240d4819825903e215c47c08246802f0054821903f01b6001c820845d2322005482180451d05002600a800b20861a2c0868007208221ec8774005802a004c766800b20861a2c00390410a8a088c0028f45001a116c28180091c5a005c041804b08ea04342b6887b10fa212c3fa8485048e05140f88e5d16c5005601380072082005481e800b0a8a088c04980051e8a00046c090450b5600f4716804d1f66025c00e8619008e08c40978f591ce2105402484bf207e154407c804f095e382406b404fa08a005481e8007208200147a2800b009a3ecc04985450446009c01e8e2d008e08c4097801d0c323d6420a8d8127924a3a024c00b208a1a1c32a8c4927921a5a00ed045009e22540028f45000e41040058015207a024c2a28223004e00f471685ab0d0e116c00680011b0201242138613115212fc432801c8093170c2e28048809f001c8208093002a40f400585450446009c01e8e2d08b600046c088511086239c00ec4df207e14042839291003a3b32026c12303e6187427f8e6311c9009e01385c3008a01269d1903e808b03ac0054027802a009c716903d001600147a2800d208a075c34385ab099a29340368a48804f009c7c180051e8a01140918fb30462018a022c0271f06011481a804920660c6438790488093009c7c18045206a0c2c00a903d001600147a2800d01321c3c824831f207608dc46f903f009201348224049800a3d140f881f903623b32022c00106220c34189903b2066412404c9260804f035418580072082005481e845b000a3d14025800b0a8a088c049800d024231ec3c987cf10ca009c71680c91d9a012402290348093013c127800720820acc804825320660bd49e982e10a021b0c27040458016001c8208311061a0c4c81d9033209201243439044804f43f43d380a8802b009c7c180051e8a002c0228c7b0fa21fcc00a800d00a6032c31486810002032476685251d6a160c1a885550305014e00580271f0601140028f450242001c82085450446024c006885508ee041408840458b86172c0224027802a009c71680531f66025c11880612089018e04b8001061603e42aa9049063e0c641a7903a80c3041403280072082002c2a2822301260034000868700f604c440a40539c5a00147a28007208217c40054027802a001c820800b0a8a00147a290450d0e014c01387871f65009e04b8193001641143438015000e41042a2822301260034000806b05760b0480490350216009c942903b0626498482440538b861714022c917207d00560028f4503e207e44678ecc8017001c82080051e8a411c822800b0a86151c81f9049008a0054716803f1dda1e843e68053207a4bbc2308f83022e31ea029d047000e41040058543207e14ec82185472092011482280051e8a0054716803f1dda1e9c3fa87a310921e848da80d90a7200042d5845b090a140428384d909ae3b3427280951f6608d470580f901a240cc03a903503e24e6c77c9008802b411c00390410016150c81f853b2086151c8248005002a40f402385db27a1011e0028f45208a16ac0039041001a3e0c0e8812124e602047664045a08a0014000854d1c5a4f44a4485db004a0744044401580c24902005d045208e0054824800b0a9a38b402290430026018c7664045802a4124822800b0a9a38b403780692076088482380072082024c0028001008a40f492081d104724bbc705903f20660c5c03587c1104e0aec160900918da40d2022c01520924114005854d1c5a411c25f903f00e64f4476685c30bb603247c1400b802a4124034903b0442411482380072082024c0028f450002002c716803f020a3bb406f87a706220c5c3fa90351c16011402382351d9a1a3c7d982f5208607cc0db8eb52079002e034903b00de002c029831100f1002e8229047000e41040028f4500ce002c0358f83207e030482180131d9a029481e85ab0a06028a060c06b207e019c7c185db208a00147a292ef21ba40f42de85ab1309014e823801520921584034903b0442001c8208093000a3d1400087c11162209c3f780451d9a0254027805303e2) (ReplayFast.packedGroup 6 0x12d2016c05500be00b48a0818906da1d5c20985930e7e4d6c2dc815d0ed20c1c0a383ad04d226ca02ac05f005a4f6c0c4928b267e2e2423089b3007201540e7405f854200b6209836d005a00cc374835106060c243ab85930e7e384c13486b1004a119448793bb017e0454765402d8dd200b41b68e13167a0db401687570e7e0eb2016c413060e0db43ab85930e7e062c037805f08ca124c01c826908ce020c016406fa34a296c0c68ec9074e01bca4c402d805a05a206dc6d916f61b7206cc6e525cd00ce1b6803280a30df476a40338066384c35686af0dca1d5c209873f26b601440c580d9060e00e402d82c881b33efc15a8dde80a306b470940338eae020c70986af0d5a00cc1a884130b261cfc6ef89b31e2a058c3728ddf051a209480b81688067164c0c594590eae014494f402d831600d40108033005a1d5c94f93f105f5035e38990031ed616ea06ac595242d03463848f2c819b11f40a740cb9f861c8444840c9891e125402d8e78818f144c36b40c1905644cc14740bda17a17e477740b7a6ca2b1a05acbd304aa0582057d41b125d02a6a0d808304e2013a052c6071db9014e029908c8147108405b409b8c7e125a04bc73f05250256017828a803f1d1400f4089805e0e3a020c04124690206199816680f700bc5d8407981c60d1203ac589285a41d2039c02f065901c60178255065901be2178f8c80d71de45ec401d803a2baa034c385070600bc1b18a3080c700bc12a800880c30f7c12a4053800a0a0a027cebb144101363248f2a8097180c12a40498ace1444a268c06801b00340044045a2721bea01fc1b5150100f600d820510720c6c26d892f07962f7a015cf931f96136c610401f8e961d44664401994ae4d2c5024007886652a2002c0070dce001400c864304e607a420a85750095006600286430dce00f4003801f09da0114142918712be006200fc6430dce001c002803d230e00ac00f8807009a00fc1b98f8d018e4bfc761403f8c861b9c0038005007a461c015801f100e012c3b3804d056a11bc27381c1009200fa025c04b0edd0136207946500971cbc88a401f800e007c00286430dce00f48c382b5054600646fc859512be2d04991828507ee012c385833520e100663738019159614b2015c005000e190c373803d230e00ac6f9804b00331b9c565825b0a69001600c80450009007e3738643003d011e3b7872f08090116373864309da0fbc078832325861b6c0e581eb0e6e1c0415390710c6a02bc0a6401f803e505414e40058dce001c00c8047000a190c022840f1e4a51941ad8ba907121cbc6fa843102fd012e37385331d96095a023c1e9004e0d4a022c005000e1b9c32186bf0a6614b402d8ecb04ae51fc3968b84803b17dc5eb40058032190c373803d0136139c274802b0c62009ca32803f003a008c00286d2807f00ac04d86e70e6a1034002c23b1fae0014023401d8c861b9c00c803d005618c400e80278ece1cbc205401d88e2190c373803d005611bc27484e70136135479094650e7a0d841b68f7b003a199c7c6401d803a1234764401d8036055408e86e7003a15ec3358fd70e321bb47c986a90d8e232446088d10d7a13cc2c38298803b006c49c8f0917d63ae46138f050b520aaca1f4019800e006427684e70c861b9c013801d08de00fc3b383f5008a103c024c4e709da1b9c90980478d7e1c62022c90101323f6c7eb82bf04d208e43399064807f3a2432186e7003213b400380270ede1cbc78382db003a4054393809920e2139c274803f0e5e3c1c01186e7092a0da429b403f8e5e40542038f6d24260d7c7c6403d8e8252aa00ec01d0c6d009e1fd86310ede1d04015401d80561cb4a5540198dce190c00c876f07f20fd41fd93230b2a168400e89050a6a15ec2bb849500461c2c013401d8c86001c37380191e421dbc1fd8639249e4c8c2d092990b4616541fa83f9082251948ba8f33003a02f412b802300b615ec2bb80271c1608e425081cf096e1e0a013d3230e6e190c31c8329085203cc928401d8dce0064321876f07f64c8c2ca873307f215fc225401981321b9c32186190a021cb45a086350032241429a857b0aee15fc83880711eee382c1858b6f0b86439400e8d6d1b3e365c6bf8d9504a20c84077401d803a362468e8d871ad6247c934890c803b00740138b991a4d009e12880271002208407791971a5d009e43287af123e2434694401d9afa35d46b9854b296d00663969323080207b43218635170a2d0439f8741000e45d4799801d0af615dc2bf80dd119e01c47bb8e0b004a00ec5b785c3096a00646b48d5f1ab2358442c8d5a803312d4013803d1b26367c6828d7f1b2a13040d78018807b00f46d78d0d1b9237046c38221035e024c2a383b4807b042c01f803d1a020edc6ba403f9a1636fc6db8dad1b0a06bc2a5809304420ed201ec10b007a37341db8d16807b01ac42c854b1b12360c0498058804f35346a08d351a86216469b401d8e5a2e1439f8741264607b4799800722ea100432180990dce186428082570a5a039407d8113015e1c64143801d0d860b7c01c8457004e00f401f80651baa34ec6a28d3f1a8e350c2628311012614ec11087b8807f34446828d091a1e3434049853b00d6016201ec7a10f52210c41384e31b2e23b46d840279a6633fc6b18d651ac200fc31e87e909c5))) (q (ReplayFast.packedGroup 6 0x425c42f402d8ef21e043bf86031856180c017802d0f02056c05e8760805b180c3c0877900b200b42228c10805b30cc017802d283e296c57c813b08ea3d0c0418b5a80b300bc3bc86030f021d843a28c368023004402c40418022010207fc011250903f600883b481f7004423b40f7802233d207ac01111f9028e0518da881e7067c0e6801281e3180c77740ef828a2e841c140e78c0e311a072c017070103861b183c68187005c65a8012816b03847a040b19842336406f83e504aa334a055c1430e0d02a617382eb201d028e0dc8d3c812739042e84091835e03fc0fc822313be3752047c737253901a602f84810fa9014e041835b07b9013e2a983e0807f32a46688b8f21ea2f5a01dc41b01e610cc0f080070426085489693d7140500de325942113aa4e142e6866d0b0243c2011cca90c0e20f200ccd4919f206ac6984013a856002e047808300a601a4009803b007e013c5088019006e26bc0b680c30016039407380c5022613ec0118f551e7e0b841728f50806f020c0478069002600ec3238037009e006401f8a5700a62a0453d84490d463fec76093ed09a5013e52f8a43009e1ba404b403789fa00dc01a80250b2e2502027ca7b007629cc53085890026020c4d7806914ae023c1d98a808077004c0348a5f1486020c31f803b08920ea494b89af02da123c2788d40807729ec31f8083009e004c502806914ae023c5408ae314c21654811401380d2295c53d80a3002607a4009803b0b2a01a40478479291d004e01d808f150229ec3518a5f1486192c20d806914ae020c01f8013042a02747fd87ff0891004e047803b14f62a040ec80131f42227a009c08f00d200fc53980130c4500ee048813b14f6297c521864b00d2295c0478a8114c2120c01d809d26da07640498a7320ea44d483d409394be290c325803b013a07a49b6403b812201a40418f79092229ec52b8a61090604ec52f81f10d02023c049885b21b64cd40b78eb11bca00ec126409394ae023c539803f210a41d2048ca7b0122297c521841b0c96084c0ec9079013a01a452b808f150252bc539803f01261ffc530409389064da483d409194be290c83c809d011e2a0453d86a300d2295c0418449295e00fc7fd90991ce2195a034c05314be290c047806913b20d3473d40698c92014c52f8a430d02023c5408083009e2814048840f14f601a417186eb1e5642a40b6834d1ede16741818d3b013a28c4163836301261a641bf4093906220cc46587eb0d9207f40ff8313043a0cea034c08f150229ec0488083009e28442248069106222e40544091810626bc52f8f251485014e52f8a430106014c049813b01561bac05889af0e7e0242058c0bb20f102ae0498a5f1486014c20c80830156443c4d740ab815622cc8998a57012604ec0298a5f1486023c540864b20f20a94a57830103b229cc973907b14c102ae53d826f011e506c5404093811e2a0453d826f0106013c81b806880a7020c0478a8114f61a8c1378a5f1486014c09d8093135e3c9452b801909a63fec9b2803e80a7020c0278a5f1486180c5188363230e023c0298a1114f62a041e384751212295c051c47f14a1024e09d907913b24dc44ea409194be290c04194651eae191c4d7408fa856282c52f8a4301060d6c047826f0f1a1122047ca7b14ae020c52f8a43011e29cc08e906f15061d2c350804f0c0628c41b1847f141a1b8452f8a430106013c20793d514c2161c18a8a6d12862812047ca5f1486180c54186e10106013c518874f06c6047452b8a7b14be290c041906f18a216142c48a611bd2023632389ba811719846b8407196e22a640508ae4802300443c0808b0c0601c2045c01100e20954008877913cd01c6008877912fd004600889790efa27d2008c01113c5004e32a935e8023028c00889f100e24cbc4668013129a106404580971359004e07780b4802302d41bb80ab081e00444a68091002624ec038808f012602343b78ccb0c8e27143ec89ac8123023404887410ec61cfc3b38963135a278c045881b1c1d0046009893b00e2023404884190e3a1b944d683d105b200446658741004e347c4b181ed1e66051469c4011933a24ec0478093011a271499488a50fda4cf44b1839500221a7c13789e309063fea045c013127601c40478093011a1fac451933d2652258c4e287411995004e0458f7300e2192c20d843308624a5c37483550e5e004c4e180b128ae1e2438c40ef811a02444cd408b929a01c4325841b0116023404889e30106180c4b1896b1c1e205c4178f2d0792113a05ac08312c5028e04180aa80e327d43bd89d6807316642ca85970062028c01c406381061dfc038406181de018436080f11f1e0f7c05a8cba80c303d44a8877901de0b8c03083c9005e018c382808880c332ec07780b500c23e3205aced304e252ec3bf8f8d06c6180c05a40ef81061de4328802f1da609c436888eb14ce03ba07ac1f101e3054c17740ef805e1d841f9871b2851033e12a80ce81d71cfc3068da881bf103c8e340dd8dce473205bc3d916cd01be2c78f8c80bf0eec1df4055827604fc13680b6806300dc37286af006100ce04c80da80630b5c06d402d80aa00b42c9864f0c361cfc3ab836d04be00cc1408e1300623e9a02ac055005a0db401987570b261cfc0e0828101060f5a02ac36d26924f6c2ae873f293e) (q (ReplayFast.packedGroup 6 0x43c03980eb0792009c05380110bc200d423a848f0a261494280857b0c6a24e46e28dcb1a56152422e810d07820d24030802d11a623ac3d688b51086516c27040358c1213342638db480231d9434b810f2746045c087807301221c2c07581251b76010c0538551096a11a43fe80350e52019439685e5055a362c07e91b91b6600446b340fd833203f41118d66824b009c394873f0e5a13343068939025217940e38d408123029c039810f003a1d9c39f848f0a4a11843c88acb019204940228d2b1a9202446b341259af204a469a4117804e01cc0878563003a1d9c39f8d9b098e014c6ca848f08c22cdc4d0857b01920112053cdd1003a36740138073021e1cfc26684c71b7a371c2478525166e14042bd8d2d014e35ea075c027022e01cc3b2873f1b521a5c26684c701d6368c6d280b303ad029e05280a6822f00f439f8125022e123c093412b8bda06e2093c7650e7e1d0434b807b1b75045e087801d0e7e1d042bd807b1b361cfc3a0810f0af601ec0398117024a005c09581271b7637446b385251e4e088c2218d2b03e20e32095c1d7016d049601e8069004d045e394872d0bca045a034c73f0e8201a208dc2eb05e1045e08b8dd1022e01cc08781251b8e245c08d8dbc824b131c0134117822e353c0ea80b682371334013411780e6043c00e822d022e171c2e58da91b363714714922b1b15045e039810f0e7e045c49c801d0e8236a472983d2822f00743b38455022e1d041e98da8822f1cfc2bd848f004e00743b38741099a11541e98da280e71d94394873f0e5a01cc68985e50d2e24e2039c0731a2603c600e8d050ece1cfc3b1874101e2170c0dc8cf9024e436c9da8cf7061234041758715004d03c639f80e880e701cc3b2873f038e344c34b812519f101ce68a87650e82341c05b8d1301e2170c0dc8cf9024233fc34b868700e503c668380b71a2a1d9408b8cf902421a5c07841179a0e419c05b410f821e344c0878dcf004e00743b18719022e043c394872d0996046c6dd4117821e344c00e87630e324f445008026821f1d94394873f0e5a1a5408781750bca24e2087c01d0256045c4fc810f1a0904ae68887650d2a00743b187190e521cfc39680271272407c08dc2870bc1045e3b286950e7e01e468a8cfb023621f43fa8117025233e4090860c82531cfc092c1b90b8624e2090c01d038e394a08bc73f0d063b743a080731d7233ec6838117038e33fc67c8223028a159208dc6830a7e1cfc2b98571099e13242808a58822f1cfc3064079899e009a029c01d1a0a13346c94045804e1cfc0848ee6807b394c00ec70d05520b0401e801d0e561d8c08d81170dae12cc03c80530089045e01e8117057e341a08dc03d003a1d943b1811d023619f403c411b807a1cfc24784f11a1500f608d801d0ec612cc3b2803d0432389438b852c807b007408d84b30eca1cac39f87630e82123c15f93d10e2e1b5c0908db71b4600bc1e18fe70079048639f848f004e1c5c80f84cb1b9d046e38b811b0242009a08dc11b004d048e6d185251a4104866e184cf1b89046e26284c70e2e373a08bc02f06b6006a089c779011103c63a080f100e504461cc8bac821b0d2432883c081e31d041e9865b012902de3a0800d802e0034009408b8e822b9463f8af6803b0b0400e40758b861cfc00180a2803b00741ad8009008b0afc68387171b4e009c2678da8803b0d6c19b82a90e2e009c15f82b50e1a170c39f8075023a00746b78d011ad626846be813d0d76132c69a8d73016635c200ec04500ea0d4415482bf0e824e4400e8c091fae4ea428a8ee71b6636a41cb8d8a80f3340c68686bb1a2d01d602282bf0e1a1cac3b1801b19221b5c9ca87290e5a30242ad85e0808b0aa43978958804f20f4013804504aa3bba022c0f1004f009c30188da804f31cc013875316cd009e0458bb718e61d3c0138c5b06ee0d8c46d8079189a162402287991056220c9828ab1260641bc13f908900ea31842b484f0811720f4350811c808b011434c88da80f3011420986e90f7e1c7a022cc73053620f45808bb718e61d3c0138c5b07d62d9c1b18271008a31bc35180791886291432e86fb0116313415e871e81171a8c2c4920280f320f4580804518de1a8c1f58b6704e22edc1b18c730e9e009c62d8f2513b231345588589028a4832022c83d07d62d9c1388bb706c631cc3a7802718b61b8408e86a1008a3c9462685892341011638f840f176e0fac5b3836318e61d3c0138c5b0f7e0dac62684f104fe01d2013c7e700f22c04022883d04e21c7c0f48005016e13c4247810d0116009a086d0631c4e1604a2740b7800a3fa2022cc7305362ac43018079160220f41388c73176e001462180a10efa2fcc05b8ed1106220ac40c883715921c7c163804506d6004a022c3631c2a076450181730846011205bcc730efa04345f9407980f2020c5b380b7021b0dac3af40798fce01e40868c7280f331bc46d883d000a310c37480790752211462684f115622eec0a288bb117a222c41a8e7c821b0b643be8bf30562084203cc0790cce1c7a03cc41900f21cbc37483551996001c2f9407991b61ba4209901513260d542f9863f0cd201e48988a2480f3104c2028079086d04263028edc820b19241c4410382da12da028c77f00a1032656580c8820301f450d834a817b182c2ff8c9c80b3) (ReplayFast.packedGroup 6 0x4008804d084209bc66883510dd20c2404e803d18fa11fc08e804910823332027c0010fa63344013804d01062e0c00888410ffe333464e80bd01ca013a026c04d16b9013e9818012809b009c000804d193a00446688be50bda32dc01b8c20809b000400884150c96020c5c18cd1162a09c401e8c7d26f241ac5f28cd70026005c013847f0bf6276c5a88cb6808f4e144ea803b242d011623f8026807b000492680118022308200ec001009900463018011003a000c6688b5d158e327401e8b1504e2010e18a80418902009a01ecac7028a2f3420c86e906aa030c9828831106622e444580cb18fa0f4406e873119ad00d624190c91121007600180010022334400e86cf16b900a615c8210803b2d7458a8bcd06c6007466b82bd0052004c00b917e80530d6c32390c507e212e200ec0010c8e1b84a32401181062e0c001c779016100060208029003a1d8c38c8001005e013c013800300221cfc3a08119008a00d42a8803d00f6011c03487d50c0a04ac2f680531a820f4c6af81c50d0a110c6a8804301f22eb41cd832f1b0901160008027003a011402b8e5300d1011600882bb00ca1cfc2478003005200743b387630612017c06e804480bf009c00180290022007439f8d7d1ae60abc06e8d6b0212018202bc0010052004400e87670e8236d422a82af1b0a0f7435d8dbe8003009c00180290022007439f8dab1b220c4c02b8da70002369425f8da30576123c6b785011732048a000c01100ae369c08c804f004e00d42a88da305764e8c00e8d911ade0044157800104a20664014872b0e521cbc3b3873f0ec61cb42e18ca700ea353c2f281371ca6368411d8f6d0db20c0c6c6801b05ca2c8c2408b0e80af009c00184c30992369401a8da2809f000c00887650e7e02dc30680e90b86189c0514003805200743b180110e32009c02782c30e7e000c15d872b0e82366c6d48d791a9200bc1bd8d671ca6110c034805f16b236ec26880c7091d013e01380291ba600746cd83131aaa00443b18719057635e416182af1b52362c70391b11046465c69580651b7600f40344047803a364c0348d90805300a4020c2c3002100a600e8767005211540898029016e00443a08767003a010422a8087010a1cfc3ea802700d200bc3b287290e5a014c02b8047038a1a7434b8f5b008648f403285e7042a0f4c02785ed0662299435940658e7e3c62023c041005202dc02b87650ece084c3a0873f003a11543ea80530022021c3b186971eb608d4705804680af00a43b3801d08aa015c505804080af004439f802700d2123c48e8d251abe00746c98011016e1d04042873f088646345548d4103ea259c6ab40538ece1cfc3b1810527fa2e244564043805e00746c98d5f1aa236b42218110808300a400e873f0e820104729807a808300a401787410082194401e805e808300a40178741008600f402f80530082022c6bc82711d71014e00880b7010a009c39f874100d236ec24784951c4a02ec2928dc5168a352409e84a30239010e00e80110ece1d8c695804305760c22021c01d1b3600a401780411af20bac729808a80830aec008403580221cfca1940298e16369c6d4802900323692014c2871b46132401340198986009a008c01100324a840204019806a00640138029098e133c032857b1b85010600893970032009c01484cd0e7e00d4021857b091e35440088d5f043e014c3858dbf062606ac083855d0e52170c3338b3b1b6e151c07b80411b0a0a8c6b84043803a1d8c02b40358032009c01484c700220074394873f0ec61cb449c80350bce010c02bc719050e407a021c72900321cfc49c872d0022009c01484c7006a179c09481bb0e822ddc30684cd00864a440ea811507923d0c03986008087006401380290e521cfc49c872d0022131c01a85e70aa604a426680430cf23502021c019004e00a439f8011098e00d430684cd00860f240ea40438e161ca439f89390e5a179c2e1812903761d045bb8027014a00747a1860100ae1a9ca188d511b7e368c18980731abe145c05d80911b6d00d6094873f0c1a24e43a085db1a8604840e3807b1b4900a600c873f0e8200a401a8cfb01e2010c2bd812919f204840e3807b1a0d010e01a8cfb0032009c008873f091e342c25f92a11a1900d600c8027002205d40218d0b097e34349cb801d1a0a00a400c81750e16345c18980670022154c39485c301661a0434286670af633fc59d810b034e087c687854701f6384407f811f006a33f2059c019004e05d40218d0b0e7e06ec053c4811db902460b88547023e03ea039c01d0ece1d8c8844057803a1d9c3b180571e15010e01480190e521cfc396848f0af624e409485e7016633e2014c019004e00743b187191a22130c2648d0d050e342a00ccd130022007439f80290032366c6dd848f1c4a118497785011a561e445658d551a92046c6bc4019803a366c0149395002200a401384cb1b9e01cc2ed8d550e16374c18980430e7e1d04048843b1fca1a940cc819d1ef20062048c0110052009c2658dcf0e16374c6e5854700e6176c6aa831300d236a415c8d7901ea359a039d397002100d60f881ee8053009c39f802900690196013873f006b123c01a4029804e00d46e28027098a00443b287290e5a373c2a9857b0a2600a42f3800521c5018635d811c80231d94394873f0e5a)))) (q (q (ReplayFast.packedGroup 6 0x245c040bd801230a205dc00918ed02de0048bbc816b002460140b38012320a058c009151102be0048b42815700245e140a580122c3a051c00915ed0266004894e812f00245e9407d8012325203ac00919cd01b60048cb280cb00245cd406380122baa02ec009155101460048ada8097002457240338012017465780090096000c2c48033010624bc028836308320d3454b8013002e47b4013405d80661064887868c80a300245ef842f089a00ca025c03308321ba4043868c808f22dca6b4033810600ca01cc5fb004d00ce004860317be24bc595811d06d600140068754805b16540014009805a180c00440318c92014a016d061009600b4017806300fa1342016c04b00ea011c04b87370e76165c2ca8033005a23ac45a882d00720c7413786b90d6a11d4391805100ca1b9401880db013202d47a0805d06fa01b475c4065806600b447588b500ea00e418e826f0d6a1c8c4168083014501460418033005a23ac45a807500720c7413786b50e4620b4023804b00ca1c740284065806600b447588b500ea00e418e826f00c9028e1be80ae8073012c374804b25ce011a019c047012e16542cb873700ea012c26882ef0dca00cc01c40319d9200c204bc04700ea025c18e87ff0095025e13780970096011c06c826f008e0bbc01688eb116a1ae423a89ed05de00b447588b50d6a1c8c416808300a1025e04184d1005a23ac45a8065905a0192023c04b008e1344328807d80020bba023c0971dc600b447588b5008e09bc04b86df0f0201d41ea4047812e00b44758885004e01f4023800280fb012c03a831d084201f204bc59d009501d65058f8f00961674360404b8096194c0418075001200bc3688f8880eb23ac016800880cb14c40574047868e3b8a01fc47d004d008e3258064802317b40134007809e1054003400b8efa0252003c377001a00141e487c7000e04ec0ac8ee30c962584008806b04e21bd45708f92800f4c3c0eb907300ea2762002c00b1e62008c2cd8c3106b6011c0098083171e0014568813f1646166c618840f00e63224050860317ae3c0441987eb03fe20ac41b836319de1d3c00b89e508a2001c21184310746069c01f935f1eba4312002cf31000a166c01b8c30808f166c05240058b3630c42078cc1008e180c5eb8f31000a16bc03586e10f7e192c6548ad113d20dac53d4047812e004c0418b8f001616bc2cd8c31081e3cc4039828f113e20bc0238ad10c063c045eb40479e62020c5c780970026330400585af0b3630c42078073051e227c3f2895b1952191c02340978046166c618809715a23fbc13540978b3630c420789e5012e3f54798409781062e3c00585af0b3630c42078ca9028a3cc427780ab00e62f5c060942280173cc4002c59b1862103c04b8ad113ca021c05883eb171e028c00290c51ece158c1e483e71d922f5c23a85232846322441888711b32008c5914005816218fc02f8595012e00147948b2315a2322405080970106002c5c780a3001d02c62cd8c31081e32a400280ab06d6004c01383eb09e22e3c07386030f8502ae00b8add14f5028e051809799de025c56f409b8dce012204bc0831a9610ec04b8fef0135025e0f88096813730c4055807b0dce2e3c5eb83630026003464481e3004e026c8e5837f171a32a204dcbd706c620ac41988371116033465485952142026c66087e10201002e0b68cef0016003409d8b8f077a2f5c1b194230efa20ac61888372142330489c84230f2902ae3018c308047104c0558ca919de1df46188d1b085e2f5c677877d18623cc40278cb500ca18fc001802301062e3a011cad114f605042d383cd004643d2055d10f1e6102961b58c3081472b4409d814526ca32a204bcbcb00fb1ba403e405b8dd6192402d4091803a3e32045c2710709022650a8c188003000458d40878002332a03ec001294d01ee0008f5680eb0004381407380020b3a035c00126f101a6000856a80cf00046dc406580024a5a030c00120c5017e0008fa480b70004880405380025192024c0010edd00f600087f68037190c00140098f020124177803d003600240299415082a105c9ea4053807a044c0138049007a3b8c30280530d8214741ea40538e861d245d74009804e012401e800300123b8c3028347111623c43bc8089175e1d243b040098092009c177803d0012056402980010ca22f94177405780022f92029c61127590026024865105de00f400d805301060022029d12f0c1e3edc20a93fd094a1dac39b880b00b61b7416f90f880130004013803d00921944177801b16361944a0f9029001244343b088eb105a22d43608053180e4f32029cb9f16923cb45774049a0c200f601383eb04aa00f402485fd00a629743bc8bd914fa32ac3a480ab15cd014e0248255004e014c308937c80a7033c12a83eb009217f401e877917b229f41b1874906b61d8447588e9105a20dca118f0102762b4ca0f807d0fc2330a026d35f047250f2024c0491416033a024d303009a00f401380cf00a617e43bc83eb009a0c748c3826f007a095401380491ffe330a029c31d200209541f88053079e1de45698b250512322a029c25500d5013612a8f31009a013e0008840809b00f412a80270ef21ba400e831d04de025c024cbd915a632ac64583cf0c0a09d201ec3eb04aa2512008c0012499000e001804f004e) (q (ReplayFast.packedGroup 6 0x13e0fd8773007a25440228472807f193401f852325b500fe326800500a60002016c005005a193400086e700a500f658e8271004607ea016c083005a00ee07880030026005c00290af12a200ec09f8b1c807707ec58e80fb0ee500b60029141005a296c9ad92db02be05743b4876d007603144a881fb163a1dcc02288aa80774504037834d06120d641d2402d800a00b401bc3eb000100b623a9141000a43144a880f103f62c743b9827108e5005676f892700f23372003c0050c060002001c0031f1a000c01e80030956020c981800d002600a4001826b009e0014370803f002a039c00384830ee5001e0a180f68007001c325841500c201ec0358002800f020c030807b000a0194003804f04e201f43258029082a01ac02b8033005a03944ed804d0002174a016c64b00d600cc4bb80450026276c3b8813b005a1c948d48b108007192c0148415006e02f401d873b000603ac84e8025162500ee05e8b3e806f00dc067808d000a00dc00080da806f192c9c280370076021a046c03309b60014351864b082a170c0538fad06c222844659411058e08cc9c280878b9a03b203dc0290dc62762027c02901ba013c325803b0052026404389d4809f00a40fd403f80c23b72014c04f005100e603d86030046004c00b803f011a00e41ad8083013a108ca54408d80724e1203dcf970073008c06f83e50026005c5058039007f001402680e70d4200fc5848063008a52f4a11403f84e250a40454039941619540098083009a3b3c01f80330072030406484db006e3b3c07a80710a1e21bc43687e5226641d430f8ee10b0a023201cc013000a01ec01c805680f7037c1f285c3268e004c04180af02ee282c01f803301ea3b3c32a804d134e01c44f48ee10c8e1c4444e800f1d2e3a4c26d85b501ae03aa01fc08301ea012c7678005009a1b8403d80e7134e534c45d88731116366401f8563218a3b8207dc0451e8500fe013803f0b650356032814500a101361ad8083009a0e2c48a83e880ab032434b404d827601549af941f218a262c02680d480ab004c32385c10d3a1a5c9209361096d00b6016805481e3008403740778d46037403b80cf034a3fb2061c0f1018503e61f88012816704ec01680b30b7503de04594270cc903d676780450009031e3708fe6813b1a6c002809d1f2e01c476780f51d5a031c2bc8d530b0201149af848f144a3bd207ac43b1f09009e303802681e7128c01340ed8c3219fa001c637000503ae31d800281b313d400140cd8c56000a064c667000502f60f480028167190400140a98c7e000a053c74d0cb902760118f84810f17342c08a250bbd02067678363070609c4002402b8056020476c82e51dc9020605482e880b70004002402ba01e3afc1739018800300047c68087010200cc9e288bb10e60274001809f019e00ac89b856300b64314771405b810e00049e288bb10e644dc2b186a31ff6222c45991331f1a4b5c83a805b0caa07dc58c409d81023e3450f8f8d25e61354333863f010e000401993c5117621cc7e680ce8103021c7c68f3d0101021e7c6802708ea120413e40818002020477186b91f1a22f440e8a0b1f1a01bc06e86e10f7e235c3238a5b019e30fc99f8b890ade104403082c71f0a2b247f6408180061b840008f8d01063e1403f814500c23fb203fcfeb20ea012635b888d0e462c12000cf8d004e0124370807701ba104c0378001010e01cc7718fed0006033403f814520ea22244f980e6809300cc1378f8d004e01dc06e86e90826021c001835106060c24163809d009201cc067407784e201fa033c567004d016e2c4821a803b007401440498d46136ca08847f093100761a884130dd201848878087003a008c06c804921160c141818e1f0b02247402d836d12a61a6a02dc40b147e3d6415c80ea80930d4402486e900c2104c02f8081000a0b1c16c83fd0066270c8028fa280930d443748413010e0014887801d0046263c16382d901b200cca2d88b3118a00ac99540299f1a008e024805b1a36008406c8355004638ec01483550dd21c643768005058e3e8c16c8032804701240118419280e0d54374858121160cac788804929a200841f58023196a0b0c08180128093008420c835508761ba465a80130c1a029c0f88067009203642478077041a08249398fc880ef0d5483b80df004e10ec17188e11dfe0adc14f8e55209e01dc14b40a787d632d406f80210c1a009c20c83550dd20fa40b68049014e3d84247852b0192118429088e1056e074a053c027014e0012010c59d0832443c65a80df005202f447092730042415c1aa86e90e321bb41638013000a00cc7d1847524260ea468d83550dd21c644fe80030ffe009c2af80ed07c602cc32c80f28043004c05e88e124e61ffc20c86e9022a0124854862520a202fc010818f096d02f615c80de80131dec00440b3a09a3e7c0198005017a02cc1d4800309b60d5435186e9004e11fc07a886f119244dc803899e81eb22dca29403380663e4a004c009286d001e0048006800b002400240f38012090a078c009137d01c600480708057002401540eb801203ca009c009002503a6004815480ab002402a40e780120472069c00901a50396004818481bb00244b040db80120a6206cc00909e1033e0048fca819b002413340cb801215f2063c00912c9030e0048cbc8183) (ReplayFast.packedGroup 5 0xe400b8603000a1dcc041803b009d002607985ee800f000c0088083000e00241f8816c8013020c00e8ea300121b9c00e800f0046006c00640238106007458e8edd000e00441e4805921ea009c07c400f800e0f9400840098052020c0038023003a3b7458e8773004a003c2078e6708a210bc02c836300120012014c01d01063a8a012c1fb12a202843b9401d802200dc00340198086014a008c0df000f001c00c80831f0a3b8c3be8011012a223400288350002000c06e80d50115004602d80db0022446a003cee30002001c04485870146020c7568019000a000c13880931fd601242d840199dc60104002400d80a63e32000c0011f1a02a402f4001803207640068033003a00142098025127e0b1c04880cf0d4650447c68001119a443c0658164804b00640ec8005001a00cc014806f004a024402d80cb1dc6033c448913521990096049877d0059006600e841308120b1c20383612932001400680330d463e340008091221e03a406580cf09b63c0a006c01d145600a420982d905223aa47fa917908120dd400c800d01c600942758276804b1ba41a8908a801b3fd437f8a2b054e3d7c006892480331bfc16c841324e202e4179835700d2033405f80251d01003616c89c706ea104c2048ea901c602b49ac80d91ef5001e001803f000e1b9c018805a800f016c01f8005000e00ac1bb8015081e013400c800d016e2c2405d80810b1220ac59980e6801b00141bb8015006a02c405280630b12120c2938add001900d60268005002a09c401a83630156120c03f4035800a09c40268015006a0e0c471883110321d6c19b803708a900fe003802b002a016c02c8363007e00143b98edd00130ddc01e8377001200d624183831fd620cc445803480870d6c1f893fa807f00ac00a800700b60164207809b003600fc3bd8edb1dba0ddc002803d008500fe1b1837700da014453380ef007a0012004c009005900de1f88038805b0354036402b8106005402589a71dc23e142078065163a013403980191d9e01c407a90751112220c446887111f61fb46cc8ed70c0607f42b184db015e1874019874f018e1bb43bb842323f500660548054802b00fc15c8005000200dc0168563000a431401e805707e2005402b9141004645d40168563218a00dc0028f2506b6021458e877303f6254402280a111563b148cf849300320b1c230802a802b00b42b18057218a008c8a0800706b60b148638f2506ba00540fd405780b600e401b805b004600340168005000e00ec79287728077019c01d8096807f037c02d403b808a019c76a80d1163d00de01b8004805b001401b802d007e00ec002836b0001))) (q (ReplayFast.packedGroup 3 0x1400480b5001a028c75680070c8e01740508045048209c40078015002e00bc555801900660e8475f83ed1df5006600980050012001c03b80b301c1005e0038005001201141388013002e00cc03b80b313b5005e003804504e2039c35080f71ff604ec26a808f1315004e004809e802300247c2400f8012001c00a8011001e0222008c007002a1df4069400f81e6039a006cf8d0013000c04180e7001a004c003800f000a005400f8033007a004437780050012039a008c01300ea00440098773000a001c010808300ce013a009c36b00710036370800d00233c94003400f800e0054061400d800e00846f480190026) (q (ReplayFast.packedGroup 1 0x33c0508045002e0b1c8cf400d8012000406e4007800e002400040078006020c0028009002602d4051805d1d5a011400382c71592011c40b40078026) (ReplayFast.packedGroup 0 0x91f1a020c0088009000e002c002800d0012000400180131fda)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39505 : (runProg 6 (evenMask 217) (s39505,get4 s39505 0) p39505).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h64 h80 h84 h93 h108 h116 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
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
  have u128 := (R u64 Z3264 64)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s39505 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3500,(R Z7468 u80 80),(R u1 Z3 1)⟩,⟨Z683,Z4742,Z683,Z683⟩,⟨(R u93 Z1487 93),(R Z5603 u115 115),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2254,Z6750,Z2254,Z2254⟩⟩,⟨⟨(R Z166 u20 20),Z3696,(R Z7723 u108 108),(R Z166 u20 20)⟩,⟨(R u84 Z904 84),(R Z4899 u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1726,Z5734,Z1726,Z1726⟩,⟨Z2454,Z6893,Z2454,Z2454⟩⟩,⟨⟨(R u7 Z337 7),Z3895,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1121,(R (R Z5256 u100 100) u124 124),Z1121,Z1121⟩,⟨Z1924,Z5974,Z1924,Z1924⟩,⟨(R u120 Z2855 120),Z7013,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨Z519,(R Z4468 u127 127),Z519,Z519⟩,⟨(R Z1312 u58 58),(R Z5388 u124 124),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u120 Z2076 120),Z6410,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7212,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3546,(R Z7527 u108 108),(R u65 Z21 65)⟩,⟨(R u7 Z713 7),(R Z4797 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1546 126),(R Z5631 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6789 u80 80) u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨Z267,Z3738,Z7769,Z267⟩,⟨(R u84 Z999 84),Z4982,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1771,(R Z5768 u114 114),Z1771,Z1771⟩,⟨(R u57 Z2509 57),Z6920,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4022,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1158 71),(R Z5297 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1961,Z6062,Z1961,Z1961⟩,⟨(R u57 Z2945 57),(R Z7049 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z550,Z4554,Z550,Z550⟩,⟨Z1361,Z5433,Z1361,Z1361⟩,⟨(R u121 Z2126 121),Z6534,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3351,Z7273,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,Z7591,(R u1 Z38 1)⟩,⟨Z770,Z4834,Z770,Z770⟩,⟨Z1614,(R Z5656 u100 100),Z1614,Z1614⟩,⟨(R u126 Z2380 126),Z6840,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨Z296,Z3787,(R Z7850 u108 108),Z296⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5020 u127 127),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1822,(R (R Z5805 u114 114) u124 124),Z1822,Z1822⟩,⟨(R Z2637 u52 52),Z6953,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z453,(R Z4207 u100 100),Z453,Z453⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5322 u115 115),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u7 Z1987 7),Z6138,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7095,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z566,Z4635,Z566,Z566⟩,⟨Z1390,Z5466,Z1390,Z1390⟩,⟨(R Z2188 u108 108),Z6630,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3388,Z7338,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3658,Z7637,(R u65 Z71 65)⟩,⟨(R u65 Z847 65),(R Z4866 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1689 65),(R (R Z5691 u100 100) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2425,Z6866,Z2425,Z2425⟩⟩,⟨⟨(R u71 Z319 71),Z3839,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1072,(R Z5202 u114 114),Z1072,Z1072⟩,⟨Z1894,(R (R Z5846 u115 115) u127 127),Z1894,Z1894⟩,⟨(R u126 (R u120 Z2800 120) 126),Z6979,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨Z483,(R Z4306 u124 124),Z483,Z483⟩,⟨Z1235,(R Z5354 u100 100),Z1235,Z1235⟩,⟨(R u71 Z2023 71),(R Z6322 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3095 u52 52) u58 58),(R Z7148 u108 108),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z4686 u114 114) u124 124),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u84 Z1422 84),(R Z5505 u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2236 u108 108),Z6720,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3446,(R Z7416 u80 80),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3506,Z7491,(R u1 Z7 1)⟩,⟨Z687,Z4771,Z687,Z687⟩,⟨(R (R u93 Z1497 93) u125 125),Z5610,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2258,Z6757,Z2258,Z2258⟩⟩,⟨⟨(R Z189 u100 100),Z3712,Z7741,(R Z189 u100 100)⟩,⟨Z932,(R Z4935 u124 124),Z932,Z932⟩,⟨Z1738,(R (R Z5741 u114 114) u124 124),Z1738,Z1738⟩,⟨(R u64 Z2462 64),(R Z6897 u108 108),(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨(R u7 Z341 7),Z3931,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1128,(R Z5266 u124 124),Z1128,Z1128⟩,⟨Z1937,Z5994,Z1937,Z1937⟩,⟨(R u120 Z2908 120),(R Z7018 u108 108),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z529,(R Z4485 u100 100),Z529,Z529⟩,⟨Z1331,(R Z5401 u124 124),Z1331,Z1331⟩,⟨(R u57 Z2089 57),Z6426,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3318,Z7241,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3551,Z7543,(R u65 Z26 65)⟩,⟨(R u7 Z720 7),Z4802,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1574 u29 29),(R Z5636 u124 124),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2325,Z6800,Z2325,Z2325⟩⟩,⟨⟨Z271,Z3752,Z7798,Z271⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z4989 u124 124),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1788,(R (R Z5777 u114 114) u124 124),Z1788,Z1788⟩,⟨(R u57 Z2518 57),(R Z6928 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4042 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1167 71),(R (R Z5306 u115 115) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1966,Z6078,Z1966,Z1966⟩,⟨(R u121 Z2949 121),Z7058,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z554,Z4575,Z554,Z554⟩,⟨Z1373,(R Z5438 u115 115),Z1373,Z1373⟩,⟨Z2138,(R Z6554 u108 108),Z2138,Z2138⟩,⟨Z3357,(R Z7283 u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,Z7596,(R u1 Z42 1)⟩,⟨Z782,(R Z4839 u100 100),Z782,Z782⟩,⟨Z1633,(R Z5665 u100 100),Z1633,Z1633⟩,⟨(R u126 Z2388 126),Z6847,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u7 Z304 7),Z3805,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1044 u29 29),(R Z5036 u114 114),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1829,(R (R Z5816 u124 124) u127 127),Z1829,Z1829⟩,⟨(R (R Z2741 u54 54) u61 61),Z6958,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z462,Z4239,Z462,Z462⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5341,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u7 Z1995 7),(R Z6154 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3022 57),Z7101,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z580,(R Z4649 u114 114),Z580,Z580⟩,⟨Z1394,(R Z5479 u124 124),Z1394,Z1394⟩,⟨Z2198,Z6650,Z2198,Z2198⟩,⟨Z3415,(R Z7373 u108 108),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3668,(R Z7669 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z854 65),(R Z4870 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1698 65),(R (R (R Z5697 u100 100) u114 114) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2429,Z6875,Z2429,Z2429⟩⟩,⟨⟨(R u71 Z324 71),Z3858,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1082,Z5209,Z1082,Z1082⟩,⟨Z1902,(R (R (R Z5855 u114 114) u115 115) u124 124),Z1902,Z1902⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6988 u108 108),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z487,(R Z4362 u124 124),Z487,Z487⟩,⟨(R u121 Z1270 121),(R (R Z5362 u100 100) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2043,(R Z6346 u80 80),Z2043,Z2043⟩,⟨(R u126 Z3207 126),(R Z7154 u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u93 Z635 93),(R (R Z4703 u115 115) u124 124),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u84 Z1428 84),(R Z5589 u100 100),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2240 u108 108),Z6725,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3455,(R Z7428 u80 80),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3524,Z7506,(R u1 Z13 1)⟩,⟨(R Z700 u80 80),(R Z4782 u124 124),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5616 u127 127),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2262,(R Z6764 u80 80),Z2262,Z2262⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3718,Z7747,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z941 u20 20),Z4941,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1760 u100 100),(R Z5748 u124 124),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u64 Z2474 64),Z6906,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R u71 Z361 71),Z3976,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1137 7),(R Z5276 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6010,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z7031 u108 108),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨Z541,(R (R Z4506 u100 100) u124 124),Z541,Z541⟩,⟨Z1339,(R (R Z5407 u114 114) u127 127),Z1339,Z1339⟩,⟨(R u57 Z2099 57),Z6494,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3322,(R Z7253 u108 108),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3568,(R Z7561 u108 108),(R u65 Z30 65)⟩,⟨(R u71 Z742 71),(R Z4811 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u93 Z1581 93),(R (R Z5641 u114 114) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2336,Z6811,Z2336,Z2336⟩⟩,⟨⟨Z287,Z3763,Z7809,Z287⟩,⟨(R u84 Z1007 84),(R (R Z5000 u100 100) u124 124),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1802,(R Z5785 u127 127),Z1802,Z1802⟩,⟨(R (R Z2556 u114 114) u115 115),(R Z6938 u80 80),(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩⟩,⟨⟨(R u65 Z427 65),Z4062,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1174 71),Z5314,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1973,Z6102,Z1973,Z1973⟩,⟨(R u121 Z2955 121),(R Z7070 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z558,(R Z4586 u127 127),Z558,Z558⟩,⟨Z1379,(R Z5444 u100 100),Z1379,Z1379⟩,⟨(R (R Z2161 u46 46) u58 58),Z6578,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3375,(R Z7300 u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3642,Z7612,(R u65 Z63 65)⟩,⟨(R u1 Z814 1),(R (R Z4847 u100 100) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5672 u100 100),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u126 Z2394 126),Z6857,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u7 Z309 7),Z3818,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u93 Z1051 93),(R (R Z5045 u114 114) u124 124),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z1839 u52 52),(R (R Z5826 u114 114) u124 124),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2757,Z6964,Z2757,Z2757⟩⟩,⟨⟨Z472,(R Z4250 u127 127),Z472,Z472⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5345,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u71 Z2010 71),Z6202,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3032 57),Z7112,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z4659,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1400,Z5490,Z1400,Z1400⟩,⟨Z2213,(R Z6690 u108 108),Z2213,Z2213⟩,⟨Z3425,Z7387,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3675,Z7698,(R u71 (R u65 Z126 65) 71)⟩,⟨Z882,Z4876,Z882,Z882⟩,⟨(R u65 Z1704 65),(R (R Z5704 u100 100) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2438,Z6885,Z2438,Z2438⟩⟩,⟨⟨(R u71 Z329 71),Z3863,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5237,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1909,(R (R Z5864 u115 115) u124 124),Z1909,Z1909⟩,⟨Z2837,Z6996,Z2837,Z2837⟩⟩,⟨⟨Z491,Z4443,Z491,Z491⟩,⟨(R u121 Z1277 121),(R Z5371 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2054 u56 56),Z6370,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u64 Z3219 64),(R Z7163 u108 108),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z652,(R Z4715 u124 124),Z652,Z652⟩,⟨(R u84 Z1437 84),(R Z5594 u100 100),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2246,(R Z6733 u80 80),Z2246,Z2246⟩,⟨Z3470,(R Z7446 u80 80),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3531,Z7515,(R u1 Z17 1)⟩,⟨(R Z704 u80 80),Z4788,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u126 Z1541 126),(R Z5623 u124 124),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2295,(R Z6785 u80 80),Z2295,Z2295⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3727,(R Z7755 u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z948 84),(R Z4950 u124 124),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5759 u124 124),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6912,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩⟩,⟨⟨(R u71 Z367 71),Z4010,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1145 7),(R Z5292 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1955,Z6030,Z1955,Z1955⟩,⟨(R (R u120 Z2928 120) u128 128),Z7043,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨Z546,(R Z4531 u114 114),Z546,Z546⟩,⟨Z1347,(R Z5414 u127 127),Z1347,Z1347⟩,⟨(R u121 Z2119 121),Z6514,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3327,Z7266,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3606,(R Z7584 u108 108),(R u65 Z34 65)⟩,⟨(R u71 Z749 71),Z4829,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1604 u127 127),(R Z5648 u124 124),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2345 u125 125),Z6823,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨Z292,Z3780,(R Z7827 u108 108),Z292⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5012,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R (R Z1816 u100 100) u115 115),(R Z5795 u127 127),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6946,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z436,(R Z4114 u124 124),Z436,Z436⟩,⟨Z1184,Z5318,Z1184,Z1184⟩,⟨Z1977,Z6122,Z1977,Z1977⟩,⟨(R u121 Z2962 121),(R (R Z7078 u80 80) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z562,(R Z4614 u124 124),Z562,Z562⟩,⟨Z1386,(R (R Z5453 u100 100) u127 127),Z1386,Z1386⟩,⟨(R Z2183 u108 108),Z6610,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3382,Z7332,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3649,(R Z7623 u108 108),(R u65 Z67 65)⟩,⟨(R u1 Z827 1),Z4859,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1663 1),(R Z5680 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2404,Z6862,Z2404,Z2404⟩⟩,⟨⟨(R u7 Z315 7),Z3830,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u93 Z1058 93),(R Z5053 u127 127),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1874,(R (R Z5837 u124 124) u127 127),Z1874,Z1874⟩,⟨(R Z2767 u125 125),Z6975,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z479,Z4275,Z479,Z479⟩,⟨(R u84 Z1225 84),(R Z5350 u124 124),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2018 71),(R Z6294 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3069 u115 115) u124 124) u127 127),(R Z7133 u108 108),(R (R (R Z3069 u115 115) u124 124) u127 127),(R (R (R Z3069 u115 115) u124 124) u127 127)⟩⟩,⟨⟨Z599,(R Z4668 u124 124),Z599,Z599⟩,⟨Z1407,(R (R Z5498 u114 114) u127 127),Z1407,Z1407⟩,⟨Z2232,Z6715,Z2232,Z2232⟩,⟨Z3437,(R Z7404 u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3690,Z7712,(R Z162 u20 20)⟩,⟨(R u84 Z892 84),(R Z4888 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1715,(R Z5716 u127 127),Z1715,Z1715⟩,⟨(R Z2450 u127 127),Z6889,(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨(R u71 Z333 71),Z3875,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1110,(R Z5246 u127 127),Z1110,Z1110⟩,⟨Z1920,Z5958,Z1920,Z1920⟩,⟨(R Z2848 u56 56),Z7003,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z512,(R Z4463 u124 124),Z512,Z512⟩,⟨Z1290,(R Z5376 u114 114),Z1290,Z1290⟩,⟨(R u120 Z2064 120),(R Z6386 u108 108),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7195 u80 80),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z663,Z4735,Z663,Z663⟩,⟨(R u93 Z1478 93),Z5599,(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨Z2250,Z6741,Z2250,Z2250⟩,⟨Z3475,(R (R Z7457 u80 80) u108 108),Z3475,Z3475⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3501,(R Z7469 u80 80),(R u1 Z4 1)⟩,⟨Z684,(R Z4745 u114 114),Z684,Z684⟩,⟨(R u93 Z1490 93),(R Z5606 u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2255,Z6753,Z2255,Z2255⟩⟩,⟨⟨(R u84 Z179 84),Z3707,(R Z7727 u108 108),(R u84 Z179 84)⟩,⟨Z907,(R (R Z4903 u124 124) u127 127),Z907,Z907⟩,⟨Z1729,(R Z5736 u124 124),Z1729,Z1729⟩,⟨Z2459,Z6894,Z2459,Z2459⟩⟩,⟨⟨(R u7 Z338 7),Z3898,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1124,(R (R Z5257 u100 100) u127 127),Z1124,Z1124⟩,⟨Z1925,Z5978,Z1925,Z1925⟩,⟨(R (R Z2877 u115 115) u127 127),Z7015,(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩⟩,⟨⟨Z522,(R Z4469 u100 100),Z522,Z522⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5395 u124 124),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2078 u100 100),Z6414,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7217,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3547,Z7533,(R u65 Z22 65)⟩,⟨(R u7 Z714 7),(R Z4798 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1553,(R Z5632 u114 114),Z1553,Z1553⟩,⟨(R (R Z2319 u46 46) u61 61),Z6794,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩⟩,⟨⟨Z268,Z3739,(R Z7772 u108 108),Z268⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4985 u114 114),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1773,Z5770,Z1773,Z1773⟩,⟨(R u57 Z2512 57),Z6922,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4023,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1161 71),(R (R Z5301 u114 114) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1962,Z6066,Z1962,Z1962⟩,⟨(R u57 Z2946 57),Z7052,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z551,Z4562,Z551,Z551⟩,⟨Z1364,Z5434,Z1364,Z1364⟩,⟨(R u121 Z2128 121),Z6538,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3352,(R Z7274 u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,Z7592,(R u1 Z39 1)⟩,⟨Z771,(R Z4836 u124 124),Z771,Z771⟩,⟨Z1623,(R (R Z5661 u100 100) u124 124),Z1623,Z1623⟩,⟨(R u126 Z2382 126),Z6841,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨Z297,Z3789,Z297,Z297⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5022,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1823,(R (R Z5806 u114 114) u127 127),Z1823,Z1823⟩,⟨Z2719,Z6954,Z2719,Z2719⟩⟩,⟨⟨Z456,Z4211,Z456,Z456⟩,⟨(R u84 Z1209 84),(R Z5325 u124 124),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1990 7),Z6142,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3019 57),Z7096,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z571,(R Z4642 u124 124),Z571,Z571⟩,⟨Z1391,(R Z5471 u124 124),Z1391,Z1391⟩,⟨Z2189,Z6634,Z2189,Z2189⟩,⟨Z3390,Z7346,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z88,Z3661,(R Z7639 u108 108),Z88⟩,⟨(R u65 Z849 65),(R Z4867 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),(R (R Z5692 u100 100) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2426,Z6869,Z2426,Z2426⟩⟩,⟨⟨(R u71 Z320 71),Z3840,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1076,(R Z5203 u115 115),Z1076,Z1076⟩,⟨Z1896,(R Z5848 u124 124),Z1896,Z1896⟩,⟨(R u126 Z2806 126),Z6981,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z484,(R Z4307 u124 124),Z484,Z484⟩,⟨(R u57 Z1239 57),(R Z5356 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2030,(R Z6326 u80 80),Z2030,Z2030⟩,⟨(R u126 Z3204 126),Z7149,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z629,(R (R Z4687 u114 114) u124 124),Z629,Z629⟩,⟨Z1423,(R (R Z5508 u124 124) u127 127),Z1423,Z1423⟩,⟨(R Z2237 u108 108),Z6721,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3449,(R Z7418 u80 80),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3517,(R Z7497 u108 108),(R u1 Z9 1)⟩,⟨Z695,(R Z4772 u100 100),Z695,Z695⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5611 u114 114),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2259,Z6759,Z2259,Z2259⟩⟩,⟨⟨Z194,Z3713,Z7742,Z194⟩,⟨Z935,(R Z4936 u127 127),Z935,Z935⟩,⟨Z1743,(R (R Z5742 u114 114) u127 127),Z1743,Z1743⟩,⟨Z2463,Z6898,Z2463,Z2463⟩⟩,⟨⟨(R u7 Z342 7),Z3939,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1129,(R Z5267 u127 127),Z1129,Z1129⟩,⟨(R (R Z1945 u46 46) u54 54),Z5998,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7022,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨Z535,(R Z4486 u100 100),Z535,Z535⟩,⟨Z1336,(R Z5402 u127 127),Z1336,Z1336⟩,⟨(R u57 Z2093 57),(R Z6434 u108 108),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3319,(R Z7244 u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3563,Z7547,(R u65 Z27 65)⟩,⟨(R u7 Z722 7),Z4803,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1576 u29 29),(R Z5637 u127 127),(R Z1576 u29 29),(R Z1576 u29 29)⟩,⟨Z2330,(R Z6802 u108 108),Z2330,Z2330⟩⟩,⟨⟨Z284,Z3754,(R Z7799 u108 108),Z284⟩,⟨(R u84 Z1004 84),(R Z4990 u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1789,(R (R Z5778 u114 114) u127 127),Z1789,Z1789⟩,⟨(R u57 Z2524 57),Z6931,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4043 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1169 71),(R Z5308 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1968,(R Z6086 u108 108),Z1968,Z1968⟩,⟨(R u121 Z2951 121),Z7060,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z555,(R Z4582 u124 124),Z555,Z555⟩,⟨Z1375,Z5439,Z1375,Z1375⟩,⟨Z2151,Z6566,Z2151,Z2151⟩,⟨Z3359,(R Z7287 u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3635,(R Z7601 u108 108),(R u1 Z44 1)⟩,⟨Z783,(R Z4840 u100 100),Z783,Z783⟩,⟨Z1637,(R (R Z5666 u100 100) u114 114),Z1637,Z1637⟩,⟨(R u126 Z2390 126),Z6849,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u7 Z305 7),Z3806,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1046,Z5038,Z1046,Z1046⟩,⟨Z1831,(R Z5817 u114 114),Z1831,Z1831⟩,⟨(R (R Z2744 u54 54) u61 61),Z6959,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z464,(R Z4246 u124 124),Z464,Z464⟩,⟨(R u120 Z1217 120),Z5342,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u7 Z1996 7),Z6158,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3029 57),Z7106,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z586,(R Z4650 u114 114),Z586,Z586⟩,⟨Z1395,(R Z5480 u127 127),Z1395,Z1395⟩,⟨Z2207,(R Z6658 u108 108),Z2207,Z2207⟩,⟨Z3417,Z7377,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3670,Z7673,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z856 65),(R Z4871 u115 115),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1700 65),(R (R (R Z5700 u100 100) u115 115) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2431,(R Z6878 u108 108),Z2431,Z2431⟩⟩,⟨⟨(R u71 Z326 71),Z3859,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1088,(R Z5220 u124 124),Z1088,Z1088⟩,⟨Z1903,(R (R Z5858 u114 114) u124 124),Z1903,Z1903⟩,⟨(R u126 Z2818 126),Z6993,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z488,(R Z4363 u124 124),Z488,Z488⟩,⟨(R u121 Z1271 121),Z5363,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2048,Z6350,Z2048,Z2048⟩,⟨(R u126 Z3208 126),Z7155,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z4704 u115 115) u124 124),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u84 Z1431 84),(R Z5591 u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2243,Z6726,Z2243,Z2243⟩,⟨Z3456,(R Z7434 u80 80),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3525,Z7507,(R u1 Z14 1)⟩,⟨(R Z701 u80 80),Z4784,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5618,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2264,Z6767,Z2264,Z2264⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3719,Z7749,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z942 u20 20),Z4942,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5749 u127 127),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2482,Z6909,Z2482,Z2482⟩⟩,⟨⟨(R u71 Z363 71),Z3982,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1139 7),(R Z5283 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1951,(R Z6014 u108 108),Z1951,Z1951⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z7038 u80 80),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨Z543,(R (R Z4508 u100 100) u124 124),Z543,Z543⟩,⟨Z1340,(R (R Z5410 u115 115) u124 124),Z1340,Z1340⟩,⟨(R u121 Z2112 121),Z6502,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3323,Z7258,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3569,Z7568,(R u65 Z31 65)⟩,⟨(R u71 Z745 71),(R Z4812 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u93 Z1582 93),(R (R Z5642 u114 114) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2339,(R Z6814 u108 108),Z2339,Z2339⟩⟩,⟨⟨Z288,Z3775,(R Z7812 u108 108),Z288⟩,⟨(R u84 Z1008 84),(R (R Z5001 u100 100) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1813 u100 100),(R (R Z5788 u124 124) u127 127),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6939 u80 80),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z428 65),Z4082,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1175 71),(R Z5315 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1974,(R Z6110 u80 80),Z1974,Z1974⟩,⟨(R u121 Z2956 121),(R Z7072 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z559,Z4594,Z559,Z559⟩,⟨Z1381,(R Z5445 u100 100),Z1381,Z1381⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6586 u108 108),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3376,Z7322,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3644,Z7613,(R u65 Z64 65)⟩,⟨(R u1 Z817 1),(R (R Z4848 u100 100) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5673 u100 100),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2396,Z6858,Z2396,Z2396⟩⟩,⟨⟨(R u7 Z310 7),Z3823,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1053,(R (R Z5046 u114 114) u127 127),Z1053,Z1053⟩,⟨(R Z1842 u52 52),(R (R Z5827 u114 114) u127 127),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2758,Z6965,Z2758,Z2758⟩⟩,⟨⟨Z473,(R Z4251 u127 127),Z473,Z473⟩,⟨Z1222,(R Z5346 u114 114),Z1222,Z1222⟩,⟨(R u71 Z2012 71),Z6206,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3033 57),Z7120,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z596 u108 108),(R Z4665 u124 124),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1401,(R Z5492 u124 124),Z1401,Z1401⟩,⟨Z2214,(R Z6698 u108 108),Z2214,Z2214⟩,⟨Z3427,(R Z7392 u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3677,(R Z7701 u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z885 u20 20),(R Z4881 u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1706,(R (R (R Z5707 u100 100) u124 124) u127 127),Z1706,Z1706⟩,⟨Z2440,(R Z6886 u80 80),Z2440,Z2440⟩⟩,⟨⟨(R u71 Z330 71),Z3864,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1103,Z5238,Z1103,Z1103⟩,⟨Z1911,(R (R (R Z5868 u115 115) u124 124) u127 127),Z1911,Z1911⟩,⟨Z2838,(R Z6997 u108 108),Z2838,Z2838⟩⟩,⟨⟨Z492,(R Z4445 u114 114),Z492,Z492⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5372 u127 127),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2055 u56 56),Z6374,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u64 Z3221 64),Z7181,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z653,(R (R Z4730 u124 124) u127 127),Z653,Z653⟩,⟨(R Z1443 u124 124),(R (R Z5596 u100 100) u124 124),(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨Z2247,Z6736,Z2247,Z2247⟩,⟨Z3471,(R Z7448 u80 80),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3533,Z7516,(R u1 Z18 1)⟩,⟨Z705,Z4789,Z705,Z705⟩,⟨(R u126 Z1542 126),(R Z5624 u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2308,(R Z6786 u80 80),Z2308,Z2308⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3729,(R Z7759 u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z969 u115 115),(R Z4951 u127 127),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1765,(R Z5760 u127 127),Z1765,Z1765⟩,⟨(R (R (R Z2505 u80 80) u108 108) u128 128),(R Z6913 u108 108),(R (R (R Z2505 u80 80) u108 108) u128 128),(R (R (R Z2505 u80 80) u108 108) u128 128)⟩⟩,⟨⟨(R u71 Z370 71),Z4014,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1146 7),(R Z5293 u115 115),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1957,Z6034,Z1957,Z1957⟩,⟨(R u57 Z2939 57),Z7045,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z547,Z4539,Z547,Z547⟩,⟨Z1349,(R (R Z5417 u124 124) u127 127),Z1349,Z1349⟩,⟨(R u121 Z2121 121),(R Z6518 u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3328,Z7267,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z35,Z3609,Z7588,Z35⟩,⟨(R u71 Z751 71),Z4831,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1606,(R Z5649 u127 127),Z1606,Z1606⟩,⟨(R Z2346 u125 125),Z6831,(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨Z293,Z3782,(R Z7829 u108 108),Z293⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5014,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R Z1817 u115 115),(R Z5796 u114 114),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨Z2632,Z6947,Z2632,Z2632⟩⟩,⟨⟨Z440,(R Z4115 u124 124),Z440,Z440⟩,⟨(R Z1203 u20 20),Z5319,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1981 7),Z6126,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2963 121),(R Z7081 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z563,(R Z4619 u127 127),Z563,Z563⟩,⟨Z1387,Z5457,Z1387,Z1387⟩,⟨(R Z2185 u108 108),(R Z6614 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3384,Z7335,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3651,(R Z7627 u108 108),(R u65 Z68 65)⟩,⟨(R u65 Z840 65),Z4861,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1666 1),(R (R Z5685 u100 100) u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2407,Z6863,Z2407,Z2407⟩⟩,⟨⟨(R u7 Z316 7),Z3833,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u93 Z1060 93),(R (R Z5056 u124 124) u127 127),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1879,(R (R Z5841 u114 114) u124 124),Z1879,Z1879⟩,⟨(R Z2769 u125 125),Z6976,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z480,Z4283,Z480,Z480⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z5351 u127 127),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u71 Z2019 71),(R Z6298 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u64 Z3077 64),Z7136,(R u64 Z3077 64),(R u64 Z3077 64)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4670 u127 127),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1410,(R (R Z5501 u115 115) u124 124),Z1410,Z1410⟩,⟨Z2233,(R Z6716 u80 80),Z2233,Z2233⟩,⟨Z3441,(R Z7405 u80 80),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z163,Z3691,Z7713,Z163⟩,⟨Z895,(R (R Z4892 u114 114) u124 124),Z895,Z895⟩,⟨Z1720,(R Z5723 u124 124),Z1720,Z1720⟩,⟨(R Z2451 u127 127),Z6890,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨Z334,Z3880,Z334,Z334⟩,⟨Z1114,(R Z5247 u100 100),Z1114,Z1114⟩,⟨Z1921,Z5962,Z1921,Z1921⟩,⟨(R Z2849 u56 56),Z7009,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z514,(R Z4464 u124 124),Z514,Z514⟩,⟨Z1302,Z5378,Z1302,Z1302⟩,⟨(R u120 Z2070 120),Z6390,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R (R Z7198 u80 80) u108 108),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4738,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u93 Z1481 93),Z5600,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2251,Z6743,Z2251,Z2251⟩,⟨Z3489,(R Z7461 u80 80),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3503,(R (R Z7470 u80 80) u108 108),(R u1 Z5 1)⟩,⟨Z685,(R Z4749 u124 124),Z685,Z685⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5607 u127 127),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2256,Z6754,Z2256,Z2256⟩⟩,⟨⟨(R u84 Z181 84),Z3708,(R Z7729 u108 108),(R u84 Z181 84)⟩,⟨(R Z915 u114 114),Z4924,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1734,(R Z5737 u127 127),Z1734,Z1734⟩,⟨(R u64 Z2460 64),Z6895,(R u64 Z2460 64),(R u64 Z2460 64)⟩⟩,⟨⟨(R u7 Z339 7),Z3915,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1126,Z5261,Z1126,Z1126⟩,⟨Z1928,Z5986,Z1928,Z1928⟩,⟨(R u120 (R u116 Z2905 116) 120),Z7016,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨Z525,(R Z4473 u100 100),Z525,Z525⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5396 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2083,Z6418,Z2083,Z2083⟩,⟨(R u64 (R Z3289 u56 56) 64),Z7220,(R u64 (R Z3289 u56 56) 64),(R u64 (R Z3289 u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3548,Z7541,(R u65 Z23 65)⟩,⟨(R u7 Z716 7),Z4800,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1560,(R Z5633 u115 115),Z1560,Z1560⟩,⟨(R (R Z2320 u46 46) u61 61),Z6795,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨Z269,Z3741,Z7777,Z269⟩,⟨(R u84 Z1001 84),(R Z4986 u115 115),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1782,(R Z5772 u124 124),Z1782,Z1782⟩,⟨(R u57 Z2515 57),Z6925,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4030 u115 115),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1163 71),(R (R Z5302 u114 114) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1963,Z6070,Z1963,Z1963⟩,⟨(R u57 Z2947 57),Z7055,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z552,Z4563,Z552,Z552⟩,⟨Z1370,Z5435,Z1370,Z1370⟩,⟨Z2131,Z6542,Z2131,Z2131⟩,⟨Z3353,Z7275,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3627,(R Z7593 u108 108),(R u1 Z40 1)⟩,⟨Z779,(R Z4837 u127 127),Z779,Z779⟩,⟨(R u64 Z1625 64),(R (R Z5662 u100 100) u127 127),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u126 Z2384 126),Z6843,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨Z298,Z3801,Z298,Z298⟩,⟨(R u84 Z1017 84),(R Z5027 u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1825,(R (R Z5809 u115 115) u124 124),Z1825,Z1825⟩,⟨Z2735,(R Z6955 u108 108),Z2735,Z2735⟩⟩,⟨⟨Z459,Z4215,Z459,Z459⟩,⟨Z1210,(R Z5326 u127 127),Z1210,Z1210⟩,⟨(R u7 Z1992 7),Z6146,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3020 57),Z7097,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z574,(R Z4643 u124 124),Z574,Z574⟩,⟨Z1392,(R Z5472 u127 127),Z1392,Z1392⟩,⟨Z2194,(R Z6638 u108 108),Z2194,Z2194⟩,⟨Z3412,Z7355,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3663,Z7661,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z851 65),Z4868,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1694 65),(R (R Z5694 u100 100) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2427,(R Z6870 u108 108),Z2427,Z2427⟩⟩,⟨⟨(R u71 Z321 71),Z3841,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1077,(R Z5206 u124 124),Z1077,Z1077⟩,⟨Z1897,(R Z5849 u127 127),Z1897,Z1897⟩,⟨(R u126 Z2807 126),Z6985,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z485,(R Z4308 u124 124),Z485,Z485⟩,⟨(R u121 Z1265 121),(R (R Z5357 u100 100) u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2035,(R Z6330 u80 80),Z2035,Z2035⟩,⟨(R u126 Z3205 126),Z7151,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z4688 u114 114) u124 124),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u84 Z1425 84),(R Z5587 u100 100),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2238 u108 108),Z6723,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3451,(R (R Z7419 u80 80) u108 108),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3519,Z7498,(R u1 Z11 1)⟩,⟨Z696,Z4774,Z696,Z696⟩,⟨(R (R u93 Z1499 93) u125 125),Z5613,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2260,(R Z6760 u108 108),Z2260,Z2260⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3715,Z7743,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z938 u20 20),Z4939,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1756,(R (R Z5745 u115 115) u124 124),Z1756,Z1756⟩,⟨(R u64 Z2464 64),Z6900,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨(R u7 Z343 7),Z3947,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1132 7),Z5270,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6002,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7024,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨Z538,(R Z4487 u100 100),Z538,Z538⟩,⟨Z1337,(R (R Z5403 u114 114) u115 115),Z1337,Z1337⟩,⟨(R u57 Z2095 57),Z6454,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3320,Z7250,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3564,(R Z7548 u108 108),(R u65 Z28 65)⟩,⟨(R u7 Z723 7),Z4804,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1578,(R (R Z5638 u114 114) u115 115),Z1578,Z1578⟩,⟨Z2332,Z6808,Z2332,Z2332⟩⟩,⟨⟨Z285,Z3756,Z7800,Z285⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z4992 u100 100),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1790,(R (R Z5781 u115 115) u124 124),Z1790,Z1790⟩,⟨(R u121 Z2550 121),(R Z6934 u80 80),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4046 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1171 71),(R Z5309 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1971,Z6090,Z1971,Z1971⟩,⟨(R u121 Z2952 121),Z7061,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z556,(R Z4583 u124 124),Z556,Z556⟩,⟨Z1377,(R Z5441 u124 124),Z1377,Z1377⟩,⟨(R (R Z2157 u46 46) u58 58),Z6570,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3372,(R Z7295 u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3637,Z7605,(R u1 Z45 1)⟩,⟨Z784,(R Z4842 u100 100),Z784,Z784⟩,⟨(R Z1654 u128 128),(R (R Z5670 u100 100) u124 124),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u126 Z2391 126),(R Z6852 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u7 Z306 7),Z3808,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1047 u29 29),(R Z5040 u124 124),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1833,(R Z5821 u124 124),Z1833,Z1833⟩,⟨Z2748,Z6961,Z2748,Z2748⟩⟩,⟨⟨Z469,(R Z4247 u124 124),Z469,Z469⟩,⟨(R u84 Z1219 84),Z5343,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1997 7),Z6166,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3030 57),Z7107,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z593 u80 80),(R Z4651 u114 114),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1397,(R Z5486 u124 124),Z1397,Z1397⟩,⟨Z2210,Z6670,Z2210,Z2210⟩,⟨Z3422,Z7378,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3671,(R Z7674 u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨Z859,(R Z4874 u124 124),Z859,Z859⟩,⟨(R u65 Z1701 65),(R (R (R Z5701 u100 100) u115 115) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2432,(R Z6880 u108 108),Z2432,Z2432⟩⟩,⟨⟨(R u71 Z327 71),Z3861,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5221 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1905,(R (R Z5859 u114 114) u127 127),Z1905,Z1905⟩,⟨Z2825,Z6994,Z2825,Z2825⟩⟩,⟨⟨Z489,(R Z4421 u100 100),Z489,Z489⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5367 u114 114),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2052,Z6358,Z2052,Z2052⟩,⟨(R u126 Z3209 126),Z7158,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u93 Z644 93),(R (R Z4707 u115 115) u127 127),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1432,(R (R Z5592 u100 100) u114 114),Z1432,Z1432⟩,⟨Z2244,(R Z6727 u108 108),Z2244,Z2244⟩,⟨Z3458,(R Z7437 u80 80),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3527,(R Z7508 u108 108),(R u1 Z15 1)⟩,⟨(R Z702 u80 80),Z4786,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5619 u114 114),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2267,Z6772,Z2267,Z2267⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3725,(R Z7750 u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨Z943,(R Z4946 u114 114),Z943,Z943⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5752 u124 124) u127 127),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R Z2501 u108 108) u128 128),Z6910,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩⟩,⟨⟨(R u71 Z364 71),Z3986,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1141 7),(R Z5290 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1952,Z6018,Z1952,Z1952⟩,⟨(R u120 Z2920 120),Z7040,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨Z544,(R (R Z4510 u100 100) u127 127),Z544,Z544⟩,⟨Z1341,(R (R Z5411 u115 115) u127 127),Z1341,Z1341⟩,⟨(R u121 Z2115 121),Z6506,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3324,(R Z7261 u108 108),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3570,Z7578,(R u65 Z32 65)⟩,⟨(R u71 Z746 71),(R Z4826 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u93 Z1590 93),(R (R Z5645 u115 115) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2342 u125 125),Z6818,(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨Z289,Z3776,(R Z7823 u108 108),Z289⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5010 u124 124),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z5790 u114 114),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6940 u80 80),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z430 65),Z4094,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1177,Z5316,Z1177,Z1177⟩,⟨Z1975,Z6114,Z1975,Z1975⟩,⟨(R u121 Z2957 121),(R Z7075 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z560,(R Z4602 u115 115),Z560,Z560⟩,⟨Z1384,(R Z5447 u100 100),Z1384,Z1384⟩,⟨Z2171,Z6602,Z2171,Z2171⟩,⟨Z3378,Z7325,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3645,(R Z7614 u108 108),(R u65 Z65 65)⟩,⟨(R u1 Z823 1),Z4849,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z5678 u100 100) u124 124),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2401,(R Z6859 u108 108),Z2401,Z2401⟩⟩,⟨⟨(R u7 Z312 7),Z3824,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u93 Z1054 93),(R (R Z5049 u115 115) u124 124),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1871,(R (R Z5830 u115 115) u124 124),Z1871,Z1871⟩,⟨Z2761,Z6972,Z2761,Z2761⟩⟩,⟨⟨Z476,Z4271,Z476,Z476⟩,⟨(R u120 Z1223 120),(R Z5347 u115 115),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u71 Z2013 71),(R Z6218 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3034 57),Z7122,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z4666 u124 124),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1404,(R Z5493 u127 127),Z1404,Z1404⟩,⟨Z2226,Z6713,Z2226,Z2226⟩,⟨Z3428,(R Z7399 u80 80),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z141,Z3679,Z7705,Z141⟩,⟨(R Z888 u20 20),(R Z4882 u127 127),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1712,Z5710,Z1712,Z1712⟩,⟨(R Z2448 u127 127),Z6887,(R Z2448 u127 127),(R Z2448 u127 127)⟩⟩,⟨⟨(R u71 Z331 71),Z3866,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1105,Z5239,Z1105,Z1105⟩,⟨Z1914,(R (R Z5871 u124 124) u127 127),Z1914,Z1914⟩,⟨Z2840,Z7001,Z2840,Z2840⟩⟩,⟨⟨Z493,(R Z4447 u114 114),Z493,Z493⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5373,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2058,Z6378,Z2058,Z2058⟩,⟨Z3231,(R Z7188 u80 80),Z3231,Z3231⟩⟩,⟨⟨Z654,(R (R Z4731 u124 124) u127 127),Z654,Z654⟩,⟨(R u93 Z1475 93),(R (R Z5597 u100 100) u127 127),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2248,Z6738,Z2248,Z2248⟩,⟨Z3472,(R (R Z7449 u80 80) u108 108),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3534,Z7517,(R u65 Z19 65)⟩,⟨(R u7 Z707 7),Z4790,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1544 126),Z5628,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2310,(R Z6787 u80 80),Z2310,Z2310⟩⟩,⟨⟨Z247,Z3733,(R Z7763 u108 108),Z247⟩,⟨(R u84 Z997 84),(R Z4965 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1767,(R Z5766 u124 124),Z1767,Z1767⟩,⟨(R (R (R Z2506 u80 80) u108 108) u128 128),Z6918,(R (R (R Z2506 u80 80) u108 108) u128 128),(R (R (R Z2506 u80 80) u108 108) u128 128)⟩⟩,⟨⟨(R Z386 u80 80),Z4018,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u7 Z1148 7),Z5294,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1959,Z6050,Z1959,Z1959⟩,⟨(R u57 Z2940 57),Z7046,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z548,(R Z4547 u124 124),Z548,Z548⟩,⟨Z1355,(R Z5431 u100 100),Z1355,Z1355⟩,⟨(R u121 Z2123 121),Z6522,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3337,(R Z7268 u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3610,Z7589,(R u1 Z36 1)⟩,⟨Z761,(R Z4832 u114 114),Z761,Z761⟩,⟨Z1611,(R (R Z5652 u124 124) u127 127),Z1611,Z1611⟩,⟨(R Z2347 u125 125),Z6832,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨Z294,Z3783,(R Z7837 u108 108),Z294⟩,⟨(R u84 Z1013 84),(R Z5015 u114 114),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1819,(R Z5800 u124 124),Z1819,Z1819⟩,⟨(R Z2634 u52 52),Z6951,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z450,(R Z4116 u124 124),Z450,Z450⟩,⟨(R (R Z1205 u20 20) u56 56),Z5320,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u7 Z1984 7),Z6130,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7087,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z564,Z4623,Z564,Z564⟩,⟨Z1388,(R Z5462 u124 124),Z1388,Z1388⟩,⟨(R Z2186 u108 108),Z6618,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3385,Z7336,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3653,(R Z7629 u108 108),(R u65 Z69 65)⟩,⟨(R u65 Z843 65),(R Z4862 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1672 1),(R (R Z5686 u100 100) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2413,Z6864,Z2413,Z2413⟩⟩,⟨⟨(R u7 Z317 7),Z3835,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u93 Z1064 93),Z5197,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1883,(R (R Z5842 u114 114) u127 127),Z1883,Z1883⟩,⟨(R Z2770 u125 125),Z6977,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z481,(R Z4291 u114 114),Z481,Z481⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z5352 u100 100),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u71 Z2021 71),(R Z6310 u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u64 Z3078 64),Z7145,(R u64 Z3078 64),(R u64 Z3078 64)⟩⟩,⟨⟨Z621,(R Z4672 u127 127),Z621,Z621⟩,⟨Z1413,(R (R Z5502 u115 115) u127 127),Z1413,Z1413⟩,⟨Z2234,Z6717,Z2234,Z2234⟩,⟨Z3443,(R (R Z7407 u80 80) u108 108),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3692,(R Z7714 u108 108),(R Z164 u20 20)⟩,⟨(R u84 Z901 84),(R (R Z4893 u114 114) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1723,(R Z5730 u124 124),Z1723,Z1723⟩,⟨(R Z2452 u127 127),Z6891,(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u7 Z335 7),Z3881,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1118,(R Z5248 u100 100),Z1118,Z1118⟩,⟨Z1922,Z5966,Z1922,Z1922⟩,⟨Z2851,Z7011,Z2851,Z2851⟩⟩,⟨⟨Z515,(R Z4466 u127 127),Z515,Z515⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5380 u124 124),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2071,Z6398,Z2071,Z2071⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7204,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4739 u100 100),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u93 Z1484 93),Z5601,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2252,(R Z6744 u108 108),Z2252,Z2252⟩,⟨Z3491,(R Z7463 u80 80),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3505,(R (R Z7479 u80 80) u108 108),(R u1 Z6 1)⟩,⟨Z686,(R Z4750 u127 127),Z686,Z686⟩,⟨(R (R u93 Z1496 93) u125 125),Z5608,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2257,Z6756,Z2257,Z2257⟩⟩,⟨⟨(R u84 Z184 84),Z3710,(R Z7737 u108 108),(R u84 Z184 84)⟩,⟨Z928,(R Z4932 u115 115),Z928,Z928⟩,⟨Z1735,(R Z5739 u114 114),Z1735,Z1735⟩,⟨Z2461,Z6896,Z2461,Z2461⟩⟩,⟨⟨(R u7 Z340 7),(R Z3927 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1127,(R Z5263 u115 115),Z1127,Z1127⟩,⟨Z1931,Z5990,Z1931,Z1931⟩,⟨(R u120 Z2907 120),Z7017,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z526,(R Z4478 u100 100),Z526,Z526⟩,⟨Z1326,Z5399,Z1326,Z1326⟩,⟨(R u57 Z2086 57),Z6422,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3317,(R Z7223 u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3550,(R Z7542 u108 108),(R u65 Z25 65)⟩,⟨(R u7 Z719 7),(R Z4801 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1562,Z5634,Z1562,Z1562⟩,⟨Z2323,Z6799,Z2323,Z2323⟩⟩,⟨⟨Z270,Z3750,(R Z7778 u108 108),Z270⟩,⟨(R u84 Z1002 84),Z4987,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1787,(R Z5773 u127 127),Z1787,Z1787⟩,⟨(R u57 Z2516 57),Z6926,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4041 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1165 71),(R (R Z5305 u115 115) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1965,Z6074,Z1965,Z1965⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7056,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z553,(R Z4567 u114 114),Z553,Z553⟩,⟨Z1372,Z5436,Z1372,Z1372⟩,⟨Z2136,Z6550,Z2136,Z2136⟩,⟨Z3355,Z7278,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,Z7594,(R u1 Z41 1)⟩,⟨Z780,(R Z4838 u100 100),Z780,Z780⟩,⟨(R u64 Z1626 64),(R Z5663 u100 100),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u126 Z2386 126),(R Z6844 u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u7 Z302 7),Z3803,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1023,(R Z5034 u124 124),Z1023,Z1023⟩,⟨Z1827,(R Z5812 u124 124),Z1827,Z1827⟩,⟨(R (R Z2740 u54 54) u61 61),Z6956,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z460,Z4227,Z460,Z460⟩,⟨(R u120 Z1212 120),(R Z5340 u100 100),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u7 Z1993 7),Z6150,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3021 57),Z7099,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z575,(R Z4645 u127 127),Z575,Z575⟩,⟨Z1393,Z5474,Z1393,Z1393⟩,⟨Z2196,Z6642,Z2196,Z2196⟩,⟨Z3413,Z7370,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3665,Z7668,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z853 65),Z4869,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1695 65),(R (R (R Z5696 u100 100) u114 114) u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2428,(R Z6874 u108 108),Z2428,Z2428⟩⟩,⟨⟨(R u71 Z322 71),Z3854,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1079,(R Z5207 u127 127),Z1079,Z1079⟩,⟨Z1899,(R (R Z5852 u124 124) u127 127),Z1899,Z1899⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6986,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨Z486,(R Z4310 u127 127),Z486,Z486⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R Z5361 u100 100) u124 124),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2041,(R (R Z6334 u80 80) u108 108),Z2041,Z2041⟩,⟨(R u126 Z3206 126),Z7153,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z632,(R (R Z4691 u114 114) u127 127),Z632,Z632⟩,⟨Z1426,(R Z5588 u100 100),Z1426,Z1426⟩,⟨(R Z2239 u108 108),Z6724,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3454,(R Z7427 u80 80),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3521,Z7505,(R u1 Z12 1)⟩,⟨(R Z699 u80 80),Z4775,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5615 u124 124),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2261,Z6761,Z2261,Z2261⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3716,(R Z7744 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z940 u20 20),(R Z4940 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5746 u115 115) u127 127),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2472,Z6903,Z2472,Z2472⟩⟩,⟨⟨(R u7 Z344 7),Z3974,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1135 7),(R Z5275 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6006,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u120 Z2914 120),Z7026,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z540,(R (R Z4491 u100 100) u114 114),Z540,Z540⟩,⟨Z1338,(R (R Z5406 u114 114) u124 124),Z1338,Z1338⟩,⟨(R u57 Z2097 57),Z6462,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3321,Z7252,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3566,(R Z7557 u108 108),(R u65 Z29 65)⟩,⟨(R u7 Z725 7),(R Z4807 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u93 Z1580 93),(R Z5639 u114 114),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2334,Z6810,Z2334,Z2334⟩⟩,⟨⟨Z286,Z3757,(R Z7808 u108 108),Z286⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z4996 u100 100) u114 114),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1791,(R Z5784 u124 124),Z1791,Z1791⟩,⟨(R u121 Z2551 121),(R Z6936 u80 80),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4058,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1172 71),(R (R Z5312 u124 124) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1972,Z6098,Z1972,Z1972⟩,⟨(R u121 Z2953 121),(R Z7069 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z557,(R Z4584 u124 124),Z557,Z557⟩,⟨Z1378,(R Z5442 u127 127),Z1378,Z1378⟩,⟨(R (R Z2159 u46 46) u58 58),Z6574,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3373,(R Z7297 u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3641,(R Z7608 u108 108),(R u65 Z62 65)⟩,⟨Z811,(R (R Z4843 u100 100) u114 114),Z811,Z811⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5671 u100 100) u127 127),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u126 Z2393 126),Z6856,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u7 Z308 7),Z3809,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1049 u29 29),(R Z5041 u127 127),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1836,(R Z5822 u127 127),Z1836,Z1836⟩,⟨Z2755,Z6963,Z2755,Z2755⟩⟩,⟨⟨Z470,(R Z4248 u124 124),Z470,Z470⟩,⟨(R u84 Z1220 84),Z5344,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2007 71),Z6194,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3031 57),Z7110,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z4654 u115 115),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1398,(R Z5487 u127 127),Z1398,Z1398⟩,⟨Z2212,(R Z6674 u108 108),Z2212,Z2212⟩,⟨Z3424,(R Z7379 u108 108),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3674,Z7675,(R u71 (R u65 Z125 65) 71)⟩,⟨Z864,(R Z4875 u127 127),Z864,Z864⟩,⟨(R u65 Z1703 65),(R (R Z5703 u100 100) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2434,Z6884,Z2434,Z2434⟩⟩,⟨⟨(R u71 Z328 71),Z3862,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5236,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1908,(R (R (R Z5862 u114 114) u124 124) u127 127),Z1908,Z1908⟩,⟨Z2836,Z6995,Z2836,Z2836⟩⟩,⟨⟨Z490,Z4442,Z490,Z490⟩,⟨(R u121 Z1276 121),(R Z5368 u115 115),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2053 u56 56),Z6362,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7162,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨Z647,(R Z4714 u124 124),Z647,Z647⟩,⟨(R u84 Z1434 84),(R (R Z5593 u100 100) u115 115),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2245,Z6731,Z2245,Z2245⟩,⟨Z3469,(R (R Z7440 u80 80) u108 108),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3530,Z7509,(R u1 Z16 1)⟩,⟨Z703,(R Z4787 u100 100),Z703,Z703⟩,⟨(R u126 Z1539 126),Z5621,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2268,(R Z6783 u80 80),Z2268,Z2268⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3726,Z7754,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z945 84),(R Z4947 u115 115),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1763 u114 114),Z5754,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),Z6911,(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4002 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1143 7),(R Z5291 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1954,Z6026,Z1954,Z1954⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7041,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨Z545,Z4525,Z545,Z545⟩,⟨Z1346,(R Z5413 u124 124),Z1346,Z1346⟩,⟨(R u121 Z2117 121),Z6510,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3326,Z7265,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3572,Z7581,(R u65 Z33 65)⟩,⟨(R u71 Z748 71),Z4827,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u93 Z1591 93),(R (R Z5646 u115 115) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2344 u125 125),Z6822,(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨Z290,Z3778,Z7824,Z290⟩,⟨(R u84 Z1010 84),(R Z5011 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1815 u100 100) u115 115),(R Z5794 u124 124),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6942 u80 80) u108 108),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4098 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1182,Z5317,Z1182,Z1182⟩,⟨Z1976,Z6118,Z1976,Z1976⟩,⟨(R u121 Z2961 121),(R Z7076 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z561,Z4607,Z561,Z561⟩,⟨Z1385,(R (R Z5452 u100 100) u124 124),Z1385,Z1385⟩,⟨Z2180,Z6606,Z2180,Z2180⟩,⟨Z3380,Z7326,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3647,Z7617,(R u65 Z66 65)⟩,⟨(R u1 Z825 1),(R Z4857 u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1659,(R (R Z5679 u100 100) u127 127),Z1659,Z1659⟩,⟨Z2402,Z6860,Z2402,Z2402⟩⟩,⟨⟨(R u7 Z314 7),Z3825,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1056,(R Z5052 u124 124),Z1056,Z1056⟩,⟨Z1873,(R Z5833 u124 124),Z1873,Z1873⟩,⟨(R Z2766 u125 125),Z6974,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z478,Z4274,Z478,Z478⟩,⟨(R u120 Z1224 120),Z5348,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u71 Z2016 71),Z6262,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3060 121),Z7127,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z4667 u124 124),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1406,(R (R Z5497 u114 114) u124 124),Z1406,Z1406⟩,⟨Z2228,Z6714,Z2228,Z2228⟩,⟨Z3430,(R Z7403 u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z156,Z3689,(R Z7708 u108 108),Z156⟩,⟨(R u84 Z891 84),(R Z4887 u124 124),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1714,(R Z5715 u124 124),Z1714,Z1714⟩,⟨Z2449,Z6888,Z2449,Z2449⟩⟩,⟨⟨(R u71 Z332 71),Z3868,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1108,(R Z5245 u124 124),Z1108,Z1108⟩,⟨Z1919,Z5954,Z1919,Z1919⟩,⟨Z2843,Z7002,Z2843,Z2843⟩⟩,⟨⟨Z503,(R Z4462 u124 124),Z503,Z503⟩,⟨Z1288,Z5375,Z1288,Z1288⟩,⟨(R u120 Z2059 120),Z6382,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R Z3237 u61 61),(R Z7192 u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z657,(R (R Z4732 u124 124) u127 127),Z657,Z657⟩,⟨(R u93 Z1476 93),Z5598,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2249,Z6740,Z2249,Z2249⟩,⟨Z3473,(R Z7454 u80 80),Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3545,(R Z7518 u108 108),(R u65 Z20 65)⟩,⟨(R u7 Z710 7),(R Z4793 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1545 126),(R Z5630 u124 124),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6788 u80 80),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨Z262,Z3737,(R Z7765 u108 108),Z262⟩,⟨(R u84 Z998 84),(R Z4979 u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1770,(R Z5767 u127 127),Z1770,Z1770⟩,⟨Z2507,Z6919,Z2507,Z2507⟩⟩,⟨⟨Z387,Z4021,Z387,Z387⟩,⟨(R u7 Z1149 7),(R Z5296 u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1960,Z6054,Z1960,Z1960⟩,⟨(R u57 Z2941 57),Z7047,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z549,(R Z4548 u124 124),Z549,Z549⟩,⟨Z1358,Z5432,Z1358,Z1358⟩,⟨(R u121 Z2125 121),Z6530,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3341,Z7272,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3611,Z7590,(R u1 Z37 1)⟩,⟨Z768,(R Z4833 u115 115),Z768,Z768⟩,⟨Z1612,(R Z5655 u100 100),Z1612,Z1612⟩,⟨(R u126 Z2377 126),(R Z6835 u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨Z295,Z3784,(R Z7839 u108 108),Z295⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5019 u124 124),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1820,(R Z5801 u127 127),Z1820,Z1820⟩,⟨(R Z2635 u52 52),Z6952,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z452,Z4203,Z452,Z452⟩,⟨(R Z1206 u56 56),(R Z5321 u114 114),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u7 Z1986 7),Z6134,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7089,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z565,(R Z4627 u114 114),Z565,Z565⟩,⟨Z1389,(R Z5463 u127 127),Z1389,Z1389⟩,⟨Z2187,Z6626,Z2187,Z2187⟩,⟨Z3386,Z7337,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3656,Z7636,(R u65 Z70 65)⟩,⟨(R u65 Z845 65),(R Z4863 u115 115),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1680,(R (R Z5687 u100 100) u114 114),Z1680,Z1680⟩,⟨Z2423,(R Z6865 u108 108),Z2423,Z2423⟩⟩,⟨⟨(R u71 Z318 71),Z3837,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u93 Z1067 93),Z5198,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1893,(R (R Z5845 u115 115) u124 124),Z1893,Z1893⟩,⟨(R Z2771 u125 125),(R Z6978 u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z482,Z4299,Z482,Z482⟩,⟨(R u120 Z1228 120),(R Z5353 u100 100),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u71 Z2022 71),(R Z6318 u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u64 Z3090 64),Z7146,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R Z625 u29 29),(R Z4679 u114 114),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1421,(R Z5504 u124 124),Z1421,Z1421⟩,⟨Z2235,Z6719,Z2235,Z2235⟩,⟨Z3445,(R Z7413 u80 80),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3694,(R Z7719 u108 108),(R Z165 u20 20)⟩,⟨(R u84 Z902 84),(R (R Z4896 u115 115) u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1724,(R Z5732 u114 114),Z1724,Z1724⟩,⟨(R Z2453 u127 127),Z6892,(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R u7 Z336 7),Z3887,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1119,(R Z5251 u100 100),Z1119,Z1119⟩,⟨Z1923,(R Z5970 u80 80),Z1923,Z1923⟩,⟨(R u120 Z2854 120),(R Z7012 u108 108),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨Z518,(R Z4467 u127 127),Z518,Z518⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5381 u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u120 Z2072 120),Z6406,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7211 u108 108),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4741,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u93 Z1485 93),(R Z5602 u114 114),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2253,(R Z6749 u80 80),Z2253,Z2253⟩,⟨Z3498,(R (R Z7464 u80 80) u108 108),Z3498,Z3498⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39505 ok39505)
