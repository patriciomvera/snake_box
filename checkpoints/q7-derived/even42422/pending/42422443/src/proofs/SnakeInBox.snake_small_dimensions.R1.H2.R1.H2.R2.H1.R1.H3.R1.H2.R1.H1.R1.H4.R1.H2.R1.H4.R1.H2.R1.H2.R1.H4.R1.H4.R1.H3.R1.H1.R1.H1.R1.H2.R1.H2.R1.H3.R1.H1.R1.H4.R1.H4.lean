import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s16250 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9298276029010826690656) (lf 57349) (lf 57349)) (lf 7315365933) (lf 1098995421161226388) (lf 3162383)) (node (node (lf 13490266249) (lf 7231862342004387381256) (lf 13490266249) (lf 13490266249)) (lf 2023615) (lf 1843409) (lf 3391859)) (node (node (lf 10330428896601853558792) (lf 107761669537806) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 7084401006900703232156) (lf 1067481769849749676) (lf 1144021519279570988)) (node (node (lf 1581209) (lf 8781713118765142343716) (lf 1581209) (lf 1581209)) (lf 1712329) (lf 8523849851) (lf 7084252369413516525592))) (node (node (node (lf 1597575) (lf 16577036300) (lf 1597575) (lf 1597575)) (lf 131403384938639) (lf 16711868617) (lf 3309861)) (node (node (lf 1216014783430770703) (lf 8781541966586139164680) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 9150449853405299277976) (lf 15369789605) (lf 878307490654584856)) (node (node (lf 10404369013426366930962) (lf 90169885884436) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1581121) (lf 909421) (lf 1116999922052169780)) (node (node (lf 88255274378863047984037892) (lf 891820486949388356) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1925315) (lf 139104597409980) (lf 7084360458003596869660))) (node (node (node (lf 4630814725) (lf 98417297588260) (lf 4630814725) (lf 4630814725)) (lf 417827) (lf 1117015867253129368) (lf 3227973)) (node (node (lf 10134659219) (lf 78074720927756) (lf 10134659219) (lf 10134659219)) (lf 1548349) (lf 9076870067985174806694) (lf 1008913529384468508)) (node (node (lf 10537361549) (lf 7231970438291049119770) (lf 10537361549) (lf 10537361549)) (lf 8412670172896167502018) (lf 8121131093) (lf 1035935129564659776)) (node (node (lf 6912598055) (lf 13288603718) (lf 6912598055) (lf 6912598055)) (lf 6375989263) (lf 70927023808609) (lf 7379508364282998194206))) (node (node (node (lf 11208302727) (lf 15973376110) (lf 11208302727) (lf 11208302727)) (lf 134702322458773) (lf 140202833862815) (lf 3539285)) (node (node (lf 7822230220957885309074) (lf 891789700623810572) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 95509714816837451367415836) (lf 7449976939) (lf 878304193193394216)) (node (node (lf 12819095695) (lf 7231970443788607258660) (lf 12819095695) (lf 12819095695)) (lf 40136939708425) (lf 991351) (lf 1117010368419266646)) (node (node (lf 3959808035) (lf 15972958318) (lf 3959808035) (lf 3959808035)) (lf 5839167571) (lf 3195139) (lf 9298023803242437673012)))) (node (node (node (node (lf 286727) (lf 1112496869227397128) (lf 286727) (lf 286727)) (lf 103915460010125) (lf 12618104422856248573974) (lf 3326223)) (node (node (lf 1269899) (lf 8781388844198808289288) (lf 1269899) (lf 1269899)) (lf 4362543157) (lf 8634112179769926238370) (lf 3408249)) (node (node (lf 1253527) (lf 891790800135438350) (lf 1253527) (lf 1253527)) (lf 8523341855) (lf 1957999) (lf 954870335063883822)) (node (node (lf 1008911880251736216) (lf 8781532987974186729532) (lf 1008911880251736216) (lf 1008911880251736216)) (lf 876635) (lf 16980599003) (lf 7822284261949826400280))) (node (node (node (lf 1597587) (lf 12013649934) (lf 1597587) (lf 1597587)) (lf 130854635823246) (lf 16711950549) (lf 3375413)) (node (node (lf 9597722761) (lf 8707800026287440527368) (lf 9597722761) (lf 9597722761)) (lf 8254890043) (lf 16443547845) (lf 1135014318682636312)) (node (node (lf 8043492070650799079562) (lf 7674737328758622568468) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 106115624304824) (lf 893009) (lf 900827140340645946)) (node (node (lf 99517413531813) (lf 129755526299716) (lf 99517413531813) (lf 99517413531813)) (lf 15906513101) (lf 140204578824415) (lf 7379535384781250838556))) (node (node (node (lf 10000375941) (lf 891816092325429308) (lf 10000375941) (lf 10000375941)) (lf 1466515) (lf 14967070931) (lf 3211591)) (node (node (lf 14161207443) (lf 7231862344203410636812) (lf 14161207443) (lf 14161207443)) (lf 68723839311931) (lf 16711999657) (lf 1144021518205829148)) (node (node (lf 12684861589) (lf 8707745992987516633114) (lf 12684861589) (lf 12684861589)) (lf 8412670172895966150788) (lf 7852564565) (lf 954873085252239432)) (node (node (lf 15503581351) (lf 1071965571556163654) (lf 15503581351) (lf 15503581351)) (lf 16040730831) (lf 70927023611969) (lf 7084360466799689891884))) (node (node (node (lf 13355835527) (lf 7305541231908302716936) (lf 13355835527) (lf 13355835527)) (lf 466967) (lf 9371954918371161194702) (lf 3318163)) (node (node (lf 1677910035) (lf 129751768203276) (lf 1677910035) (lf 1677910035)) (lf 103916399665325) (lf 1007723) (lf 1026927928699289640)) (node (node (lf 105014032031887) (lf 8781532974780047196196) (lf 105014032031887) (lf 105014032031887)) (lf 13490512069) (lf 2040055) (lf 1117015865977405536)) (node (lf 1417261) (lf 8043744303020015894674) (lf 3514795) (lf 9298023806540972556346)))) (node (node (node (node (lf 1106053) (lf 9127780360) (lf 1106053) (lf 1106053)) (lf 103365704188044) (lf 14967038103) (lf 3522841)) (node (node (lf 147337511141389) (lf 7305793433487435923464) (lf 147337511141389) (lf 147337511141389)) (lf 8120705081) (lf 59930162274341) (lf 3416479)) (node (node (lf 1253525) (lf 129751902421006) (lf 1253525) (lf 1253525)) (lf 17114341567) (lf 131407143362735) (lf 1135014320159031342)) (node (node (lf 15235063971) (lf 129754989428796) (lf 15235063971) (lf 15235063971)) (lf 1794253) (lf 16846250171) (lf 7084324429206577840156))) (node (node (node (lf 872488965) (lf 936847138716516372) (lf 872488965) (lf 872488965)) (lf 385065) (lf 16711852185) (lf 3359035)) (node (node (lf 14026924169) (lf 129751499767816) (lf 14026924169) (lf 14026924169)) (lf 105016045559963) (lf 9003074083391570215076) (lf 878296495806578716)) (node (node (lf 1286173) (lf 8191291198819703324692) (lf 1286173) (lf 1286173)) (lf 1630403) (lf 2056437) (lf 1116999922454822970)) (node (node (lf 125906229502117) (lf 8781713136357328388164) (lf 125906229502117) (lf 125906229502117)) (lf 15906480269) (lf 1148555360443678910) (lf 9298023790048298139676))) (node (node (node (lf 13221666949) (lf 936857586157355078) (lf 13221666949) (lf 13221666949)) (lf 93091568025198314593337364) (lf 16846119067) (lf 3162443)) (node (node (lf 46730922074131) (lf 7305757406889440149516) (lf 46730922074131) (lf 46730922074131)) (lf 68723570860077) (lf 15369576617) (lf 963877533244899358)) (node (node (lf 1302559) (lf 8707755000186771390490) (lf 1302559) (lf 1302559)) (lf 98531217821732469624815622) (lf 16712114405) (lf 1144024269602144328)) (node (node (lf 2751766537) (lf 13959692368) (lf 2751766537) (lf 2751766537)) (lf 16040845519) (lf 8658067553) (lf 7379562415175108132908))) (node (node (node (lf 1122313) (lf 8781289765007005958152) (lf 1122313) (lf 1122313)) (lf 1515687) (lf 9371954918370892693662) (lf 3391845)) (node (node (lf 14429642899) (lf 1062926486464200716) (lf 14429642899) (lf 14429642899)) (lf 139101174472885) (lf 16846282987) (lf 878297596391964716)) (node (node (lf 12953313433) (lf 891802894763343908) (lf 12953313433) (lf 12953313433)) (lf 1646791) (lf 2039929) (lf 1135032463510175844)) (node (lf 892973) (lf 1531287650685304852) (lf 3227913) (lf 9150593972437638709312)))) (node (node (node (node (lf 1597573) (lf 98415418540040) (lf 1597573) (lf 1597573)) (lf 385039) (lf 15101255893) (lf 3490077)) (node (node (lf 1171471) (lf 7674737322161552801800) (lf 1171471) (lf 1171471)) (lf 16711622837) (lf 13134568224772871192612) (lf 878294296514854936)) (node (node (lf 1515673) (lf 84672327663636) (lf 1515673) (lf 1515673)) (lf 12819226783) (lf 1144045712696787118) (lf 900827139937992756)) (node (node (lf 55528357437477) (lf 108864805060676) (lf 55528357437477) (lf 55528357437477)) (lf 1794255) (lf 139104664527037) (lf 9371720694350722990108))) (node (node (node (lf 1409392645) (lf 1112496871106445348) (lf 1409392645) (lf 1409392645)) (lf 532525) (lf 16711753881) (lf 3350935)) (node (node (lf 1712265) (lf 8781713103371979554824) (lf 1712265) (lf 1712265)) (lf 1126004373065261234) (lf 15504007367) (lf 878307490923020316)) (node (node (lf 33537050976269) (lf 130851816718356) (lf 33537050976269) (lf 33537050976269)) (lf 55531042054213) (lf 2056439) (lf 954870336271843392)) (node (node (lf 8412526037914533249156) (lf 936857582734803014) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 5436465167) (lf 8658083965) (lf 9371954881531346681884))) (node (node (node (lf 4764803079) (lf 13960110160) (lf 4764803079) (lf 4764803079)) (lf 134702591025317) (lf 53332690001951) (lf 3244369)) (node (node (lf 46732801187861) (lf 7674737324360576057356) (lf 46732801187861) (lf 46732801187861)) (lf 68723839311925) (lf 126459139653800) (lf 1144021518340046878)) (node (node (lf 12819095707) (lf 122056126218266) (lf 12819095707) (lf 12819095707)) (lf 8486430125394151096454) (lf 16980549845) (lf 1117009268907638868)) (node (node (lf 12416524453) (lf 129757271130206) (lf 12416524453) (lf 12416524453)) (lf 6510223433) (lf 8658034753) (lf 7084387492795500675124))) (node (node (node (lf 9740205152082650513412) (lf 7305604282303086018568) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 1466535) (lf 193522637217886) (lf 3359079)) (node (node (lf 1253401) (lf 90169483231246) (lf 1253401) (lf 1253401)) (lf 103915996946589) (lf 139104127590573) (lf 954870334929666092)) (node (node (lf 12953297049) (lf 122056797306916) (lf 12953297049) (lf 12953297049)) (lf 14027399365) (lf 16712114361) (lf 1144040762276560998)) (node (lf 4094009381) (lf 16443416773) (lf 3244301) (lf 9372062987713613070400))))) (node (node (node (node (node (lf 155653) (lf 9372063005305799114848) (lf 155653) (lf 155653)) (lf 7315234829) (lf 1761367) (lf 3211535)) (node (node (lf 7379454317793297612932) (lf 7305649318299359805448) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 2023591) (lf 6913040483) (lf 3506547)) (node (node (lf 1261038683667202056) (lf 8781532962685419290638) (lf 1261038683667202056) (lf 1261038683667202056)) (lf 9298023808194401697948) (lf 1135037413930401964) (lf 878300895061114926)) (node (node (lf 1843353) (lf 1071946879858491428) (lf 1843353) (lf 1843353)) (lf 1646729) (lf 8389615675) (lf 7084360455804573614104))) (node (node (node (lf 1204363) (lf 98415686975500) (lf 1204363) (lf 1204363)) (lf 131404458745999) (lf 14430052505) (lf 3162411)) (node (node (lf 9961593105864873598982) (lf 891787501600555016) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1531963) (lf 16443613413) (lf 900827138058944536)) (node (node (lf 10404369013426501148690) (lf 7231970434992514236436) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 8657575997) (lf 1056879) (lf 1135014320561684532)) (node (node (lf 88255274414894044227608580) (lf 114362363281476) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 1925339) (lf 2089087) (lf 7379508363183486566428))) (node (node (node (lf 10000343173) (lf 135800692932644) (lf 10000343173) (lf 10000343173)) (lf 1482931) (lf 1117015867118911640) (lf 3293509)) (node (node (lf 10403094675) (lf 81373255860236) (lf 10403094675) (lf 10403094675)) (lf 35738222026805) (lf 16711999717) (lf 1026927927893983260)) (node (node (lf 12684861595) (lf 103364428267546) (lf 12684861595) (lf 12684861595)) (lf 7822338331541218279556) (lf 8121131061) (lf 1116999922857476160)) (node (node (lf 11745435815) (lf 8707863110767084290118) (lf 11745435815) (lf 11745435815)) (lf 7449731087) (lf 70927023808577) (lf 7379562407478526738462))) (node (node (node (lf 13355786375) (lf 1466496) (lf 13355786375) (lf 13355786375)) (lf 9002857885867424759972) (lf 140202699612375) (lf 3359063)) (node (node (lf 7822230218758660702340) (lf 114358605185036) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 95509714830349899516968988) (lf 893035) (lf 878307491728326696)) (node (node (lf 14966579343) (lf 8707709969688055742500) (lf 14966579343) (lf 14966579343)) (lf 44535120453641) (lf 1040503) (lf 1135024766928781398)) (node (node (lf 1342104577880981538) (lf 1071986462277091436) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 14430150867) (lf 3227907) (lf 8265042163909842763828)))) (node (node (node (node (lf 286739) (lf 891811141637423112) (lf 286739) (lf 286739)) (lf 130304812884133) (lf 14967038163) (lf 3375385)) (node (node (lf 1155085) (lf 738665114269679624) (lf 1155085) (lf 1155085)) (lf 3825639449) (lf 1876069) (lf 3506553)) (node (node (lf 10268893321) (lf 114358739402766) (lf 10268893321) (lf 10268893321)) (lf 12953575611) (lf 8523735143) (lf 1008913530592428078)) (node (node (lf 1335331) (lf 108864268189756) (lf 1335331) (lf 1335331)) (lf 1486246157188972610) (lf 16980598971) (lf 6420223628153316507676))) (node (node (node (lf 1597603) (lf 1062947927880466446) (lf 1597603) (lf 1597603)) (lf 1071961176664227982) (lf 15101239449) (lf 3391797)) (node (node (lf 1171597) (lf 8781587002582412951560) (lf 1171597) (lf 1171597)) (lf 4228341787) (lf 16443547813) (lf 1144021517937393688)) (node (node (lf 8043618172539944263818) (lf 108861583835156) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 565315) (lf 1056849) (lf 963877535123947578)) (node (node (lf 95119098552453) (lf 130855037943876) (lf 95119098552453) (lf 95119098552453)) (lf 14027432077) (lf 140204578824383) (lf 9297996768450533867548))) (node (node (node (lf 11074117765) (lf 891820490371940420) (lf 11074117765) (lf 11074117765)) (lf 1482805) (lf 16846151899) (lf 3227975)) (node (node (lf 1220629) (lf 90169349013516) (lf 1220629) (lf 1220629)) (lf 33539064504365) (lf 15503794345) (lf 878297595452440606)) (node (node (lf 12684861581) (lf 8781532969282489057306) (lf 12684861581) (lf 12684861581)) (lf 56630687899719) (lf 7852564533) (lf 1008916280780783688)) (node (node (lf 8486285992611741450374) (lf 122059750096976) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14966972615) (lf 8658067577) (lf 9297969755648862617644))) (node (node (node (lf 13355901063) (lf 7674476113383164837896) (lf 13355901063) (lf 13355901063)) (lf 93696104730989123072213014) (lf 8265145767599913156766) (lf 3375457)) (node (node (lf 2080579607) (lf 130851279847436) (lf 2080579607) (lf 2080579607)) (lf 139100906021037) (lf 16040960235) (lf 1116999921246863400)) (node (node (lf 122608365592719) (lf 7674737337554715590692) (lf 122608365592719) (lf 122608365592719)) (lf 13490512069) (lf 2089207) (lf 1135030264486920288)) (node (lf 368677) (lf 1744981) (lf 3547567) (lf 9298059835337991585850)))) (node (node (node (node (lf 1138821) (lf 16577003528) (lf 1138821) (lf 1138821)) (lf 129754989961356) (lf 14430036119) (lf 3162395)) (node (node (lf 1206988891270258692) (lf 107761266884616) (lf 1206988891270258692) (lf 1206988891270258692)) (lf 12953526453) (lf 64328208785445) (lf 3359103)) (node (node (lf 10268876937) (lf 130851414065166) (lf 10268876937) (lf 10268876937)) (lf 12819325103) (lf 1144045712696983758) (lf 1144021519413788718)) (node (node (lf 1351717) (lf 130854501072956) (lf 1351717) (lf 1351717)) (lf 1925325) (lf 9372081034554964132026) (lf 7379472334386467536924))) (node (node (node (lf 1409359877) (lf 1112503467102568468) (lf 1409359877) (lf 1409359877)) (lf 532527) (lf 16711950537) (lf 3506491)) (node (node (lf 1712271) (lf 130851011411976) (lf 1712271) (lf 1712271)) (lf 138001394393243) (lf 1892455) (lf 878297595318222876)) (node (node (lf 15944730714125) (lf 8707800032884510294036) (lf 15944730714125) (lf 15944730714125)) (lf 1728707) (lf 2007267) (lf 1135014320964337722)) (node (node (lf 6641602578041397330052) (lf 114362497499206) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1695823) (lf 1148555360443547838) (lf 9298059818845317169180))) (node (node (node (lf 13221798021) (lf 16577511494) (lf 13221798021) (lf 13221798021)) (lf 93091568007182266614972436) (lf 1126021967331868826) (lf 3195211)) (node (node (lf 29139004497941) (lf 103363488743436) (lf 29139004497941) (lf 29139004497941)) (lf 68723570860061) (lf 16711753897) (lf 1008913529518686238)) (node (node (lf 52228882915343) (lf 8781541976481743814682) (lf 52228882915343) (lf 52228882915343)) (lf 98531217821735768159698950) (lf 16712114389) (lf 963886881576763476)) (node (node (lf 3825541129) (lf 8781713142954398154832) (lf 3825541129) (lf 3825541129)) (lf 14966972559) (lf 8658067521) (lf 9150449846254446313516))) (node (node (node (lf 40134926082057) (lf 5682263782215928414216) (lf 40134926082057) (lf 40134926082057)) (lf 1515671) (lf 9371950412022486253726) (lf 3457381)) (node (node (lf 14429708439) (lf 1071933685718958092) (lf 14429708439) (lf 14429708439)) (lf 106115557073053) (lf 1941613) (lf 878300894926897196)) (node (node (lf 1581215) (lf 114360215797796) (lf 1581215) (lf 1581215)) (lf 13490512009) (lf 13872528070710259515448) (lf 1144039662764933220)) (node (lf 7315234853) (lf 14295916741) (lf 3326217) (lf 9298167925027583557696)))) (node (node (node (node (lf 1138823) (lf 135798813884424) (lf 1138823) (lf 1138823)) (lf 909359) (lf 16711868629) (lf 3178789)) (node (node (lf 1215997190170861574) (lf 108860778528776) (lf 1215997190170861574) (lf 1215997190170861574)) (lf 12953526441) (lf 13134604257418382180388) (lf 878296495538143256)) (node (node (lf 12416393353) (lf 8781343814799604269076) (lf 12416393353) (lf 12416393353)) (lf 17114325167) (lf 1144045712428351662) (lf 954870335466537012)) (node (node (lf 55528894308389) (lf 8191246189211708604484) (lf 55528894308389) (lf 55528894308389)) (lf 1925327) (lf 139105000128748) (lf 6641611578635998052380))) (node (node (node (lf 2483134469) (lf 936847139790258212) (lf 2483134469) (lf 2483134469)) (lf 532521) (lf 1008923978503880856) (lf 3547567)) (node (node (lf 114358739894408) (lf 1062924287440945160) (lf 114358739894408) (lf 114358739894408)) (lf 9224227824150620029082) (lf 15504007335) (lf 900805696709787676)) (node (node (lf 1279055281468424212) (lf 9933160468) (lf 1279055281468424212) (lf 1279055281468424212)) (lf 11953868501719538221060) (lf 2056403) (lf 963877535526600768)) (node (node (lf 8412526040113556504708) (lf 122059079008326) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 6375989319) (lf 70927023841377) (lf 9298275991627431346204))) (node (node (node (lf 4764852231) (lf 13959618640) (lf 4764852231) (lf 4764852231)) (lf 103915996881045) (lf 69825498701855) (lf 3342673)) (node (node (lf 99516339626131) (lf 108861046964236) (lf 99516339626131) (lf 99516339626131)) (lf 68723839311917) (lf 1117019166727536808) (lf 878296496611885096)) (node (node (lf 14966579355) (lf 129752707727386) (lf 14966579355) (lf 14966579355)) (lf 8486466157489704943750) (lf 16980549813) (lf 1135023667417153620)) (node (node (lf 11342749833) (lf 130856782774366) (lf 11342749833) (lf 11342749833)) (lf 1513262256791076936) (lf 70926620958785) (lf 7379535397975390371892))) (node (node (node (lf 9740205152083657170950) (lf 84671522357256) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1466519) (lf 15101321425) (lf 3457383)) (node (node (lf 13745439023113) (lf 738668412804562958) (lf 13745439023113) (lf 13745439023113)) (lf 139100905971885) (lf 139104127393965) (lf 1008913530458210348)) (node (node (lf 1581213) (lf 129753378816036) (lf 1581213) (lf 1581213)) (lf 1646789) (lf 16712114361) (lf 1135043458626453624)) (node (lf 3020201997) (lf 14295802005) (lf 3260685) (lf 9372081002112122585152))))) (node (node (node (node (node (lf 286725) (lf 9372081032898448162936) (lf 286725) (lf 286725)) (lf 59926403915789) (lf 12618104422856248672278) (lf 3244303)) (node (node (lf 1155211) (lf 7674584199774221926408) (lf 1155211) (lf 1155211)) (lf 9076653869361316282518) (lf 6778806307) (lf 3252619)) (node (node (lf 10268893333) (lf 882783600880680974) (lf 10268893333) (lf 10268893333)) (lf 9298010295745849426076) (lf 9298226494919463764140) (lf 878304193596047406)) (node (node (lf 15101075609) (lf 7305793462074738245692) (lf 15101075609) (lf 15101075609)) (lf 745551) (lf 17114833147) (lf 9150395792063801491480))) (node (node (node (lf 1335435) (lf 135799082319884) (lf 1335435) (lf 1335435)) (lf 104465350049934) (lf 16711868569) (lf 3195179)) (node (node (lf 11745353871) (lf 114358336749576) (lf 11745353871) (lf 11745353871)) (lf 4228358203) (lf 15906676933) (lf 954870333587488792)) (node (node (lf 102815008792731) (lf 103364025614356) (lf 102815008792731) (lf 102815008792731)) (lf 12953575613) (lf 909393) (lf 1144021519816441908)) (node (node (lf 95119098552483) (lf 8707800059272789360708) (lf 95119098552483) (lf 95119098552483)) (lf 8634058124478226382986) (lf 70927023726687) (lf 9297969746852769595420))) (node (node (node (lf 11074084997) (lf 882808893070671932) (lf 11074084997) (lf 11074084997)) (lf 1532083) (lf 1794139) (lf 3342661)) (node (node (lf 14161191059) (lf 7305604284502109274124) (lf 14161191059) (lf 14161191059)) (lf 35738222026797) (lf 15504023721) (lf 1116999920441557020)) (node (node (lf 103914386186389) (lf 7305793443383040573466) (lf 103914386186389) (lf 103914386186389)) (lf 8412634141899923931268) (lf 8389566549) (lf 1135014321366990912)) (node (node (lf 11745419427) (lf 8781713137456840015942) (lf 11745419427) (lf 11745419427)) (lf 14027448519) (lf 8658083937) (lf 9298059825442386935848))) (node (node (node (lf 10134610055) (lf 1071986465699643500) (lf 10134610055) (lf 10134610055)) (lf 9002857885867424759956) (lf 140202699612319) (lf 3408215)) (node (node (lf 7822230220957683957892) (lf 936825696897597452) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 106115557187765) (lf 909419) (lf 954870334661230632)) (node (node (lf 14966841503) (lf 7305793448880598712356) (lf 14966841503) (lf 14966841503)) (lf 44535120437257) (lf 974951) (lf 1144031966183538774)) (node (lf 1342130966160048162) (lf 14698602707) (lf 3252619) (lf 9298059832039456702516)))) (node (node (node (node (lf 548899) (lf 936847137911209992) (lf 548899) (lf 548899)) (lf 130303739076749) (lf 14430134423) (lf 3408153)) (node (node (lf 147336437276676) (lf 7305757404690416893960) (lf 147336437276676) (lf 147336437276676)) (lf 8120639541) (lf 59930162520133) (lf 3187075)) (node (node (lf 10268876937) (lf 8191291195521168441358) (lf 10268876937) (lf 10268876937)) (lf 12953575599) (lf 7449927727) (lf 1026927929101942830)) (node (node (lf 303139) (lf 114361826410556) (lf 303139) (lf 303139)) (lf 1695949) (lf 17114816731) (lf 7084306414808068325404))) (node (node (node (lf 7158066364012550996100) (lf 1071955127135223822) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 385069) (lf 16711852233) (lf 3522869)) (node (node (lf 14026924173) (lf 936823497874341896) (lf 14026924173) (lf 14026924173)) (lf 8254873627) (lf 15369543845) (lf 878288799225069596)) (node (node (lf 8043618171440365453450) (lf 891794098670321684) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 581699) (lf 958563) (lf 1008913531397734458)) (node (node (lf 125905692598437) (lf 13154385988) (lf 125905692598437) (lf 125905692598437)) (lf 15906480325) (lf 140203773386943) (lf 7379562406379015110684))) (node (node (node (lf 13221601413) (lf 936856486645727300) (lf 13221601413) (lf 13221601413)) (lf 33538661720085) (lf 14967070875) (lf 3342663)) (node (node (lf 15944596496403) (lf 738667313292935180) (lf 15944596496403) (lf 15944596496403)) (lf 33539064504349) (lf 16711983305) (lf 878307491057238046)) (node (node (lf 103914386137229) (lf 7674737332057157451802) (lf 103914386137229) (lf 103914386137229)) (lf 98530627489893313900199942) (lf 7852433461) (lf 1117002671837872200)) (node (node (lf 1384489) (lf 129756331606096) (lf 1384489) (lf 1384489)) (lf 16040714439) (lf 70926889590881) (lf 7084387488397454164012))) (node (node (node (lf 13356032135) (lf 76974940848136) (lf 13356032135) (lf 13356032135)) (lf 1515699) (lf 9371954918371161194654) (lf 3514795)) (node (node (lf 5838675991) (lf 9396289548) (lf 5838675991) (lf 5838675991)) (lf 106115557138605) (lf 15906726115) (lf 1135014319756378152)) (node (node (lf 1302685) (lf 108862657576996) (lf 1302685) (lf 1302685)) (lf 14027399367) (lf 2023655) (lf 1144037463741677664)) (node (lf 499757) (lf 46734814781461) (lf 3178761) (lf 7822320312737077985344)))) (node (node (node (node (lf 1204357) (lf 1062947927477813256) (lf 1204357) (lf 1204357)) (lf 1062952877763625100) (lf 122609976631447) (lf 3195163)) (node (node (lf 11611119757) (lf 8707745983091911983112) (lf 11611119757) (lf 11611119757)) (lf 12416622761) (lf 13134604257418382426180) (lf 3383707)) (node (node (lf 12416393365) (lf 9530507278) (lf 12416393365) (lf 12416393365)) (lf 12819325087) (lf 1144045712696983726) (lf 878304193998700596)) (node (node (lf 55528088969251) (lf 12617515068) (lf 55528088969251) (lf 55528088969251)) (lf 1679499) (lf 2072701) (lf 8412490002516081475612))) (node (node (node (lf 2483101701) (lf 936847139119169562) (lf 2483101701) (lf 2483101701)) (lf 4362444841) (lf 15101141145) (lf 3277117)) (node (node (lf 1155209) (lf 9127854088) (lf 1155209) (lf 1155209)) (lf 138001528610971) (lf 13208400242012121219110) (lf 878300893853155356)) (node (node (lf 33537051025429) (lf 122055723565076) (lf 33537051025429) (lf 33537051025429)) (lf 1859779) (lf 2007251) (lf 1144021520219095098)) (node (node (lf 8412526040113757855906) (lf 8191291226307494019142) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 5436465223) (lf 1148553160883421374) (lf 9150593952646429409308))) (node (node (node (lf 1105927) (lf 1062958375723958342) (lf 1105927) (lf 1105927)) (lf 103916265447589) (lf 1826911) (lf 3178833)) (node (node (lf 46731190542357) (lf 107761535320076) (lf 46731190542357) (lf 46731190542357)) (lf 35738221977645) (lf 136354878750920) (lf 1116999920575774750)) (node (node (lf 10671579287) (lf 114359544709146) (lf 10671579287) (lf 10671579287)) (lf 8486466157489772093634) (lf 16712114357) (lf 1008922877850550356)) (node (node (lf 11342766245) (lf 1062963869859545168) (lf 11342766245) (lf 11342766245)) (lf 16040714383) (lf 70926889394241) (lf 9298023798844391161900))) (node (node (node (lf 9740061028098481635332) (lf 81372987424776) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 2023609) (lf 1843297) (lf 3506533)) (node (node (lf 14429642887) (lf 81373390077966) (lf 14429642887) (lf 14429642887)) (lf 139101174472877) (lf 8389501029) (lf 878304193461829676)) (node (node (lf 1843359) (lf 8191291207615796346916) (lf 1843359) (lf 1843359)) (lf 13490512009) (lf 1693419988264583224) (lf 1117019164512288870)) (node (lf 4094009357) (lf 14295916693) (lf 3178765) (lf 9371954901322555981888)))) (node (node (node (node (lf 1204359) (lf 936847138179645452) (lf 1204359) (lf 1204359)) (lf 7449468943) (lf 14430150809) (lf 3195173)) (node (node (lf 1216014782356905990) (lf 8191246156226359771144) (lf 1216014782356905990) (lf 1216014782356905990)) (lf 12953526425) (lf 15906676963) (lf 878297595049787416)) (node (node (lf 32437673631771) (lf 693635715065659412) (lf 32437673631771) (lf 32437673631771)) (lf 17114325151) (lf 8657952877) (lf 1008913530995081268)) (node (node (lf 55528894341157) (lf 8707755023276515573828) (lf 55528894341157) (lf 55528894341157)) (lf 1695883) (lf 139105000128700) (lf 7084333436405832597532))) (node (node (node (lf 4630618117) (lf 16577232932) (lf 4630618117) (lf 4630618117)) (lf 434227) (lf 1117015867253227672) (lf 3178821)) (node (node (lf 1204243) (lf 1071931486695702536) (lf 1204243) (lf 1204243)) (lf 1126003273486450842) (lf 16040911047) (lf 900827138327379996)) (node (node (lf 1279055281468424204) (lf 7231862351899992031258) (lf 1279055281468424204) (lf 1279055281468424204)) (lf 11953940559313576148996) (lf 2056371) (lf 1008913531800387648)) (node (node (lf 8412526040113757855876) (lf 129755660517446) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 7449731143) (lf 70927023841345) (lf 9372062967922403770396))) (node (node (node (lf 9597689991) (lf 16577593424) (lf 9597689991) (lf 9597689991)) (lf 134702859460773) (lf 69825364418591) (lf 3391829)) (node (node (lf 6641530511650192507012) (lf 8191246158425383026700) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 68723570810925) (lf 136354878521512) (lf 878297596123529256)) (node (node (lf 10671546511) (lf 130852219371546) (lf 10671546511) (lf 10671546511)) (lf 1646665) (lf 16443547829) (lf 1144030866671910996)) (node (node (lf 12416524425) (lf 130857722298476) (lf 12416524425) (lf 12416524425)) (lf 15101206733) (lf 8657838145) (lf 9297996781644673400884))) (node (node (node (lf 9740205152083657170948) (lf 8707556831907562078216) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 1564839) (lf 1843423) (lf 3285391)) (node (node (lf 1261021641035644936) (lf 7231970431693979353102) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 139100905971869) (lf 1135037413930598604) (lf 1026927928967725100)) (node (node (lf 1843357) (lf 130852890460196) (lf 1843357) (lf 1843357)) (lf 13490495625) (lf 2039993) (lf 1144050657881211000)) (node (lf 7315234853) (lf 16443416725) (lf 3293453) (lf 9150593976835685220424))))) (node (node (node (node (node (lf 155655) (lf 882803942382665736) (lf 155655) (lf 155655)) (lf 59927477723149) (lf 12618104419007622332438) (lf 3293455)) (node (node (lf 1171595) (lf 90169080578056) (lf 1171595) (lf 1171595)) (lf 1515577) (lf 15504023779) (lf 3375481)) (node (node (lf 84122774184073) (lf 108861181181966) (lf 84122774184073) (lf 84122774184073)) (lf 4228341791) (lf 1135037413527748780) (lf 878307492130979886)) (node (node (lf 1843393) (lf 107764756545596) (lf 1843393) (lf 1843393)) (lf 876623) (lf 16980599019) (lf 7379562404179991855128))) (node (node (node (lf 1335443) (lf 882803942785318926) (lf 1335443) (lf 1335443)) (lf 130853629116558) (lf 15101239497) (lf 3309867)) (node (node (lf 7600842271574514024582) (lf 8191291192222633558024) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 4094124059) (lf 15906676901) (lf 1116999920173121560)) (node (node (lf 6862900449933387776138) (lf 107762072190996) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 12953559225) (lf 1056877) (lf 878307492936286266)) (node (node (lf 99517413499043) (lf 122058944790596) (lf 99517413499043) (lf 99517413499043)) (lf 14027432133) (lf 115457138711704186634616894) (lf 7084387479601361141788))) (node (node (node (lf 13221568645) (lf 1112496872717058108) (lf 13221568645) (lf 13221568645)) (lf 1466531) (lf 6376087579) (lf 3162439)) (node (node (lf 10403111059) (lf 84671790792716) (lf 10403111059) (lf 10403111059)) (lf 35738222026781) (lf 16711999689) (lf 1135014318951071772)) (node (node (lf 10537312397) (lf 107762474844186) (lf 10537312397) (lf 10537312397)) (lf 8412670170696942895236) (lf 8389566517) (lf 1144021520621748288)) (node (node (lf 11745419399) (lf 1062958372301406278) (lf 11745419399) (lf 11745419399)) (lf 14966989007) (lf 8658083905) (lf 6862999537914772619308))) (node (node (node (lf 11208351879) (lf 7231754255613330292744) (lf 11208351879) (lf 11208351879)) (lf 9002839869819446395028) (lf 140202699579551) (lf 3473751)) (node (node (lf 7822230220957885309060) (lf 122055186694156) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 139101174472891) (lf 876643) (lf 1008913530189774888)) (node (node (lf 87421577519247) (lf 107763145932836) (lf 87421577519247) (lf 87421577519247)) (lf 1477224663142137864) (lf 974935) (lf 1026943873429831776)) (node (lf 1342130966965370924) (lf 14430134419) (lf 3318163) (lf 9371846808334429126708)))) (node (node (node (node (lf 9518817198302440767492) (lf 9127223304) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 130304812884109) (lf 14967038151) (lf 3490073)) (node (node (lf 147337511018500) (lf 8781496930589865377800) (lf 147337511018500) (lf 147337511018500)) (lf 4362543129) (lf 64328745918533) (lf 3219847)) (node (node (lf 12416393365) (lf 122055320911886) (lf 12416393365) (lf 12416393365)) (lf 12953575583) (lf 140203773452463) (lf 1116999921649516590)) (node (node (lf 11208532131) (lf 122058407919676) (lf 11208532131) (lf 11208532131)) (lf 1679555) (lf 17114816699) (lf 6420241642551826022428))) (node (node (node (lf 1089541) (lf 882803943187972116) (lf 1089541) (lf 1089541)) (lf 4362461225) (lf 14295834777) (lf 3408183)) (node (node (lf 1171593) (lf 122054918258696) (lf 1171593) (lf 1171593)) (lf 94905178124558541550665754) (lf 130307497435301) (lf 878294296783290396)) (node (node (lf 8043618172539877081226) (lf 114359142055956) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1614019) (lf 111830139851395718072385586) (lf 1035935129162006586)) (node (node (lf 99517413499013) (lf 8707863109667572662340) (lf 99517413499013) (lf 99517413499013)) (lf 13758931085) (lf 1148555360443678942) (lf 7822284264148849655836))) (node (node (node (lf 11074183301) (lf 1071964475467087940) (lf 11074183301) (lf 11074183301)) (lf 93091568025198314593337380) (lf 14698569883) (lf 3490121)) (node (node (lf 29138736029715) (lf 7231970430594467725324) (lf 29138736029715) (lf 29138736029715)) (lf 68723570860085) (lf 16711983273) (lf 900827138461597726)) (node (node (lf 846763051944411276) (lf 108861986488346) (lf 846763051944411276) (lf 846763051944411276)) (lf 98531217785703672605851654) (lf 16980582645) (lf 1135017070347386952)) (node (node (lf 2751782921) (lf 130855843250256) (lf 2751782921) (lf 2751782921)) (lf 13893165199) (lf 70926889590849) (lf 9297996777246626889772))) (node (node (node (lf 7305658333200028598407) (lf 78074452492296) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1564857) (lf 9371954918371161129118) (lf 3375461)) (node (node (lf 5838725143) (lf 999876091680899084) (lf 5838725143) (lf 5838725143)) (lf 106115557138589) (lf 16040943843) (lf 1144021519011135528)) (node (node (lf 1302681) (lf 8707755005684329529380) (lf 1302681) (lf 1302681)) (lf 14027399367) (lf 2023639) (lf 1117018065000661092)) (node (lf 368653) (lf 64327135043605) (lf 3211529) (lf 8265042170506912530496)))) (node (node (node (node (lf 1335429) (lf 1112518859460280328) (lf 1335429) (lf 1335429)) (lf 1433647) (lf 9076798001593970114710) (lf 3277083)) (node (node (lf 7527046286980775231620) (lf 8781532959386884407304) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 12416622745) (lf 13134604257418382426148) (lf 878287699444989976)) (node (node (lf 1253513) (lf 8781713106670514438158) (lf 1253513) (lf 1253513)) (lf 17114325179) (lf 1076488969238724782) (lf 878307492533633076)) (node (node (lf 29140078370853) (lf 7674737355146901635140) (lf 29140078370853) (lf 29140078370853)) (lf 1695939) (lf 139105067180221) (lf 9297933718055750565916))) (node (node (node (lf 4630585349) (lf 882803944261713956) (lf 4630585349) (lf 4630585349)) (lf 368681) (lf 16711950489) (lf 3309885)) (node (node (lf 1712269) (lf 8707863076682223829000) (lf 1712269) (lf 1712269)) (lf 855787295844221082) (lf 16040911075) (lf 878304192388087836)) (node (node (lf 33537051025421) (lf 129752305074196) (lf 33537051025421) (lf 33537051025421)) (lf 1613893) (lf 2007219) (lf 900827140743299136)) (node (node (lf 8412490009117514285188) (lf 8707800060372300988486) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 6376005711) (lf 70927023841401) (lf 9298167905236374257692))) (node (node (node (lf 1006706695) (lf 108863664685126) (lf 1006706695) (lf 1006706695)) (lf 101716973625493) (lf 69825498701911) (lf 3211601)) (node (node (lf 46732801155093) (lf 882782501369053196) (lf 46732801155093) (lf 46732801155093)) (lf 35738221977629) (lf 136354878750888) (lf 1135014319085289502)) (node (node (lf 10671579279) (lf 936833393478991898) (lf 10671579279) (lf 10671579279)) (lf 7896134315035445444742) (lf 16980549861) (lf 1035944475614822484)) (node (node (lf 11342766217) (lf 1071971069114302544) (lf 11342766217) (lf 11342766217)) (lf 1712209) (lf 8658034785) (lf 9371846803936382615596))) (node (node (node (lf 9740205143286557491204) (lf 6051225685288554807304) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 1564851) (lf 70925010329681) (lf 3539301)) (node (node (lf 7895918115861830975622) (lf 84671925010446) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 139101174472861) (lf 8389500973) (lf 878307491996762156)) (node (node (lf 1286297) (lf 936838891037130788) (lf 1286297) (lf 1286297)) (lf 14027399365) (lf 2040053) (lf 1135033563021803622)) (node (lf 7315234829) (lf 117112149942421) (lf 3195149) (lf 9298276011418640646208)))) (node (node (node (node (lf 1335431) (lf 12013633548) (lf 1335431) (lf 1335431)) (lf 7449468943) (lf 16711950551) (lf 3227941)) (node (node (lf 1216014783430647814) (lf 8707754990291166740488) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 16711688377) (lf 15369789637) (lf 878300893584719896)) (node (node (lf 10404368998033204142098) (lf 7231862348601457147924) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9371810785588751483038) (lf 7449976913) (lf 1026927929504596020)) (node (node (lf 88253503491431971867082756) (lf 8781541999571487998020) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1794243) (lf 139105000063164) (lf 6862999529118679597084))) (node (node (node (lf 2483200005) (lf 1071955128611618852) (lf 2483200005) (lf 2483200005)) (lf 483379) (lf 1117010369560772760) (lf 3195205)) (node (node (lf 1812111379) (lf 7305550241306580729868) (lf 1812111379) (lf 1812111379)) (lf 1126004372998078618) (lf 16040911015) (lf 954870333855924252)) (node (node (lf 10537361557) (lf 90170288537626) (lf 10537361557) (lf 10537361557)) (lf 11953940565910645915652) (lf 9224480056518695862450) (lf 1026927930309902400)) (node (node (lf 6912548903) (lf 130855172161606) (lf 6912548903) (lf 6912548903)) (lf 5302181903) (lf 8658083961) (lf 9372080982320913285148))) (node (node (node (lf 10134560903) (lf 1062963873282097232) (lf 10134560903) (lf 10134560903)) (lf 134702859460757) (lf 140202833862871) (lf 3490133)) (node (node (lf 7822122132367603810436) (lf 8707754992490189996044) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 68723570810909) (lf 136354744303784) (lf 878300894658461736)) (node (node (lf 14966579351) (lf 10335813658) (lf 14966579351) (lf 14966579351)) (lf 44535120453701) (lf 9298276040562678857908) (lf 1008923977362178134)) (node (node (lf 828755251310133384) (lf 15838740588) (lf 828755251310133384) (lf 828755251310133384)) (lf 1008921229322191048) (lf 3162371) (lf 7822284277342989189172))) (node (node (node (lf 11342651529) (lf 6936714436824497684488) (lf 11342651529) (lf 11342651529)) (lf 1564823) (lf 15101321425) (lf 3482023)) (node (node (lf 1261038683667218452) (lf 7305793436785970806798) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 139100905906333) (lf 1135037413930598572) (lf 1116999921515298860)) (node (node (lf 15101075613) (lf 11006902308) (lf 15101075613) (lf 15101075613)) (lf 13490495625) (lf 2056315) (lf 1144052856904466556)) (node (lf 4094009357) (lf 134704470204565) (lf 3326221) (lf 9298167929425630068808))))))
set_option maxRecDepth 524288 in
private def p16250 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1402545c3d308dd2a261f983f90a7d2a1e25381b6950b15642ce4a8393e6027253ec18d03c9280625e835493ff0f444ff400d83e200321c5c40f06a9003610c800d0c06027a006c62509c608641c5800d03c91a0e53e833c894308645008682832306442504a818706110a53fc47d08d529e62018350949b0fdc29f4a4787d6037a342c13f0d09043e027810e948b030c0944a21879a12f428b4257888e095a507c057013927b61018a5889431284348c4b709111a3e02b8a028d1b015c04f46858186037a341c4e30432079a2c7c1db01050c5e2c78317057119fe10e89f4800f054c08f800701390d6625e83588ce7015c2fa89f3013d19c604f800903c919b64f98669843227d22f2c219013d167e044859e8b4f021c5224575807a179212bc03904ad15961958a78837f15940df45678796283a25ac56509690cee195833a867f0cac19f433d86560cf2202c567080915ce2b389ec8ac315842b945638ac215d2203c567080d0d4e2b185a686a30cb41a9434f865a0d42127c32d069d08f611e824e84a708f4129434d865a0d3231dc245149918e61e68a208c2318ec30846098c7218221c5c68f0715003e347800e8c3b1a3c30e465f8cda197a327c66d0c9d186633686188ca719fc33946518d2219c231bc6690c6d178e34285e28c971a1432545e18d1a17822efc68d0bbd14be341852e8717194c1c545e18ca20e2a007c5e1001d178e2f1800e8bbf177c00749f5877e27d2023c047068908a62b58228942315ac508412b811204aa093c089024d04b6044812c825f0224097435b86620d6a1aac33106a927a604389e8814f021c053428985220a2215ec245057916c62b585b08253022409443e986660fa204bc085012d0d0e19783428b6b15ac2da426584860992260c56d09810d5e198835689130cd42444341865e0d021a4c32f06910d1e1978346868b0cbc1a244178ade105a4f3c32f13cd095e09980bf148e024a087c285021e095c06e4a7d8c7e17ba53dc3cd074928e61e58a388953127c254853e94f300f410284910bc9018602f806094ef07dc0474a75839a12cc26c406180c20a122f9c6390be51a0602c8a548c5f0e04220426b84d614bc340862e837b076414241b5837a005c0da416782ce0a12539c00b024107760ee828494df29bc1da89cd0a4e274230ac68f0c2929c602281db037929be53789b70a56271a537c5270a5226e2536c32f074e0d0a535c5ef0bef1a3c2fb4a6988f60f7a533c32f00a60d1215dc2450575299639e87470b821d0a531c58d04c5255e153895694c3007c0db407d8496039203dc07d000201ea15cc2450571297e01483a494bb1ab40b986b8949b162c15c48df866a14fa0d1c24b034519f614d8328870b0e1452646358cfa18d2100c20103fe237a52dc1370121013619783af009a12b41a24a598062023a52bc56f0ad611a22bcc5790a7d2956018807894a7037c17780e28c2f19f430b4a5182c611ba527c249048e00b2522c16113d1288625e836b06b111c601e8a4482c305740b08284837f06fc25a446d88e20e6423645b387360e8c23542b78ad60c5c51042638ad616ca0d3c24505d2099413182b7009e069c061802c9463091451846018c021a342f645ff811e0f6c2ff86390cb528c618a82b68d2b0a7c51845f1811e17e403c82af8d0a17c211fc23f023a0aba349c6950d25047e2238153023d293605f811e9497290c0474a498c0618fe347863e948f047c30985f4948b023419d8a438bfe18e43224a418c961a143024a3f81ae0942318c6950c6128f618c8224893b127429f4a2994520942511c2ff0a010e765118250872b0e741ca8a3b87020f7a4e9c52b0a4e148c4e94a39881e11aa51bc1c3044928d629d859c94670c6c28b4a3186220ca2516c2250a2d198e08880dc8c5b15842a089ed0aea28b433145eb8bd618b2128c23d04a116be2b585850b5d1976348865c945f090c17882930ab60992516c6950d0d0afe122858f057d28ae06c811d123128a63158688944f156c2ce4a258ab616142ce467b8cce19fc33d4a238c1a03fa305c5a10c151836306862b8d2218aa510c58f0b6519e634a8678943f12fc142480b87062852307c35f101517a62f4860e943b09142b5858f0a7d286e121826284cf090c1334a19883611aa089c1130105285e08b80ba942b045c041486b8cf21a543054867870202ea2d0c6950cc508a62c285b0844f21ac433835f10d1072e113827d0451063e0c781ca8b3f05640aa812d048a0ae429c82848a631684298859e9427091415b4a11862216ca507c40f06ad19063428640941b09f419444098ace10224f3c04d13cd0d6619883588c471a3431145e5811e17e42f286410679189e195849100820cf22f3c5e70c4d282e27583a49413043406e46438c8618863348620940f112429f4a0586320a12312c68f0c49280e10e809e8c3727cc30d4a01813e27be4f7862493ff11341d249fd808207441b089fb80b201e24fcc4e504360792340c6910d01191e346864693ef188c34685f493eb016c04f49eb863a16144f54387813e0e1c0f249f38d1a1802309c68d0c2527c630a89ef8d1e180a30fc6850c3d27b61f0840493d715ac23085b285770c5c2c782ba93d30f5405349e7875e0d124f2c56b0a1e072426047858906125a25ac48309690a26144828f0f09) (q (ReplayFast.packedGroup 6 0x7ac15641218266048252dc28b1609128602d84a093ef07bc4fb4207840e296a11ec28d04792c461df8b1095c701445714b07851a2c1a56ec44915b92d161e9816b0636029a0c8c4ef03212c962ef85ed00f1056609f8159164a0c2c0c44685808604343424a339466144a238c32b08e12d0e1da83630acd0ac60a182b102b2049a5a0c15b089a050c0944a79896629e4235410b8216020a03dca6b00f52806207837114012cfe034837491bf0ccc46f4b3d87920f7a59dc20d0a092ce61bd804c883317ec2f6435788320d5a2f0c3bb0bc12bfe2268afe966f191c26c84b30acd2cd61bc8b0096630eb41bc8b30966712045804b31894a0d12597c4a50681014e1d68052965b18f432289f30be6027c11880788c87190c19e4aaf83a207ac02b8035155d2cae207843a9653012404b4aaf80f20ab62f689f30bde1894156451b85d62aba28ac51b07361452593c3b1012d2c960618126882310442354b23826623a256ac459020529ce318862886270c4c1124a438a8e094211ec5430479286e2ad8a1a8c470c4c28c43898c46184c0f381e3071229ca102c03d040a290c5764ac386de2b5231ac29904c917ee1df8ac285c304dc153809305c218d42fd40a183de08642f280a1001204740f14aa383de2a8a567c03b159d185e1e086168097012c104809696171394585438b87960e2a541ca8300ed29860088a60877b0ef42b34b13818e05540944a5f82ea029a526c39114990ace17a85308113022422882b314bd0d361df834c95bf129c1d8820d15192b0e02d89f30c8e2b0c04f4ad9806e0d9419d4a81807a0cea1a6c64713e6016c1a6809d0ae7100c589456780b2093a1b4c4a709fd09a619883690acd03fe14580fe820703bc2b940fd820609a407e406b80d62b7a3efc11715011ebe09b80068f1301641b080768f070f841f847818f5e1e0406a80d30fbd1e063c0878301b21e22500c3cd1401297e52f812c8fab004457047cf809e038c3e6c02703711f2e1df834c8f5f1e043d080d70f5d1f261dc83da8c2f054c50745b58ab2166a230c461063a16d2090c0bf0072185c09047c78f8e1f543e582c30f9d1f1e3e387cd059e1f223e3c2c905b21f1a4b1c03d011d21a61dc809e8d27080c34940078c2627cc1e080068fd7015c02d88688f2f00f456c40f181e200b230bc6170bf6024a349c1ff03f6258a04dc057013519ae349866a8147016c1df80a28f2b0b7c16687ea89eb1e5427a87968ac3150c2b04a4b807a292c19d4b2187460e6458fc56d0ad6144a58ec0351637015c03c4b19809e037258bc0c101b915d61958574949329244fa485593e627d208fc9f1023d20ae41589f510a901860308082962b005400880f6962705442354b1180b6093a1a6c05b0699141e02c834c811b00f404644ff89fe0e4c2834b0f88be2842502c44d025507160168a4f038a0a1229cc53d0a72072450245878b0e16241d24b0d8022007c0dd4b0b8436079a584c35f07b52c1e2a18562960b03ac07fc0d701fd2c0e2c2826296030ea41ef4a4580760816102808e83bb0774522486b81fe21ac0df4a4d874614021ffc3ff1499042608c810905092a0e54185ec95ff04fc0ad8a4495fb15a426b4afb894a2a3232dc6090cb506860c681a09517058c5454af98072023a57bc01d010512860f883bf09412bd6275851895e7002403c468386c200dc34149e78916279a321c64303411a0e4fe84910d052bc602483af15c52bbe22583a495db0104248833e95d7016c1df809c8827104c1ab404786fe011a571c37b15c52b6e27181e486e704b456d812880c7018c19883730acd075e03181d694070f0c5014561851a158254bc18d001d0dd61b88ad4862b0cc454b41dd862a04b20ebc37515a9046e0eb81dc8217046c0858284852f0a5c1324ae986721cfa332c22104460a1224fc343068a127c5444405849e0d3c1dd84048cbf0194033828482cf05a40b3452f8cbe14ba32ec3e1080a0fc432e866495cf15542be8a1a95cb01441d68ae387f60d0a570c01f037129ee1988a7a8227010c0894adf80da0a121c2c38501392b7620583e893ff13ac04489fe95b70c5431d4ad99592023256bc03d14ed2b561e68358870f12944f342ad843206341c342ab85560ab413540cf831a07ac0cf80cf0bc52b4e25e84d895a30ec4106804b012d29ee2758a7a959f07ec0474abf807a2afa023c3ad008d2b1e56389f4959b0f040a980a095970c341944ac994860cf2563c6030bee023a562c0bf0266047a561c24f1583085c2598516957f19b404741a387d60ce40d180e0957b122c19e4a67875a299a55dc4eb14412aa61e08aa89557009c0db4a67895e299a520c1fb03a22aac34040e7849e29044fa40e181ce00540704ab983f6074455bca5914d6295255ac6030bee2ace0f7808e948f291c19d4ab1889e14fa2f8c1d10be12abe189863a955b07ec4fe8aab94d62962554c15301392a9e52c8aa58bea27cc347466d8cda17d2338c5fd0bea179c4f9867093ef00ec0c6809313ee27e2023c4a5008d2a8e33486030bee0242550c0bf0bbe2a7254fc4a506f6279a54ec5f501252a6e1b5834480a7014c25783489533162429f44a382da029a24ec4a309392a3e547833c952f0dc42b34a95871a2a4e1cd85009523014425283fb06911a3e1e1868e951f122c2804a8d89d6) (ReplayFast.packedGroup 6 0x13b42444a5f808a2b840414a0583a2281251ac14b15a1198e12182490cc527e600289f894130ee4346404380862822502c057055a2c6a123c2470486013c0dc426183de0982498c245049224c24e2c3ad1389272e1bd8a66938b129454d496b875a2bea498c143024d20b610d882c90c714ac431485b806e216a494c3ad094a13f2416c2191059221610584a714e11ec627c84b083e727bc0f9460f86ca183a3d3c7b1059e1e9a2aec55d0a7d21ae1d68a9080ef00c403b8a6b15f1216e02c835f0cae195432c863f0c8e0abc19e8b4300f2122c25981cd09ad20ce1bd84d88f930eb41bd8b2e828b030c0a246fd8de6066c37e45358a6a28d23cdc56f08791e46492813712311e3e175812c8603052412d83008f03264409b895a8d030ed458441c5838a071c142467b80c6271a338c63f01aa0cea1e7c3c5079d19ae2a7859c8ccf030c09f812c8cbb0dc4313465396d222ba2cfc59f025119161c083c708f62c02313c47d1655178601e808f0bf2190419e85f70cae17d432389f3149611443e445df93e6191c228426189ca09822d3c5d30fdd114622884b48abf2c44259838309b112d658887cb15d627d40e084b50cf62b52247c3110a311236124865284c300f413044878486091c0d9445193ea1434588444581da19721e7c36f07bd0e2632385f480cf019c0c7435986b226e41b088ac86b30d7c1b288a2865704dc4aa410f827e043a17cc85106c220320adc15b14710b9e0b2846a8557015c54142a98ad61452152c1391275043e061810e84d70dc456942618786095e10f82558ce2023a127c451025d090604785fd0bea179c4f98adb013d084e26f84dd090e12c208ac11507fa110a0f3c25b169507862bb826107fa157a0e9cb4910a501ee0e8807b159d062e153838881d30f3c29083590c4e03a20b7c30b05ce18ea074c3cf01d214841ac89ce81d30f3c074866706b219ac01e8a770bfa18844b5868312e5048622183f5082d03a61e78885024214241ac86450cce00f453b85f9055e17d4323804f0196080c045832b06c201640d7857500ee07340e9848b16aa062c53785df049e03a44354121815e0d640b788a5125e0f3c284835916e2019c02a801f00220074333803d14ee17e415785f504060d64045832b0aea292c52a80770916123c24683ed117207340e981cf04aa03e407d80d514c206e4120821305d20be41768127031211f412b895513960784223812082df199c01e83cf14ee17e415780af06b205bc0e68b51169e06be1b0868082df0d644428b5306b224bc0b78667079e080c5258575091a123c01e888506b20cac1f689b3042e29dc2fc82af0bea17f42f3820300b21a0403b88b903a6073c07d80d5048206bc42d825709c6079c15182ab0286263415482a504d50aae5a38a05088a17844e5425792aa216c1558388845f0bd40c441af82a2058c0ab895504ae272a0b7c667079e080c52583eb007a29dc44285f50c8e0f541ac8a5f16de029c0b7818f035e20cc49488311262169c1dd857d0a0e100c21e41af831e0f54053816f02e6055c0a88b6f0946199c1e7820314960fac2ba848b007a29dc2fc82af0bea0d64045832b138a016434080771172035c06a818b0f0208bc0d78254845f1e3c11787908f031e6c117878084ab06dc0dc82130486095442e8160938b253412b89b491732d6c03b4885815e0d64452466b8cce00f41ac80af14ee22142fe46538486038a23ccacf0bfa179c5ac43cf939a0d66329835f06ca1494294835916d622e21acc9c50ca60d7429285290a56278c1e7805d06b10d4e1a9866b08f10a8612a82a0938b194c1af80af13030d9444d46538a52194a4b7cb3f12d9194e33380af138a2d7c32989808f0707ec4b74653807a14242958653156617d42fc8647055e19043c18a8096bf2cfc5b249c596ca199c057852b117607bc2848193007a023c52585f50bf2191c157864116c20cf24c0c5251302271455688b88f070cf42a48783155a2d7a5b9c57d08812dc61b0864495b7002456d46678156199a585c2a716152dbe1e98163014d199e33388e296db143c26b46678156199a5b5cb3f113d2da623b88b496cf15bc2b5846c8af30a140de857909ad2bce088814904b60382333c52911d1125e24b866695bb15a422046459366189e59f89ce8be700dc313849103fa074432282e10be62bca03ec0bd00f903161fa80c48b23102c29f42bd8b220af2062c0c515b90936126819e8f071e0c4b74b658a5614944f14b638a56277a5b0c5490f062d7e59f89c68f070ed402c856700f2073c3c2452f87c214bc3c14b5d8b52164a5adc0d10bbd194e29588ba892f194c24b47858f0a12d433c866e8b1f01141c1858e96b306340f589f896af0e0c26f41138706044a0a2c14502592d560db81b904b6084a085c3830215041e08380c101ed07ce27181f314f92d261e78b4892d72d5c4b54885910a010424881fd09c62d525abc03703e2074424881a096ab179c31081a1046229f25a9c36113652d4629388ac969f149c4dc416b844605ac4f441bd83aa06f25a6c0c7025d063e25f818e9697030c0a28b18955700545554b498ada15bc034835a968f055c0954305848609141824ab184920914096445188a22ac2582c58b144d2bf612a81b48c8715b457e42e18082190a0fac1f505c1127e1bd849e855b))) (q (q (ReplayFast.packedGroup 6 0xfac07c8009033e092c06b80e312591376510894b12a60e841c78331122a02bc074835909e620644bb88431082222c47781e909ba2a6c28148198662254c4a58915015e0d640748a2101160e841c78aad03f6206c40c85750916140427e8a9b042128864ac8915142a254c4a580e909e60cc405783590326288451481ef11dd28a629288bc94430ed4431833112a6252c0578359007a0e7c1c78335066600841cb8a21103607bc2ba85ff091611d4329816314a22d145b7841113ca16a41108578944313cc0c988ef03d2129c54648ef92c615d4525841d0bea15240e7864714b50f6e19888e1073e0e5c1ed8a6911dd285619889c093df06340e8857a92b327444a9c38109020e3c1cb83de92970cbc4d6493f8d721c9c1698744926b0f4c043844b15911eae46d81f311951e9e3d382c305b21eaa388c4eb079214620aac1551699197e49d8477126918ce10c890289bb07fc4ca407f80fe13722a3c58505ee2a12286c7110b9e1c3a1cec28b01a6151c16f839c8383152c0e0850c85f70bec32e46199232003c463411b8cbe029a02fc40100be046c089413d8516290a09dc6330c3204f4007813a8d87036406a869e8d5f1abc35a819b0d851646166854301a628a4583456f85260bb419441c98ada0724142452d8a26072428c44e3875a12bc280449b89d6144a120c443087615dc2c841e584060864120800589c6001400081e513de179224cc4990a5a126a099c56f15b9003e007813311ef2c944aa487b94c22852007c00f026602e443d45f183f617c21b7c94b06c2254a1aac56f0ada0d52066c3c506de2c02007c1331652255400780b311ed003e0998b2912aa120401c80cb0116015c1c0800f0d7629dc2fa89f3140625741e48b3d07260e9c4a38ad5129e2884500821712b20f0404f400f965204cc4aa84810702022c065813516020e6c00781d1127e082c2538b22801f04cc02b8b2912aa00e4240838107522cf44ae8a030c0a0abc30183cf129e0cb40d78075128e0334531800f031a24fa594c133164b14ac4af4b23875214021a4ca9b04160d2254dc5970b32237a547c36508c62a3a53ec1d1006a18021a0c3a7068129061b18a4088c7015c1dc803706ca2cb21f2c3e508c6114a535c583047d29a61af863d0c820d3432c84750d01298e1bb8a6694b714943c28b428833106458d460180ae2c6c3008a028ce70e9c33949f983de27e4559460d8b2e14fa183c5bb060d0a46148854114b6183451f41078622298a07fc1070c1a03fa31ac44b08d10bf617e8a268533155431a4125824a28c207ac5550532099a078c0f501e1182e1788328880f03b41f080d7080e182c08049fb86c2159a4c7c3c714d11fee54888050ff5250e1bc84a509b119ce1bb83448a7719cc52c441d806214ec0474343883a0d0a29dca6b035d010e12182490085119e3128a7c83e708640f9866881e7119c18e80f304c614ec20b492588c6298a2d8c5170b61234e199832f0801230e2c988de86a707bc1a946bd844e238c1b288d4892323a446a849111951aee49b8b2312b516060f889a883fb2a6c47481fd11951416476813312750d4e0f588ca86930e3c1d0850486130eb41a443078b02116c1848352847f0c1c11f402d8d761af401647bf8f7227ea3dec5cd0b761ef23dcc38d072211ba3dbc995131e11dc4c647b58b821efa3c8c7b50f6e16dc3dc4135826a24944a1813311a513864aa898d026e238a12bc3c309c2095a26dc5690ada136a26fc4a709bd04d63c888c3026a231a3c8c1390f211436286878495df12044c64ac989e20e92505c20d036d24f65198b028fb300dc5648a5881cf016c1df80e68f2f04245b943db877218f432089f30c8e196457587cb08b20f6a32ec1a90529177e04383d5141512e64b082a7127905360a687d8862b09f413781de834300d40d042e7881e0f2c088847d018a0dc418a865d071611041fe84b90afa14fc035844b05cd11c623887970bee177c577465b95d6196c3404aef8cae1a02537c43d1437083c04a8ae701c127c656289f10c2d056e23e844d02b527ee1e383de8bbf177c2fa49e987220cbc577849e938b0e4c4e2485f844627a23ecc3b1041e2ca214ac29514350b760d48ae685a30b7416887d88fbb0b1416d82d50fb915ee196805906c62c92255c03503a227ea033c1d500cd04562bd811483c312ac0f0418f83aa063a0eec0c303b9041e2a68a6e80bf017c08347ff90c6217a0d1c0410345169e2d387fe965f17d4046461b8c0617dc56741a18cd2186c0d043f787ee12a225ac9f30c8e12d2595c459131d039e28c8513042e12cc0734b1d8916073413545e186be17824f3c03503a201e20d0ca0503a207ac1ae89e7034129560e88b1c938b13c424f483394aa12cc0e688328c7318e400889c4961308342804afb94660892570c4bd14f6144c5198a6288330d8420c4adb873613f256ac3610bf52a0e0288a8295a70de459e478386de2cf212bc1f704ad15ce101878281470e441c680a30ae61f2a54dc1fb040625ea402c5d910092a462df85c70b721fda402c5d310091f4e2df85c70fa52a0e1bb83fb14d922e601988b88483080c10c8240950303a405d46278222189a538c031012529be14580d704a5200e0ff81fb12c11fd63fa8a6f0fe2171c4014a6f8b8a17743fc47f58bb2175c2df87f489db) (ReplayFast.packedGroup 6 0x8d619783310646261210dc07f036e1b8c2e986ec815b01fc05686e304661b720e0c58b0cd502b603f81b7015a086c38382350382143211ac1b70b8e1c4c2b583a1072e2a6c13b82290a2e1764264870e843702b403f81b707420cbc1cb8235052a11c42b48a9b0a32086c4274295865e00841cb856b052a2a6c0538219104d0a561d0832f072e15ac14a8a9b0a2e09e434f8700852b0c74114423580fe06dc1978021072e0bdc0e08609014e08d414a877b0bb6170c3b584610efd0a560db85d50b9e16f4230877c846b06dc3a287430b6e17343a384610e7902b603f81b7015a07e620c81c187420e3c26784fc824b086448040ad836e01fc09281c1015a121c31d40ad824a06dc03f81c1071e00640fc80ad02da025a056c1b7046a06dc19782950e0e14ac10c898d015a23f214ac1b70bba14ac1198aef0e1507e614a839f065e00841cb8029025e029c0fc823511fa250410c87050d96047404a86b2846b0c8c16241f9865e07e411e82350e4e0b5438a423d83d625820fcc32f0de21bd411a821911f90706197821103f209f437b85d90dfd049603f84f3036e0e841c78335065e0cc40c984a703aa08f418b812516461c4427e865d09821f7c0e04125894e076415281d503b60e7c0108397005202ec05381250b3e28c2152c3a1071e00ac00c820d16762c140dd423d83b2129c03f81b7071e00ac00c84a1047a083404b81bb0ab6051c132423d894207640ea81db094e064c27983a1071e0e5c280865d098a206438b873f0382126426484cb0cee1d0c58085eb02fa0a9411e48198742129c1c785010cba0e7c00c839700522064097881b0a2e13242658b0102fa060c06e81350bb21b1240dc32f0fbd20661d081d5065e0e5c34f85170fbf0c8c358c5231311070638b87070e7e07043a0469f866a0e5c19884c109962bd44f58b00898b0cbc01083970e0202ec05381610946211c19182a48943129c1d0838f09f9121e05a831485ef0e841c783970a2e131427e407f890e01fc0db83a1071e13f42678209830e180203fc487053606dc104832905ee0bc417a827d07420e3c19780190a02129c26884c509422a6c13c88370cc620bc0ef81eb00fe1ac2250c32f0ad620e40f584a084fb0e841c784cf0a01082614d81b7066a00841cb8331050209dc13e830d06220c3c54d80a715ea130434f84f90fbe08240ed881909a62ccc05d481990ce13523efc27705022a6c0db829b04fa0c4434f81df016a084234fc3a1071e140425384cf09420cbc0ef80b503f1121e24386ef036e171434f470190c62132243c7df0e020cbc00c856b06220ca454d82f5090e20dc401c1eb0db51f7e38081b704de0a7c37585bf0bae1bbc373847d16051c060db86ed0ba21a7e0c386e68bab173c2ea87688cbf00841cb865b82e6029a138c271141916c60e185b08c9b15ac2c288de8c67035c48f41f99006233c0fc88c88c13086c319450d8a1a1c1a0d9c4cf036514160db8a2715ce14122fdc5fb065e182444946018c021da42e5876a8c130cbc19889a306c62662300c5d10bae1dea2fdc74b0ba21d3a282c58508e1137638e85c90e49128638085bf0dfd11c623885c70bb21df2238c7470b7e1d0a20cc4190e8a172c3a144198bb2174c3bd43db8bb21da21a4c1ef157d0ba61df81e4858b0254152c7270d7224fc166865d0e2d0a8e5748738846b08d437b82cb0e2d08d616282c30de508261d0838f094e2c220dbc2a301560cc44a9894b046a08240db8914854708d4476420986b202d4472835f11c106de04c82351296254c1d0838f072e0cc415281b70412208c41288e1017623cc1ed82a3119a0104294833d067623c424583eb0bf6039c27e86550b0a1a0446f84750a9e1f7a151c331046a082447082a511e602644a980bb104a208c0db81db054614a447842a387420e3c0158019072e129c1a481b901ce289427e4209929606dc15280b504120a8c174897f006e0e841c7820d151d0ba645e8adf11150a8e05a81b7054614a445d42a3854608244a581b7054a0e841cb803705d22c6c2f685290bf6278a174c03708c60cec19e854900b60ee40e785290f0a2d0c32686090bc90a8e10481b7054a0cc44b889c915be14a44e34209942a08244a58041016a0a9450288bc8413252c05a83a1072e17ec2f689fd116906de15282351296254c1d08397066226e447289d7016a22b401b81b712ee074420c41b79296254c11a88e5016a22b401b833113722b7c4ea86690c06181431f82af067a2c6c24581cd12a608d4472833113720e7c0158019005206dc04a820909422654151812d12ad0a9604c894b12a60a94038803714fa02ec30081cd0a4a25dc174852113a90ba60158019094e282a152c23512a6149445680b511c908d64ac8819142a13744a58019005211c440d813107d6037c11a82a5132908d640c80291296137450a84710262006440d83eb01be022c04c895301760d7c11a82e90a0a2472174c94b073e00a40948b4102a2197c32d423582620e7c014800f0272036406a812d132a1a7c35182e505d20204350869b046a1a6240dc35f007a0cec525863d045a2152238c35f08e2023240cc08b09ba02644a98a168d631a6c35880d30de513764a5803d12a600640148331144213744b88909159e07ec05785fd0bf20d644518621055e292c0e8807b13ce)) (q (ReplayFast.packedGroup 6 0x4ee0db80eb0b9a089c0cd873d02ea089c0cd81b701d6173439e817d00520e7c09782270d9a1c9c2c186b9127e04ea076c18702f61b02075c103044e1d0c3be831101d60a4c2b783290dfe06c417786c500520e7c172812d0e6205cc36a8353023a096c30c40eb8e42089c3a180eb05be05c2075c2270e861c8407580ed0d4e04f4069817182f61b12076c22703021d0a075c2270e86040c3be8311073e00a4314863101d61a9c0b881790daa04a43628a6b057e1cc2075c1030efa0cc417b80eb01da1b54079876085ef089c3a1872102f60e743624103844e06dc2d182f702060bec2db81870e8504ee11f811d02750bee0db82f70b46040c11381870e890a061d0839f05020c2c46142f78b4606dc17b831b08520c8c17d83670e4601fc20f8433086e1d8c3a786a906720a2c3b884cf09861bb41a5877685f710a412182fa86cf16e40db434b80e60d2c20343238b721d6a18dc5b90b8a1daa186c74b08521d2217dc56907420e7c00c8029086e155446f859305ca05fc06f829885ef089c0db85b90e8908d63ad83390ee1089e1908227046908f650e8732846b10640db4227844e08f4113807f036e1dc411a84330e9e0ce4214875a85bb1d443b983390eb9089e2e981b681eb0ce43b34089871e04c414a83a1072e0a642b482430aaa237c044800f01ea01fc1978021066210dc21984810b1e238c16e80d50e920d9411342dd865e0cc435e86a281b31c7406c875485ab1b0c38d80d30d490b160dd85c50e8d0b062e8873c846b174c11a429581ea012c14c428783321002129c25314c906ee2ee85c70ed906ce0158019036606ea13ec5dd07b5094e129876d0b861da2129c5db0b921df211ec4cf04761bb211ac5dd0ed5086e2ee81b680ff01fc0db832f0a4e26a2104c55311a503960db8019005203740728185086218020fcc6fb0bae1bfa0e1c30d091d06fe1c0898e83630e3c00c81be81ff03ac07f4199803200a406e842b01c9040e08181990eda16dc3b541998b8217343bf41038ef61df42dd876880ff0e841c7810309fa06c40cc84cd00fe07340db8397166607040c385fa8363040c0cc819b841206da081c19b020606c20dfc17b012d06c60cc807f036e08dc37f85d7030e1bea081c3a1071e066c280807f039a06c40cc801900420a7c266823704621bc456581810106040a0cdc19900fe07340db83a1066a0cbc1cb833109f20bd4138819b053e1a54565865f0a32130430484d90e2610cc2e2870a8337066417a827100fe073427c84f3036e0cd41cb833109ae06fc2608af5061a2b2c2b78287053a086c0cd87730b7e1dba0cdc32f0666066c2a584990cee19442f5868904a6032c0e181f90ab2100210dc7210b7e1c920fcc7590b7e1d720e1c0d70ac61a9a0dfc07f039a13e40cc82f5066a0cc4188858513ca15bc19480ad053a2a1411880190052038c197870d0e061a74384819b0c6506660e1807f039a06dc1978199037e07e4238856b083208c42918a9b09f21c1c5b6884e83f315a40cc81bf0416070c03f832f04621c1c0fc8a9b020609dc13c82c10e0107e60e18199037e082c03f81cd036e0e841c7832f00320084198874509fa17440fc84cd0e7a086c21b89650106074444841bf838601fc11b86f68333070c03f81cd065e066437b81b103da08f20d8c02b00322a1a0ccc2350422066413e83a1071e06c427e419984fa070c03f84f3036e0cd419884f90e7e08c4291852b03321c1c0c984990cde19d433c864f037e1d044f284710e8e131c2e287370e7a0d9c21b80730d4109f603f81cd015a084411ac1c300fe06dc1d0838f065e0cc410682310e0e025435c81990e2e08d427e874503f20b7c10d8984846b0e7c197802909f2146c1b9873f0e4e066c25c4199836e2b9c2828418832f1bf40cb81990e3d086e3a281b70832130c2e887410e7a0d2c20f873a83f31cdc2668418838708ec03f4103865e040c54d880903a220e20e0c0190042202a081c80703a220da056c02b0032129c0dc407f836e0cbc1cb80ad03f20a5403f85690a9e070c0818429083610b458087011536237c0e0858509ba086c2ee86e684370cbc1cb84c90936086c3584103838615a411a81030dca134c26487490eae17741a58755083e1d4a0e1c54f0ad2090c54d88df0b0a070c2e386ee83870b7413e41038ad215f42a7832f072e040c264827d03860b1446f858509361f7a162c3231089070e0e1832f1536082c13b870103be0b060588224846b0cbc198884b153608d210dc2c1058608d4394872f06961caa081c569003200a436f85dd0dce10dc34c80e301ae0c8c1978923105e2a6a03fc29503f202b427981b707420e3c19a8331043601fc4f2831b0a02135c26a8b0305f6176422a876f0eea1c842ee84830a961da424a89eb08be19bc36a87610b42109c081875880ff01fc152c471036d086e03f81b708e207e4056832f066615ac18d85851606086c24e429583f201fc0db83a1071e0cbc19986e3052a09f437b84710ad6161428084a7093a07ac41b429580fe1b8c0db832f072e0cc414a84710e8e134c26485c50e6e126c3a0873d0a16107c4cf834b0e750a5603f81f90dc60bec38b84f90e7e152c05684f3066a0cbc198856b13ca0c6c2c287411606120c24a86510d122c1c3a1854f11be086e322870083f301fc0db81f90435) (ReplayFast.packedGroup 6 0x7a40e6833104da09e44318851101a077c106841d1039010e010802d07420e3c268850103d202041ae83eb058a292c136827910c6207410681de805b00840218383004210bc1628863066221442b58585050202b401683350666156450e880d011210b455681d101d6207437086df0d321bac04a828b0b221aba021c021008610e4072c435036e060413e4089843613e4431880d03a2200a021c56b0b0a0a0400c802901c6010c044821b09f2218c41881eb0df21bcc06b869a8113022429581b68113010c2b58585050203ac014801901c601cc35782d5125d01ce17f817d02f60b940d640438ad6161414080ad036e14ac4b9402d90c620ea010c1c101de153c2b4804311be162c01080e5086e00a4198802d04120064077842901be11f4160818702ea0e7c096835907420e5c16e82db0986144c19884cf0986107c2be842906b206ec1338089094e03b408086ab0dde147403988b283770b5407686ab0dde1d943a387790eba1c94147834a81db16942e3891b0d9a047439340e5873e00a4077854f0ad2010c46f858b066200b40108209025a0d641d0832f00320e5c11482c1036606ec0c0817303f2106c06f8a2f01da0b54115872d01ca1db436984c30b4a0474439851306dd08ae1ec892e81db2974076845b0d9108a61cf839708de034e0b981b2804303bc00c8021022e020c1d083970992144c05a854f0ad2010c46f838f099e076c0db89d30a02165c108404381de00b41988287041202bc021811704f209dc12183a1003200841cb80830992144c115882d0d3a1acc381886301a620c20e0c0ef00be153c01683a1072e0cc4326827704f20a1c11480af03821324516420981de017c2a7802d00320084198817b02ee05f40db8209099e020c0d982870c9908260be816d02f6017c0db80ef0a9e00b41cf83970366193413b8b0308d6106c151405f844e0e7c014817b02e604a40c3818101de15a40168335065e0ccc01083970662036408186c70ed61b5c18882090486155450e8733023a08d420d805f0ec611ac22c82c0846b0364363838f003200a406f82950c31082636380ef066a0064199802901ba1c8c10482350eb628745158732854703942ee82a2846b03bc016854f0aa208d2160c2c106be0d9444e42c1858226d216ec02d0546171c16e42db8d72171c36440ef81de06dc238818704fd0afe36486c50b861ae2146c03d158d09fe16d82bf0ef907e60fc876d04fe1b620fcc1f90da6115c36841f988b611743af40ef83f203bc18642878c1e0be20fcc0ef05a10406080836106be22a2080c89f06ca26da077c1010ad60e841c7832f0666161414081f901de15642da859d05f61002077c1b701de04042ec830a83f303bc19081ad84fa06da077c56b0b0a0a04080802d035a03bc38f871706721c6c14381f9036d0a1e2ac856b0b0a0a0419783330a8e0a1a140c33506660bda0fcc5d70e3906b608083a1071e0e5c1858743058a0c4413681ad036d03be2c28101005a03bc16282a3036e175c0728b0f030a10fa077c28d0a8614dc13b826d020200b41d0838f072e06dc07781ad86520bd40c3850107be149c3ff419b88fa09f2080c1ad020217640db410183f200b40d6819b043615ac2c282810aae1c5c2a1828d036e03be13b8585065e0ccc13e826313d6117c22a86cd0e7603bc2b1862d0d0e1a2c39c85a10bd21024200842b06c2032c08086a083f3066c10d818703f206da0d6c19b043606dc0d68743030e07e20d6c557066a0cbc11d82390dd606b437f41f98a56149c1c7839707be1ffc27c84a703f207ac41d430d830e089a168c601036d066e0cd82268437155c326402d805a1cdc186821b0e9500b6186874b071e00ac00c8021072e00a418782d1062206dc1ef831b048a09b439483290a5605cc0bd8931106a1b3c08e802c85a31d4418682d10e950c6e32681b70a9e175c3a6430d861a0c3e06c874e861b0c6c3a68475086e06dc214830d06461d442e3830e864706dc351854f071e0064326824304ee123438c8b030a56035c0df8830863706dc2ec830f830e1cda185c7590e9a0ce43b741ad835a1ec217dca2303310bde12182f38ab614fa177c5690f350b962c2866a84fb09f439e85d70e8506ce0d981bb0e790b7e00c80290d7e037c09a42db8b8a16fc3b442d18b8a06da162c5590c990b061b088a6857f16fc2eb876c85030cd419982430ab9089e11380d90e89040e06c81030efd09fe22c8764836711d416241b1806e1e220cec1ed1615065e188860a82f30a2c51f417185b60b4209ec5c7100903f601e833c81eb0f2458040678442019a06cc59501b1033e30f80ce81d7065c37486df033a1b6a072c0f50ea9036611381b701b20b040be80d9044e03ac21487390a8a107c39d807f03061ae439c83e1003200a419886a101be035449583f10cc210cc308873706c203f206cc18701d6040c1cf8333072e0cc406c827f04ee0c44187830b05020c943b687350db211bc2aa84170e4a1d941678b2a81b303ac14f832901b206c40db813d07420e3c281839f005207f40d9825b05ca0bbc09680e4827b174437d40e587420e3c28181b70ba21bec36084f70d7503661c78397147603ac14f832905e615bc0728209036e174436080d90a5624ba09dc15f082103ae0db80eb0b9a040c113819b0e8e1cf409d847d056d)))) (q (q (ReplayFast.packedGroup 6 0x26a2026c041016a0d7402681a6808301041b1835f035a01041b18529016a02f203ec5ad0a31010602080ab02010106294807d00822a7c5b240418a4a010403e80b501e101f60a3807d153e06844bd414780fa1424020c041155e259a020c1470092016c1968040817b2a7c458404b896e13bc244404180960102014c0b50a5202f40148a9f12b500a605e8029017e0534458803313de2ce44bd414d953e02f2014c02910ea24dc0a680ab11e905361d780290342248429284af041a2a3449c40bd816a02f44498529017a26a405e8029124e00cc4a380bf13de259c56f8194817b14a405e819307ae01f40a680e9009224420a6c0bd00fa02ac0a6852515be244a0a6c193009102f6592807d017a051c0a680ab11f1053605f803713dd02f60a380bd0a5625fa05ec0bf00b20cb4025868108c600dc02c832d15b20cf454b80bc828f00a4295893a817b180c324845080ff016c03f407d816a01e629588b4809300dc231866915b20cf43028549055e192c0168b1a80831a0401b846302f100a605a80290a520d7c1b1814d06ba0e1c0d340298092051c0cc8b2703d202f456f802900fa032c0d98811101e221c3348183031a0104301860509ce13a403c863f0c96124c19d852f0f9506ce0cc80bd15be00a403e850903661a0401b84630a562b6419e84b50bda27f44bf41b38092051c5938111038106662948b62829b2bc444a402980fa14a40cc81b300522b8c0d64029817a14a40a685ed15be0664571802912cd0536024814d09d602644f9864713ea2c4410b81250966129418489290a2a161454241b38a52066457189a880fb06ec0558529017a051c024891110de06cc56f8b27006e17bc47c81e90c3a18fc0e8818d15b215ec0cf83eb00f9070632b863f15b2216c1f58a1a837702ac578852b120906de04b859c836724444378adf005223e2087cb13021d069e1af83631125025e1e88096817b02d40d981a7017a22c20d9c1a70a3e02d445941ad816a224a0d3c5290a4a069c4ee40bd8092051c05583b115a2069c5718525065a225c4388889031a19a41af804100b6044430186050bc618fc05e8a46834f2a7c29281110092051c5938ad10156069c29581ad0052260a0d6c363076a17bc2f682af0c7e191c32c8ad90a0e1a041f5840308ea29ba0d3c05912d2240c1568028812f112c2788096833703a44d4419987620ebc4d441958a4a26aa0c1c66903d60864233860283030f445908a5682f32b6419e8029096a17b20a5c01515ed04761e880d30239048e25b84ec823f14ac46b411d87a22c7c5038096820714ac4d641018a562452078c525116503be29288ea81db14ac4f04019803224d2075c0190389039600c80f081c700642ef40d9803227fa06ac019149d034e00c8586815b00640d3409780320e9204ac37d14cd02261058368810317dc31289f880ff047c554400b84320a9c2238153159a180c30a86250016048a03cc35f00820b8419e82311491002e00581e280e724f424d405f8ada0aa2025c0350cae195432c863f055e0cf419d8079032a22e2021c311160500b60e78a5a805712dc24d402986c612aa010c0a501ed006603f8021044e03640158019004200a43bd842d00420e3c1cb83df00bd00a62b8802900570064214842701dd00660c38019005300841684019804200ac06c875b073e0cd419980290d2a06040bd817300321aa436381290dae035448c8577023a08f2015c0210205006600c802914a500864a9802d008602040bd8043005a0084015842104fe06da015c043005a00ac03981f8805700ac0258043073e00b41cb84690a522762015c043073e00b41cb8469005602ac05a838f0032025c010835d041a01cc0fc88af12f22abc487404b80860e7c016839708d200ac05580b5071e006404b802106ba012c106807303f2229c4868aaf12e902060d981b68097273401580b5114a00ac1c7802106ba17cc298804b12e500ae021802d004206dc01581810872094a015c1b7008600b4010839f005600641cb802900e611bc094818904fe134c266842d0842037c0fc8a2f037225e435780eb05ea04d2039c0d3036d010e0108433004200b4021817d005210d400c842701be28bc152404382fa008421a802d030e010c040858b084e1afc35a86b90d2e153403981790c561a2421986c5057e1582040c021084e0b54021858b0afe061c0168433036e022404081750129020604087430e2e1c9c3508541059a08fc53981788103020414480ad0b861c9414886aa815b1c84398854d04a229cc11f40958daa1b342e186d88087008400c8029008610d406e8427012a0b544318830812b00a400c80dd0d7e1ad434b886301ae20c2021c187005a010c15240898eba1d642e18738808715a42a788de805b0084021802d0a620e0c1c780191502052c04b408180e61ad4163871480e70b5c16186b6808700b42c280430a9e166a021c021070600b407480bb012a0acc010802d036e15ac2c2828104fa038c213818303320b54293852b126500b601083a1071e00b4265808109a2134c2808043011203942b581b70b0a2a6c1408073015a09bc14d819b1605038e36285d90d7102b62b580ed041a0754014801901c60e7c05d80ad0b3e0b7a076c3a1072e077c18a85b0815b0e7c014819303aa167c0b081350d5a1a5c07f86b48113) (q (ReplayFast.packedGroup 6 0x172c3fc403586421f743e34009801200ac01a89b280130024015803512d9002601a80fb0056226c03c8035001200ac483807b13320e1c1ae8aae80f70d94557407981560022034c3170c460ae202cc1650b5a11b201dc06d008100d602c8035001202141d88a7b079a13ac55d84bd0076071c0204059801202141d88a7b006a01a401dc3cd097a126c1ad858d07c900d600483cd09d602141d88a7b089a2b82009c31d160500260098009020d004e07d8b3f0175002607d8009110e0024015896d119600c400988f9157618e410b896714120d9430186050bee0abc52c82371635004e004802b12dd002607d80790026002401a8abb042e186c5044035801200ec009800906ca00d455c403b967e18e4480403580aa0dd2009c00901f621b401a80131182015c55d8639042e235443483650c06181431f82af067a2c7458d4013967e002607d802b00b2041401d889b03a22b3c0fd85fd0bea17e43108641002626641b2833b00f62adc1f580f9001201540cf824b01ae24ac070813107aa128c0a4813f042e044a009c105005601640e983d5010e218c0788013137503c60fd803b01e211dc4e040f1876e0eb443184eb0bfe0d7449484a501e21f2202cc86301f600ac27588db159e17d42fc89f30c260abc44d890710a60ee452a8a0f06ba0d940a8899912522b940098059125626ec562894e822b11f408f41139316062c4a74107805626ca082c02b11b503f647f8985128a002c4cd40fb83ae00ac4d9802b0a562702068c04f04b605240828b168197082c57e40bd89f6034c5134077870603f203ac58f02260a5a02cc4a5075a1f241bd8345002a005c09185591512162c127400380fe001c0018a9c80a70f5428b8221017a1992023c399020e146201fc66d156500b608a853e805700a401588e315be25cc055890b016a229402d802903420ab44fe89a2805700a4015802d121600a41a4886b134500b6014802b010e0f5405788a500b200a442e8859019613ac279850903de00b44b98191007e268c1b08963083a1f6452585f50bf2073c2a48647055e1e140d88567069e0eec222403f875a24a402980d307fd00b6018805900522ab44d183ad00a212941a2835d0be100ae014803f125e01dc4d18047114a00ac485802d12e6051c080898c805b0efc02c8039065a07442f282ad00ea1812015c02900ee268c2758929075a038c4e58973010e0f540698047114a01644b581e9125e217442c803f0116063410882ff05d61664068844f005a00ac29f40d1807200a41968955001e2a8203bc029007e01dc1a4890a80ef00fc014892f007213cc284832d015e229402c8361155a07bc559841d0fb2292c03b85f50bf2073c1f683ef01f6034432387850bc610142428496821b01740ed804500ce042a067c50f0cca15f426a403f805200fc4718adf12e602d445280cf0342268a067c02915be25cc05a810d114901d60678074821b0d8455740a9825e05b4096403f89d600a449788e312162b7c4b98a9f007e268c05488a506c227f40e885ef0c3a18fc55e803f076214040f4820f031a09344c640498b0a2494232804905ca2a1421e404985fe08ba020cafb0a2d00b606c826302d2217c00e8126805300a402080311566012401684ad0052010402c8363076a04320a3c4eb0416138a086c5f50bf2191c15788330acd040e1058a8c805b00b408140eb81d6046a016c041005201240c981ef005901060208078812b096c0a48b18808314a40cd8041012a0124014814d028e096c0864147828e1e020a6c14d00b6010404a8029076a24dc01c8ab50bc90436256837f03b6043452f419b80522a8c0a6c14d0081025604a8048820304e455140418082040a07ec1db09be064425384db008a082c442808914c22aac526825d0b2e020c29f842508620fa2020c02906be01042f0822d13ea180c31f80fd0916066a020c3d7008201242538101033700a42f0835f0092076c11689f50c0a192c2af4101815e04020cac5a901cd060e23e85a9151505e600a87cc823b0c7442f4013894a0eb41bd8345002e004c3e483f909d6048c08e8928823f042412040ef94f2145a05ec1610182019407b4049809200a6295802911d9012607780bd009207bc295888b005b258c2fc82af0bea191c1af8a4b0aea1524294802d035d03be05e852b148222d205ec1ef009202f42f0852b015e23ea05ec1fb0a5617840578914809302f40778479009226ac05e80ef08f202f40778049023e011c56785f513e605e40578669122d05e605781f31225047e52088b281df0124292897c817b012401480ee8093012405e811f02f202bc480417992ce2904449411f809214a408f814d808e02bc488411f809202f4294886306f6053452088b11026047c437414d86f625ec41e88f9023f13ac3e483ad094a24a404383d501e102f60248029017a047a078c0d3068a03c454440bd8a5202f2078c017024502f6431837b005202f427587c9075a129449483f907e60d1400b81231182208454c80e2817b00a4474404981e2012402d8099076a02f44b38acf0bea27cc092809e817b02f402383b503ca25ea0a3c3fb0d0903c6024802911aa232c02381f311d102f63368ace809b2a24120404987ae00a404c80ba8083066c4884029816a013429480290082064c0a080ab15a224444588b390092) (ReplayFast.packedGroup 6 0x7e400484a70026002c27583d50386064458f8067041602240c6819f05e20a140b08b0d019204240e74013801602bc010800b07aa01cc00481a70056272c2538025006214d410489c1008e014c2c28b03062e004c513811d0faa007458684cb09f6038c229812702fa1fbc2ec87fc80a7069c015800b03f213ac1ea8b1f004200240438191094e2bd43fa8223014a05f431d805309f6038c069845302da049c06381bc80a70024005802107aa2bd4111863b15be069c01587f502fa02940e284a7149a05c4095852b09c100c6010800b07aa01cc00481a70056272c56f84a70416165c0188b03056e0474180801d14c22c3415884cb05fa08240c588db001e24aa018c009094e06440d3802b03f2082c00583d5033e008403984eb163e019c57a8223094e042401881d9037a0584032840d03d500c6084820b01962aac53081c902c2073a012c02100160f540398009034e00ac04389cb15be153c2638025038a0b942ce820901a6270427d87d70b8e1f42012c02100160f5403984c9034e00ac0fc84eb163e00240338191094e01dc105819f01960e445558a61004a0a1406b885e804b10341f4843102ba03da010c009001600841ea84eb034e00ac0fc8b1f004a017408e810c804b0024005808900420c5c27584a709fa0e441b481a7005607e44e58adf041227040128031008e04f40ba817d084e10d409580530352038408f898a80a70f545b680a7003a004406f81350299011e0fd89b2806300240448369034e00ac26f8169035205f4091898a804b27042be8209062e0f5458f8067010e00940d281ab09a6132428b8a33019e04240aa80e500a6078a012c3d5163e019c2be81610aee0c5c0c880250866131c21084390312014c06d824f029d00961ea8b1f00ce05840c884d90a1e029c08d801d00221f542d580690496099429f811107ea037c0be85a70f6e06bc0d981fb006225342e881f48043069c015802100f22702010c00b07aa126c26384c915ea088c2758009094e13f41c883690112069c01581f9163e272c086822307aa2c7c03381910afa15dc1428065004a032420683e908620082012c3d5163e0a140328087032614fc2c980ad013a05e40b38129027e05f40bb8401041203fc4c5400b80aa13ac00583d1004a070c0048adf0056069c0fc84a70342011c194829b05260a743ea858f0175011e27583d1163e070c0c884a700ee082c044819f0722011c0da8b0d037a1054064815f08d6061407b400b801207540ed800b0706137a04ec2bd028d020e1e981f280f700540e04077894e040a03ac44b030501862788104808f0a4c0cb404585de0902005c0250012129c022806115be00ac0d38595038a26640b7832109d60a7c34a8acb008e145426380bb022e297c0a5817b049604b4005898b12c617f431b82e3015614ac03d406189d6082c2cb8a9514220682022c0250012129c56f802b034e07e4275808906d213f41c681c3163e15bc33e82710faa02ec022810a804b009402ac9cb0011002e0e2800b11a1009600484a703aa076c5ab8009094e13ac01581a703f2075403b802505ca13f41c88adf03b6190c02283830afa045c02a85ad00c101562be857707060c5c0e281db008a064408b8a5f0296018414c80a90b5603f429f83f501be04c44c5800b12c617d44dd894f000e241a012c0090056069c0fc81d500ee076c25380f10a9e0e0c0f6802500aa13ec0db405581e2002401581a703f2075403b854f0b3a162c2c484a703b6190c0228adf070607b42be84d909f6009406983b30a220e0c0e281170106052c030805501520c7c07e8151131601d4005c8dd001622fa03ac9630bea27cc04e8906804b076c022801b004a01d40dc40f18012129c27584fd071a0e442968af5093603c410b8a3d0626131c0cd85930012129c27584fd071a075401581a700122b7c0fc8077038a129c0ed8643008a06442758577022e14fc52f814b053201a41fa80df026203f40e288db12c6044e08985f483370f441c887b9083e066a0eac00915be02ea020c1d509920102039c4eb00e508264d989811331036e0bc80db0531074e5b7850f03a507ee23b89ba83f3218c42841f382c629fa0f6c04510f507ae06480f683c7053c4c581350f521ecc16487ac83a711f4545411f826a047a0e7c40d01ed002e00588c48377071c0bc81ba838f05e458c41c583da07bc46841c187ce06b20ddc127026906ce46e847711b106be329889882d305a409e41ad81ca105a0d3c4eb0012129c1e684bd167e01040ea826a8343070c078419f89d62c7c27f85990c19066e06b85ad08e5063614d80ca82d317440b4415782ae04a2035c06b08260a120c5c7ad04721e4a0b8c7d30f3105b60ab8b47024e113c2c4824905e605e2091c1230f2a1f6c16987e482d3175c2ee87f6829b053411982310f1905363c5823b0f39051e18b8623142504f609e88010bb21fca09ec5d30ba2172c3f840ff827a03fc16c823b0f8903fe3c387c301fe1fb209ec7e50fce1f0418387e282471ecc3d482cf0f45047e3d3879f0f4a0b243d041078f221ef43da87ba820b112c5ae40fb87fa0382034c0d7163e093c15a806881e314b41128518810b02144c640d7863a0c6428c40ab932a23b409b895e810b14ac4ca407b8656238a01ac0350f8e05c43f082cb0fd101e654887fb027a))) (q (q (ReplayFast.packedGroup 6 0x146402184b3097e12dc1a8807d0962100c0608b15087603741f581f105da2bb427a80a110ed009e01e838109022cf41c98395022205241e4804f04b62bcc04a83eb004e015456b85f90c820cfc2458041038d02ae57589f502a2085c0c4818f00f9028e1c08481167a0e4c1c881110792030c1588049028a00ee01d82b70a59025e04c82191055022606d89a88107003404180ab0159020e006834901050036029800d0c8a014c05b88d500a6025c00640618322031457f8a130a620784030853e807f013c05c8a0109020e5403481bf01ae0e4c0c08191070203141e48111029201e40688af30a7e06f42d4863503421efc289851908360a8429c400d801a014c24080b707020354474400d80a6003401f4049827e2c4a01dc38102660a142be81210c5d003604c8053016e003424080b9007602fa006c053070212041e483df07260e440118089017202dc4368057103e012400640898112014c24080b7014502fe43688cb0d06236a051c09900761eaa044c02300a6044404a801d03ce02e405b8ac30fd6003647388c707820032024cb1f0092199c18b852c80a7002405e800900a501fe03f84d88047008c019c009090200ca003c89d000e21e2019c38101a9008e01189a9017e022407380a3004602a40198a0114ee17d4077899881570ba405540f182a20e12073c0a301ce043c01180a881cf008c46a40bf8046249a051c0a30112008c07a40a3804602a401fc0b711a900de0f78a588047028c0448023016e02fc01b8099020600fc4de40bf804623a2051c0bd0047028c0118a0105d2149c4e040a381f6008c04bc47f016e02241c081bf14020f4401b88db103e0d840778097017e028c31e80f903220cec1f58044817f0f441b081b101e217b2011c0230a4e24ea03fc4b313f5008e029807f004602641748103137501fe0118053016e239a011c3c103ca022402980b7079200dc04c848107022cf41c883930206236c1b080e715aa17b431e81b1067603e41f5843b00460adc079812f118e0d841df8037017e185c0a9807f0c0619c4155400d888e0032044c1051126022408288b08113041407f810d0226022444d803d14ee17d4077c38101dd042e0df839102162cba089c10d020a03fc1a48031113902261a48088821f0eac0df410d820e02dc082886c821711ec1e4834d06ba03ba083c105010103be23d83c9131e0e441c980ee820b02e400940ef80b60efc4f9864715d627d40a8821701dd03fe07f81d71162280401888ae8207120401d40ff81fe075c05b886c81ff075c04040fd966200441bc80c9078a0d5c06640fb8a4e02ba029c52700a503de1d38ad281eb02644d382030782049429d40f1869a0e8c56a40a3872600dc24888db067a0efc31e863f0c8e028c56089fa80771e0c1c983c9097a00ec56140ed8f5e2a72072c349137d038e4ee88eb15ae26aa06bc5ad07260f241ee80d70f71037e43682e91135036e1748998812f13c40ca4051912a205440b83a706f2014404b867307ee29b206cc1ef0a7500161e1821f04ae07dc002405f83fe29c2023c9d300a500ae02f8046804311240104023804600aa06ac0f5001101361bd804c809304fc02440d38a4222c2051c6030c92028a067c521017901b6290806c8197186c33f40c986f212941a0406d80da22a2063c06d11c502f603689cc817701b442c40af80da2742056c06d134902ae0368996815301b44d140a780da24ba052c06d1155027603689ce811301b444c408380da26ca040c06d114901ee036897280e701b448540018002225a036c1990a4a0f5c00480ec80c70f2c03182e680d701cc4cd401b86d60f2c134840f08fa0d54036801b02ca1e5c035401b879611f4134840f1472004400d85b313d1018e1b88354805308044c8820311a1004e0148019002500a6009852b139a149c009c0b513a2004c03d80090052018c29289c880fb0c9c192828480f7274401480130cf627440098029015e018c47089090772079203cc25f01f5000610e83c309ca07bc04082550c060002009c0530026274429289e080ef261c09b894680e723fc4c2894500df1ebc2fa820680d309ec13c806f01a9019e2c08a5880030004501405d883a08c41464055888611041f181ac80a7277c29489d08093077408740478a2e035c50f403187820792015c02700f5009620d84d48033148c2958009139d002e1c68ada8013014c27581a7005607e4009800b010e00240c8804709f60f5458f802500322a1406c80e3017a00c456f81c500ce129c23e8109022a012424d8af50996085c3e7813511b6044c04840538016004c275803100120f540d3802b03f22c7c25384fd0722058c03383d5032211f403a8021082214fc2bc8285037a09643ea81d2808f002c0098009034e00ac0fc802509d600c41ea8b1f094e0da4526816307aa11f403a8411144e06f40da403187aa088c03e4025801201dc1c884a70322069c01581f90416002c1ea819f002600862058082802713ac00583d50026070c0048191034e021c58f84a700420ca4139829b05260a7414f87d5036a196c5b6802502de14d427d841701c6034c2298a8502da05fc21e4025804213ac00583d50026070c00481a700560ca414984a7053605e427e8391004a284c14f829d15be27040bd818702e606ec083402582f6055a010c1a70056) (ReplayFast.packedGroup 6 0x24005809c8013005423e80b3002e16a40b18b67002600240108010802f058c5b3801300122a2c225844901660046008801e802702cc00940098166002407480a902c611f45b38075004200542548163004201d400a847d16ce05ac5b782210212005c1e9837b093e01341a38391096e0094235401788fa2d9c00b84a90096013200ac015017500460328011003a058c23e8b6707a6046401c80bb005100e623e85ad00b21ee42118342803f007c00884a9138a1a4402640158166005201bc0b7001d00060008910806b00044604033800223d2018c001120d00be0008914805b0004489402b8002243a013c00111f1006e0008900802b00044144013801203a4054400f800201ca001c003001e000405c8072801f000c00980b10005002e29180ae8007000404080b310dd000600a8001004e13cc0234001801e02dc0008027013a04145ac80030101000600a800b017a006c00080c68037006c51a80848037006c05a80808037009c04e821f07862b4402b809f0c0618940a0819d11ed005605b800f8002009c475852311d9002e03d8001016e232a002c3810029000e2f386070d1d0006000810500061914005800110d602a4130800e800300140078001017a24dc541826113510016002800f804e0414459801b000224e401a81050006191454189b1109e018c007401b8036000449c8105000600d423d80cd020a000c01a836d071611ec20781110882130c31383eb00c613244328247040a20fa00dc035020a000c32289bf13ba080c02e400f85d2267a003c4810199000e0038003154a00dc003400b8002029a003c081000e09840014007912600045418874800700bc01389db0782086406c4001800e000c00080ce800f000400c80ae800700d4000c01b0016003c24080270702000458080cd0766086434686030bee000c4ed899313e225740a180e5000e26aa00dc00b004e277401880270016003c4ed401587522c042538a92801f002c1c0800f0902009c4d58861003626fc00a82e913b9003e1c0800b131e0e441e3848116020cdc013800100ae022c4ee80e305d217d44df89f30c26056c51c800f01e2257200ac3c71601002e00081ef154d001e1d48b01094a2cc41cc839b152a13f400a878e800704e402f4001820e02e401581070752000c000800b02722a8c0138481079e2282000c0010006041c0158a63000e032c080887e800f00ac00081070006001c01680fd111900b609c89f6800f00ac000810714c6001c441400b804e223a003c107005603f4000c02d0001000e01680070003000c00040078056041c064802b020e120401d8099004e298c01981cb00722cc42528b350c8a033400a839900162a542cb85af03d20bac17a82ff025a003c04985f513e6001c57589f502a220b40c4831f151212ec084403b94c60ddc01989431662129459a801709aa13b4005857d0b2e077c13c8a88806715b413a828303be250a015c03b00661424015403b806600d6013809c806702e4069802f804e22ca016c261066e000c01680b9116500b600980a48057004c03680a48053021c07540278006014c006c48101ed000e04c800d0206000a006c0a90006003404c8102801b041c004800d00e2022c54040038066000a011c3a909022cf2001c00d0116008c04c808307920e04001847b037e0e541c880d70172009c121824504da09e429b853d00d2166c02781df042600a41948215006a2644422803b109100a60888149060603840b98a18804f020c001847b037e003405c80d7072a0604011802700c21a4c0148043005d00a601380830702000c23d800d0132008c1e48181037e0e441c980d7027601843498aff01720444062803f12c617d44f980290f7e16a4016853f096e145c0458215005500b629983fd008900ae15d8a370a62084c34a8ae7006a262a014c181018a054401482170a2e146401584b70b5200b201fc47b021600ec3c040278106000c23d800d004602e41ca8099007e009c02080438bea03bc4ce852713410106011802f0406019c028402f804629640208050804f026401f80270ae6026401f80270222052405c89630bfa188402189bc8053026c44d402781de17d402d400381060e042408b3d0722008c001813f156200ba001c0830702120459e83930172009c1e4800d00921e0401489af133a25240f7800280532644045803d011a17d403e8951138600a407640498106009c006809903ee012403b80910bea27cc334806a8093120405c803b131626ec037894e807707dc4b185f507022cf41c983c901162b5406f402f8702120459e8393072204441e4804902b200ec333402781060e041e4800d004604442408149167a01e41c9802704ee14f4331802f04c6166c28c8305042e07a404785f513e6025c4fa852710ad009e0068027011101065228a591101009e041838109022cf41c98023022204cc05c83c9001a028c013803d00aa016c2fa89f3008201f64f98ad515d621f40a988b680b7022c0fe896280ab05240688095003a2acc2fa89f30156010644f89510c2e270a013c023001a020c051838109022cf41c98149017204441e48099004e010456b85fd0c42010e101896d113608142b281d1034501060118111029201e4099800d077e016c56b85fd0bea17e42f389f30c8e2b543208aeb13ea054410b81890a2e)) (q (ReplayFast.packedGroup 3 0x191401583810006001c01883bb06c22ab401384a703de2acc20e85f5039a2cda000c009000a0004081800e800300c4006801b000a000c00783810016008c000400b801e0e0401583bb00160d844f682030bea10743ec8647039a122c03f4005801a003c019801b000600b401b8035002a009c00b803106c212041c08005000227b410185750bea122c3238012800b0e04253800503d22be41c48012802f00b400385210001001e003800e802b00d40078aad00620f141b6852116660002006c00f001a00b4291802e80270d8420e8a750779002600480130c8a003a009c00900230004293802e801702dc01a40098166) (ReplayFast.packedGroup 1 0x202bc0008019000203ec05e400181660044000800f1506006c01b8035007a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16250 : (runProg 6 (evenMask 217) (s16250,get4 s16250 0) p16250).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h24 h38 h46 h52 h56 h72 h80 h85 h108 h110 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s16250 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5850,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u24 Z1110 24),(R Z2168 u110 110),Z3382⟩,⟨⟨(R u72 Z186 72),Z6796,(R u72 Z186 72),(R u72 Z186 72)⟩,(R u91 Z1389 91),(R u108 (R u80 Z2479 80) 108),Z3835⟩,⟨⟨(R Z589 u44 44),(R (R Z7131 u46 46) u110 110),(R Z589 u44 44),(R Z589 u44 44)⟩,Z1547,(R Z2802 u120 120),Z4368⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z7564,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,(R u116 (R u108 Z1861 108) 116),(R u57 Z3106 57),Z4910⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z6080 u46 46) u110 110),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1193,(R u108 Z2257 108),Z3495⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z6854,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,Z1446,(R u116 Z2571 116),Z4080⟩,⟨⟨(R Z643 u5 5),(R (R Z7209 u46 46) u110 110),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1606,(R u56 (R u24 Z2863 24) 56),Z4460⟩,⟨⟨Z906,(R Z7740 u128 128),Z906,Z906⟩,(R u101 Z1899 101),(R (R Z3210 u110 110) u128 128),Z5116⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6398 u128 128),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u57 (R u27 Z1269 27) 57),(R u108 Z2274 108),Z3635⟩,⟨⟨(R u65 Z434 65),(R (R Z6895 u46 46) u110 110),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1500,Z2646,Z4164⟩,⟨⟨(R u80 Z699 80),Z7343,(R u80 Z699 80),(R u80 Z699 80)⟩,Z1759,(R u57 Z2949 57),Z4536⟩,⟨⟨(R u27 Z954 27),(R (R (R Z7786 u46 46) u110 110) u128 128),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u37 Z1973 37),Z3270,Z5237⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6666 u46 46) u110 110),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1353,Z2418,Z3715⟩,⟨⟨Z508,(R Z7008 u128 128),Z508,Z508⟩,Z1525,(R u37 Z2703 37),Z4268⟩,⟨⟨(R u80 Z758 80),Z7512,(R u80 Z758 80),(R u80 Z758 80)⟩,Z1822,(R u57 (R u27 Z3003 27) 57),Z4640⟩,⟨⟨(R u21 Z1053 21),(R (R (R Z7842 u46 46) u110 110) u128 128),(R u21 Z1053 21),(R u21 Z1053 21)⟩,(R u57 Z2067 57),Z3319,Z5606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5992,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1138,(R Z2195 u44 44),Z3390⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z6804,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,(R u27 Z1395 27),Z2537,Z3859⟩,⟨⟨(R u108 (R u80 Z598 80) 108),(R Z7144 u128 128),(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,(R u27 Z1572 27),Z2806,Z4388⟩,⟨⟨(R u80 Z826 80),Z7695,(R u80 Z826 80),(R u80 Z826 80)⟩,(R u37 Z1885 37),(R u121 Z3137 121),Z5003⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z6146 u46 46) u110 110),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1198 u85 85) u88 88),(R u108 Z2261 108),Z3563⟩,⟨⟨(R u72 Z380 72),Z6860,(R u72 Z380 72),(R u72 Z380 72)⟩,(R u21 Z1456 21),(R u116 Z2581 116),Z4116⟩,⟨⟨Z666,Z7257,Z666,Z666⟩,(R (R Z1654 u88 88) u128 128),(R u56 (R u24 Z2875 24) 56),Z4476⟩,⟨⟨Z920,(R (R Z7756 u46 46) u110 110),Z920,Z920⟩,(R u101 Z1934 101),Z3251,Z5128⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6498,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u121 (R u91 Z1296 91) 121),(R u101 Z2313 101),Z3644⟩,⟨⟨(R u65 Z447 65),Z6949,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1504,(R u116 Z2682 116),Z4188⟩,⟨⟨(R u80 Z709 80),Z7359,(R u80 Z709 80),(R u80 Z709 80)⟩,Z1763,(R u57 Z2954 57),Z4556⟩,⟨⟨(R u91 Z980 91),(R Z7796 u128 128),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u101 Z1987 101),Z3274,Z5432⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6722,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u27 Z1365 27),Z2429,Z3756⟩,⟨⟨(R u27 Z515 27),(R (R Z7024 u46 46) u110 110),(R u27 Z515 27),(R u27 Z515 27)⟩,Z1531,(R u37 (R u21 Z2720 21) 37),Z4292⟩,⟨⟨Z764,Z7529,Z764,Z764⟩,(R u108 Z1846 108),(R u121 (R u91 Z3029 91) 121),Z4664⟩,⟨Z1095,Z2112,Z3337,Z5661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6007 u46 46) u110 110),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1142 u85 85) u88 88),(R u108 Z2203 108),Z3439⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z6839,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,(R u27 Z1401 27),Z2560,Z3875⟩,⟨⟨(R u108 (R u80 Z604 80) 108),(R (R Z7160 u46 46) u110 110),(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,(R u91 Z1586 91),Z2851,Z4416⟩,⟨⟨(R u65 Z866 65),(R (R Z7720 u46 46) u110 110),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u101 Z1891 101),(R u121 Z3149 121),Z5091⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6202,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u56 (R u24 Z1208 24) 56),(R u108 Z2265 108),Z3589⟩,⟨⟨(R u72 Z386 72),(R (R Z6871 u46 46) u110 110),(R u72 Z386 72),(R u72 Z386 72)⟩,Z1476,Z2592,Z4132⟩,⟨⟨Z671,Z7267,Z671,Z671⟩,(R u101 (R u65 Z1698 65) 101),(R u121 Z2931 121),Z4504⟩,⟨⟨Z927,Z7766,Z927,Z927⟩,(R u101 Z1941 101),(R Z3259 u128 128),Z5146⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6570,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1330,(R u101 Z2322 101),Z3661⟩,⟨⟨Z463,Z6983,Z463,Z463⟩,Z1509,(R u116 Z2689 116),Z4224⟩,⟨⟨Z724,Z7367,Z724,Z724⟩,Z1789,(R u121 Z2974 121),Z4588⟩,⟨⟨(R u24 Z1001 24),(R (R (R Z7807 u46 46) u110 110) u128 128),(R u24 Z1001 24),(R u24 Z1001 24)⟩,(R u101 Z1998 101),(R u56 Z3278 56),Z5454⟩⟩,⟨⟨⟨Z141,Z6746,Z141,Z141⟩,(R u91 Z1380 91),Z2433,Z3776⟩,⟨⟨(R u91 Z554 91),(R Z7035 u128 128),(R u91 Z554 91),(R u91 Z554 91)⟩,Z1539,(R u101 Z2740 101),Z4316⟩,⟨⟨(R u80 Z809 80),(R Z7538 u128 128),(R u80 Z809 80),(R u80 Z809 80)⟩,(R u116 (R u108 Z1852 108) 116),Z3052,Z4688⟩,⟨(R u24 (R u21 Z1099 21) 24),(R (R Z2140 u44 44) u46 46),Z3353,Z5735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6026 u128 128),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u24 (R u21 Z1151 21) 24),(R u108 Z2250 108),Z3456⟩,⟨⟨Z300,Z6848,Z300,Z300⟩,(R u91 Z1424 91),(R Z2564 u52 52),Z4060⟩,⟨⟨(R u108 (R u80 Z610 80) 108),(R (R Z7182 u46 46) u110 110),(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,(R u91 Z1596 91),(R Z2856 u120 120),Z4432⟩,⟨⟨Z896,(R (R Z7735 u46 46) u110 110),Z896,Z896⟩,(R u101 Z1895 101),Z3202,Z5101⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6364,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u56 (R u24 Z1216 24) 56),(R u108 Z2269 108),Z3613⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z6881,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,(R Z1495 u85 85),(R u116 Z2623 116),Z4148⟩,⟨⟨Z688,(R (R Z7281 u46 46) u110 110),Z688,Z688⟩,Z1726,(R u121 Z2935 121),Z4520⟩,⟨⟨Z933,(R Z7775 u128 128),Z933,Z933⟩,(R u37 Z1962 37),(R u56 Z3266 56),Z5177⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6606 u46 46) u110 110),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1348,Z2389,Z3691⟩,⟨⟨Z478,Z7001,Z478,Z478⟩,Z1513,(R (R u116 Z2696 116) u120 120),Z4252⟩,⟨⟨(R u80 Z753 80),(R (R Z7383 u46 46) u110 110),(R u80 Z753 80),(R u80 Z753 80)⟩,Z1814,(R u121 Z2978 121),Z4612⟩,⟨⟨(R u116 Z1030 116),(R (R Z7834 u46 46) u110 110),(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R u56 Z2028 56),(R u56 Z3282 56),Z5587⟩⟩,⟨⟨⟨(R Z164 u8 8),Z6770,(R Z164 u8 8),(R Z164 u8 8)⟩,(R u91 Z1384 91),(R (R (R Z2458 u16 16) u44 44) u46 46),Z3784⟩,⟨⟨Z565,(R (R Z7089 u46 46) u110 110),Z565,Z565⟩,Z1543,Z2797,Z4336⟩,⟨⟨(R u80 Z815 80),(R (R Z7552 u46 46) u110 110),(R u80 Z815 80),(R u80 Z815 80)⟩,(R u116 Z1856 116),(R u116 Z3093 116),Z4708⟩,⟨(R u24 Z1106 24),(R u108 Z2157 108),Z3375,Z5751⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5851,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u24 Z1111 24),Z2170,Z3384⟩,⟨⟨Z191,Z6797,Z191,Z191⟩,(R u91 Z1391 91),(R u57 Z2490 57),Z3840⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z7135,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,Z1549,(R Z2803 u120 120),Z4372⟩,⟨⟨(R u80 (R u72 Z821 72) 80),(R Z7566 u128 128),(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,(R u116 (R u108 Z1864 108) 116),(R u57 Z3112 57),Z4980⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z6098 u128 128),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1194,(R u108 Z2258 108),Z3517⟩,⟨⟨(R Z326 u5 5),(R Z6855 u128 128),(R Z326 u5 5),(R Z326 u5 5)⟩,Z1447,(R u116 Z2578 116),Z4084⟩,⟨⟨(R Z644 u5 5),Z7238,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u24 Z1621 24),(R u56 (R u24 Z2868 24) 56),Z4464⟩,⟨⟨Z909,(R (R Z7742 u46 46) u110 110),Z909,Z909⟩,(R u101 Z1901 101),Z3211,Z5117⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6400 u128 128),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u121 (R u91 Z1284 91) 121),(R u108 Z2275 108),Z3639⟩,⟨⟨(R u65 Z437 65),(R (R Z6911 u46 46) u110 110),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1501,(R u116 Z2675 116),Z4168⟩,⟨⟨(R u80 Z700 80),(R (R Z7347 u46 46) u110 110),(R u80 Z700 80),(R u80 Z700 80)⟩,Z1760,(R u57 Z2950 57),Z4544⟩,⟨⟨(R u91 Z967 91),Z7788,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u37 Z1974 37),Z3271,Z5258⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z6670 u46 46) u110 110) u128 128),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1355,Z2420,Z3716⟩,⟨⟨Z509,(R (R Z7010 u46 46) u110 110),Z509,Z509⟩,Z1526,(R u37 (R u21 Z2710 21) 37),Z4272⟩,⟨⟨(R u80 Z759 80),Z7519,(R u80 Z759 80),(R u80 Z759 80)⟩,Z1825,(R u57 (R u27 Z3012 27) 57),Z4644⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R Z7852 u128 128),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,(R u121 Z2093 121),Z3321,Z5610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5994,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1139,(R u108 Z2197 108),Z3432⟩,⟨⟨Z247,(R Z6805 u128 128),Z247,Z247⟩,(R u27 Z1397 27),Z2541,Z3863⟩,⟨⟨(R u108 Z600 108),(R (R Z7146 u46 46) u110 110),(R u108 Z600 108),(R u108 Z600 108)⟩,(R u91 Z1580 91),(R u56 Z2811 56),Z4396⟩,⟨⟨Z830,(R (R Z7699 u46 46) u110 110),Z830,Z830⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R u121 Z3138 121),Z5074⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6158,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1199 u88 88),(R u108 Z2262 108),Z3564⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z6861,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,(R u21 Z1461 21),(R u116 Z2582 116),Z4120⟩,⟨⟨Z668,(R (R Z7259 u46 46) u110 110),Z668,Z668⟩,(R u37 (R u1 Z1666 1) 37),(R u56 (R u24 Z2879 24) 56),Z4484⟩,⟨⟨Z921,(R (R Z7757 u46 46) u110 110),Z921,Z921⟩,(R u101 Z1935 101),Z3252,Z5136⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6534,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1307,(R u101 Z2316 101),Z3645⟩,⟨⟨Z459,(R (R Z6953 u46 46) u110 110),Z459,Z459⟩,Z1505,(R u116 Z2683 116),Z4200⟩,⟨⟨(R u80 Z711 80),Z7360,(R u80 Z711 80),(R u80 Z711 80)⟩,Z1773,(R u57 Z2955 57),Z4564⟩,⟨⟨Z985,(R (R Z7803 u46 46) u110 110),Z985,Z985⟩,(R u101 Z1995 101),(R u56 Z3275 56),Z5441⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6723,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u27 Z1377 27),Z2430,Z3758⟩,⟨⟨(R u27 Z518 27),(R (R Z7025 u46 46) u110 110),(R u27 Z518 27),(R u27 Z518 27)⟩,Z1535,(R u101 Z2729 101),Z4304⟩,⟨⟨Z770,Z7531,Z770,Z770⟩,(R u116 Z1847 116),(R u121 (R u91 Z3038 91) 121),Z4668⟩,⟨(R u24 (R u21 Z1096 21) 24),Z2117,Z3339,Z5670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z6008 u46 46) u110 110),(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R Z1145 u85 85) u88 88),(R u108 Z2205 108),Z3441⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z6842 u46 46) u110 110),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,(R u91 Z1421 91),Z2561,Z3880⟩,⟨⟨(R u108 Z606 108),(R (R Z7161 u46 46) u110 110),(R u108 Z606 108),(R u108 Z606 108)⟩,(R u91 Z1590 91),(R Z2853 u120 120),Z4420⟩,⟨⟨Z883,(R (R Z7721 u46 46) u110 110),Z883,Z883⟩,(R u101 Z1892 101),Z3155,Z5092⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6204,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u56 (R u24 Z1210 24) 56),(R u108 Z2266 108),Z3595⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R (R Z6872 u46 46) u110 110),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,Z1483,Z2594,Z4136⟩,⟨⟨Z676,Z7269,Z676,Z676⟩,(R u101 (R u65 Z1703 65) 101),(R u121 Z2932 121),Z4508⟩,⟨⟨Z930,(R (R Z7770 u46 46) u110 110),Z930,Z930⟩,Z1958,(R Z3260 u128 128),Z5155⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z6580 u46 46) u110 110),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1331,(R Z2325 u110 110),Z3663⟩,⟨⟨Z471,(R (R Z6986 u46 46) u110 110),Z471,Z471⟩,Z1510,(R u116 Z2693 116),Z4228⟩,⟨⟨Z739,Z7368,Z739,Z739⟩,Z1791,(R u121 Z2975 121),Z4592⟩,⟨⟨(R u24 Z1006 24),Z7815,(R u24 Z1006 24),(R u24 Z1006 24)⟩,(R u101 Z1999 101),(R u56 Z3279 56),Z5461⟩⟩,⟨⟨⟨Z161,Z6748,Z161,Z161⟩,(R u91 Z1381 91),Z2434,Z3780⟩,⟨⟨(R u91 Z557 91),(R Z7036 u128 128),(R u91 Z557 91),(R u91 Z557 91)⟩,Z1540,Z2753,Z4320⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z7540 u46 46) u110 110),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,(R u108 Z1853 108),(R Z3074 u52 52),Z4692⟩,⟨(R u21 Z1102 21),(R u108 Z2145 108),Z3359,Z5736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6028 u128 128),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u24 (R u21 Z1152 21) 24),(R u108 Z2252 108),Z3488⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z6850 u46 46) u110 110),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,(R u91 Z1425 91),(R Z2567 u52 52),Z4064⟩,⟨⟨(R u108 Z611 108),Z7186,(R u108 Z611 108),(R u108 Z611 108)⟩,(R u91 Z1597 91),(R Z2857 u120 120),Z4436⟩,⟨⟨Z898,Z7736,Z898,Z898⟩,(R u101 Z1896 101),(R (R Z3205 u110 110) u128 128),Z5102⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6370,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u56 (R u24 Z1219 24) 56),(R u108 Z2271 108),Z3620⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z6882 u128 128),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,Z1496,(R u116 Z2624 116),Z4150⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R (R (R Z7282 u46 46) u110 110) u128 128),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,(R Z1734 u38 38),(R u121 Z2940 121),Z4524⟩,⟨⟨Z934,(R (R Z7782 u46 46) u110 110),Z934,Z934⟩,(R u37 Z1969 37),Z3267,Z5190⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z6607 u46 46) u110 110),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1350,Z2392,Z3696⟩,⟨⟨Z491,(R (R Z7003 u46 46) u110 110),Z491,Z491⟩,Z1515,(R u116 Z2697 116),Z4256⟩,⟨⟨(R u80 Z754 80),(R (R Z7385 u46 46) u110 110),(R u80 Z754 80),(R u80 Z754 80)⟩,Z1817,(R u121 Z2979 121),Z4616⟩,⟨⟨(R u116 Z1031 116),(R (R Z7835 u46 46) u110 110),(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R (R Z2033 u8 8) u38 38),Z3283,Z5588⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z6773 u46 46) u110 110),(R Z166 u8 8),(R Z166 u8 8)⟩,(R u91 Z1385 91),(R u108 Z2466 108),Z3789⟩,⟨⟨Z567,(R Z7094 u128 128),Z567,Z567⟩,Z1544,Z2799,Z4344⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R (R Z7554 u46 46) u110 110),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,(R u116 (R u108 Z1858 108) 116),(R u108 Z3094 108),Z4724⟩,⟨(R u24 Z1107 24),(R u108 Z2158 108),Z3376,Z5752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5872,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1114,(R Z2193 u44 44),Z3385⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z6798,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,(R u91 Z1393 91),(R u57 Z2497 57),Z3854⟩,⟨⟨(R u80 Z592 80),(R Z7136 u128 128),(R u80 Z592 80),(R u80 Z592 80)⟩,Z1551,Z2804,Z4376⟩,⟨⟨(R u80 Z822 80),Z7688,(R u80 Z822 80),(R u80 Z822 80)⟩,(R u37 Z1879 37),(R u121 Z3132 121),Z4988⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z6100 u128 128),(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1195 u85 85) u88 88),(R u108 Z2259 108),Z3519⟩,⟨⟨(R u72 Z334 72),(R (R Z6857 u46 46) u110 110),(R u72 Z334 72),(R u72 Z334 72)⟩,(R u21 Z1449 21),(R u116 Z2579 116),Z4088⟩,⟨⟨Z647,(R (R Z7242 u46 46) u110 110),Z647,Z647⟩,(R u80 Z1635 80),(R u56 (R u24 Z2869 24) 56),Z4468⟩,⟨⟨Z910,Z7745,Z910,Z910⟩,(R u101 Z1904 101),Z3219,Z5125⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6494,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u121 (R u91 Z1293 91) 121),Z2276,Z3641⟩,⟨⟨(R u65 Z441 65),Z6923,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1502,(R u116 Z2677 116),Z4180⟩,⟨⟨Z703,Z7353,Z703,Z703⟩,Z1761,(R u57 Z2952 57),Z4548⟩,⟨⟨(R u91 Z973 91),Z7794,(R u91 Z973 91),(R u91 Z973 91)⟩,(R u101 Z1985 101),(R u56 Z3272 56),Z5380⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6702,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1356,Z2424,Z3718⟩,⟨⟨Z510,(R Z7015 u128 128),Z510,Z510⟩,Z1527,(R u37 (R u21 Z2716 21) 37),Z4280⟩,⟨⟨(R u80 Z760 80),Z7522,(R u80 Z760 80),(R u80 Z760 80)⟩,Z1831,(R u57 (R u27 Z3014 27) 57),Z4648⟩,⟨(R u21 (R Z1065 u5 5) 21),(R u121 Z2102 121),Z3322,Z5615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5998,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1140,(R u108 Z2200 108),Z3433⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z6830,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,(R u27 Z1398 27),Z2547,Z3866⟩,⟨⟨(R u80 Z602 80),Z7147,(R u80 Z602 80),(R u80 Z602 80)⟩,(R u91 Z1584 91),(R u56 Z2813 56),Z4400⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z7706 u46 46) u110 110),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u101 Z1889 101),(R u121 Z3143 121),Z5077⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6162,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u56 (R u24 Z1205 24) 56),(R u108 Z2263 108),Z3570⟩,⟨⟨(R u72 Z383 72),(R Z6862 u128 128),(R u72 Z383 72),(R u72 Z383 72)⟩,(R u21 Z1467 21),(R u116 Z2583 116),Z4124⟩,⟨⟨Z669,(R Z7264 u128 128),Z669,Z669⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z2916 57),Z4488⟩,⟨⟨Z922,(R (R (R Z7758 u46 46) u110 110) u128 128),Z922,Z922⟩,(R u101 Z1937 101),Z3257,Z5138⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6538,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1324,(R u101 Z2317 101),Z3651⟩,⟨⟨Z460,(R Z6958 u128 128),Z460,Z460⟩,Z1506,(R u116 Z2687 116),Z4212⟩,⟨⟨Z714,Z7362,Z714,Z714⟩,Z1787,(R u57 Z2956 57),Z4580⟩,⟨⟨Z989,(R (R Z7805 u46 46) u110 110),Z989,Z989⟩,(R u101 Z1996 101),Z3276,Z5443⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6725 u46 46) u110 110),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u91 Z1378 91),Z2431,Z3763⟩,⟨⟨(R u27 Z522 27),(R (R (R Z7026 u46 46) u110 110) u128 128),(R u27 Z522 27),(R u27 Z522 27)⟩,Z1537,(R u101 Z2732 101),Z4308⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z7533 u46 46) u110 110),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,(R u108 Z1849 108),(R u121 (R u91 Z3040 91) 121),Z4672⟩,⟨(R u24 (R u21 Z1097 21) 24),Z2126,Z3351,Z5708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6018,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1147 u88 88),Z2209,Z3443⟩,⟨⟨(R u72 Z287 72),Z6845,(R u72 Z287 72),(R u72 Z287 72)⟩,(R u91 Z1422 91),(R Z2562 u52 52),Z3881⟩,⟨⟨(R u108 Z607 108),(R (R (R Z7162 u46 46) u110 110) u128 128),(R u108 Z607 108),(R u108 Z607 108)⟩,(R u91 Z1591 91),(R Z2854 u120 120),Z4424⟩,⟨⟨Z887,(R (R (R Z7722 u46 46) u110 110) u128 128),Z887,Z887⟩,(R u101 Z1893 101),Z3158,Z5096⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6262,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u24 Z1212 24),(R u108 Z2267 108),Z3602⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R (R Z6873 u46 46) u110 110) u128 128),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,Z1489,(R Z2616 u52 52),Z4140⟩,⟨⟨Z677,(R (R Z7278 u46 46) u110 110),Z677,Z677⟩,(R u101 (R u65 Z1704 65) 101),(R u121 Z2933 121),Z4512⟩,⟨⟨Z931,Z7771,Z931,Z931⟩,(R u37 Z1959 37),(R Z3262 u128 128),Z5175⟩⟩,⟨⟨⟨Z88,Z6590,Z88,Z88⟩,Z1344,Z2382,Z3689⟩,⟨⟨Z472,(R (R Z6995 u46 46) u110 110),Z472,Z472⟩,Z1511,(R (R u116 Z2694 116) u120 120),Z4244⟩,⟨⟨(R u80 Z751 80),(R (R Z7371 u46 46) u110 110),(R u80 Z751 80),(R u80 Z751 80)⟩,Z1812,(R u121 Z2976 121),Z4596⟩,⟨⟨(R u116 Z1019 116),(R Z7816 u128 128),(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u101 Z2000 101),Z3280,Z5462⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z6758 u46 46) u110 110),(R Z162 u8 8),(R Z162 u8 8)⟩,(R u91 Z1382 91),Z2435,Z3782⟩,⟨⟨(R u91 Z558 91),(R (R Z7047 u46 46) u110 110),(R u91 Z558 91),(R u91 Z558 91)⟩,Z1541,(R u56 Z2764 56),Z4324⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z7541,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,(R u116 Z1854 116),(R (R Z3076 u44 44) u52 52),Z4700⟩,⟨(R u21 Z1103 21),(R u108 Z2147 108),Z3372,Z5737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6070,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u24 Z1158 24),(R u108 Z2253 108),Z3489⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z6851,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,(R u91 Z1426 91),(R u116 Z2568 116),Z4068⟩,⟨⟨Z621,(R Z7187 u128 128),Z621,Z621⟩,(R u91 Z1598 91),(R u56 Z2861 56),Z4444⟩,⟨⟨Z901,Z7738,Z901,Z901⟩,(R u101 Z1897 101),(R (R Z3207 u110 110) u128 128),Z5104⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z6380 u46 46) u110 110),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u57 (R u27 Z1258 27) 57),(R u108 Z2272 108),Z3632⟩,⟨⟨Z406,(R Z6883 u128 128),Z406,Z406⟩,(R Z1498 u85 85),(R u116 Z2626 116),Z4152⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z7310,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,(R Z1735 u38 38),(R u121 Z2941 121),Z4528⟩,⟨⟨Z935,(R (R Z7784 u46 46) u110 110),Z935,Z935⟩,(R u37 Z1970 37),Z3268,Z5191⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z6608 u46 46) u110 110),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1351,Z2401,Z3708⟩,⟨⟨Z506,Z7004,Z506,Z506⟩,Z1518,(R (R u116 Z2698 116) u120 120),Z4260⟩,⟨⟨(R u80 Z755 80),(R (R Z7386 u46 46) u110 110),(R u80 Z755 80),(R u80 Z755 80)⟩,Z1818,(R u121 Z2981 121),Z4620⟩,⟨⟨(R u116 Z1035 116),(R (R Z7840 u46 46) u110 110),(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R u72 Z2052 72),(R u56 Z3284 56),Z5596⟩⟩,⟨⟨⟨(R Z167 u8 8),Z6776,(R Z167 u8 8),(R Z167 u8 8)⟩,(R u91 Z1387 91),(R u108 (R u80 Z2468 80) 108),Z3823⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z7118,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z1545,(R Z2800 u120 120),Z4348⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R Z7555 u46 46) u110 110),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,(R u108 Z1859 108),(R u116 (R u108 Z3098 108) 116),Z4728⟩,⟨(R u24 Z1108 24),(R u108 Z2159 108),Z3378,Z5771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5990,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1115,(R Z2194 u44 44),Z3388⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z6800 u46 46) u110 110),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,Z1394,(R u121 Z2516 121),Z3858⟩,⟨⟨Z593,(R (R Z7139 u46 46) u110 110),Z593,Z593⟩,(R u27 Z1565 27),(R Z2805 u120 120),Z4380⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z7691 u46 46) u110 110),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,(R u37 Z1880 37),(R u121 Z3136 121),Z5002⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6130,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1197 u85 85) u88 88),(R u108 Z2260 108),Z3524⟩,⟨⟨Z352,Z6858,Z352,Z352⟩,(R u21 Z1455 21),(R u116 Z2580 116),Z4112⟩,⟨⟨Z665,(R (R Z7251 u46 46) u110 110),Z665,Z665⟩,(R u80 Z1644 80),(R u56 (R u24 Z2874 24) 56),Z4472⟩,⟨⟨Z914,(R (R Z7754 u46 46) u110 110),Z914,Z914⟩,(R u101 Z1932 101),Z3234,Z5127⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6496,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u121 (R u91 Z1295 91) 121),(R u37 Z2291 37),Z3642⟩,⟨⟨(R u65 Z443 65),(R (R Z6926 u46 46) u110 110),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1503,(R u116 Z2681 116),Z4184⟩,⟨⟨(R u80 Z708 80),(R (R Z7356 u46 46) u110 110),(R u80 Z708 80),(R u80 Z708 80)⟩,Z1762,(R u57 Z2953 57),Z4552⟩,⟨⟨(R u91 Z979 91),(R Z7795 u128 128),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u101 Z1986 101),(R u56 Z3273 56),Z5431⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6721,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1357,Z2427,Z3721⟩,⟨⟨Z511,(R (R Z7022 u46 46) u110 110),Z511,Z511⟩,Z1530,(R u37 (R u21 Z2719 21) 37),Z4288⟩,⟨⟨Z761,(R (R Z7525 u46 46) u110 110),Z761,Z761⟩,(R (R Z1844 u44 44) u52 52),(R u57 (R u27 Z3015 27) 57),Z4652⟩,⟨(R u21 (R Z1066 u5 5) 21),(R u121 Z2106 121),Z3326,Z5616⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z6005 u46 46) u110 110),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1141,(R u108 Z2201 108),Z3437⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z6837,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,(R u27 Z1400 27),Z2558,Z3868⟩,⟨⟨(R u80 Z603 80),(R (R Z7158 u46 46) u110 110),(R u80 Z603 80),(R u80 Z603 80)⟩,(R u91 Z1585 91),Z2850,Z4412⟩,⟨⟨(R u65 Z859 65),(R (R Z7718 u46 46) u110 110),(R u65 Z859 65),(R u65 Z859 65)⟩,(R u101 Z1890 101),(R u121 Z3144 121),Z5088⟩⟩,⟨⟨⟨Z35,Z6194,Z35,Z35⟩,(R u24 Z1206 24),(R u108 Z2264 108),Z3574⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z6869 u46 46) u110 110),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,Z1470,Z2586,Z4128⟩,⟨⟨Z670,(R (R Z7266 u46 46) u110 110),Z670,Z670⟩,(R u101 (R u65 Z1692 65) 101),(R u57 Z2929 57),Z4496⟩,⟨⟨Z926,Z7760,Z926,Z926⟩,(R u101 Z1938 101),(R Z3258 u128 128),Z5139⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6562,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1329,(R u101 Z2320 101),Z3658⟩,⟨⟨Z462,Z6982,Z462,Z462⟩,Z1507,(R u116 Z2688 116),Z4216⟩,⟨⟨(R Z722 u110 110),(R (R Z7364 u46 46) u110 110),(R Z722 u110 110),(R Z722 u110 110)⟩,Z1788,(R u121 Z2973 121),Z4584⟩,⟨⟨(R u24 Z995 24),(R (R Z7806 u46 46) u110 110),(R u24 Z995 24),(R u24 Z995 24)⟩,(R u101 Z1997 101),Z3277,Z5452⟩⟩,⟨⟨⟨Z139,(R (R Z6742 u46 46) u110 110),Z139,Z139⟩,(R u91 Z1379 91),Z2432,Z3775⟩,⟨⟨(R u27 Z531 27),(R Z7030 u128 128),(R u27 Z531 27),(R u27 Z531 27)⟩,Z1538,(R u101 Z2738 101),Z4312⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z7536,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,(R u116 Z1850 116),(R u121 (R u91 Z3041 91) 121),Z4684⟩,⟨(R u24 (R u21 Z1098 21) 24),Z2137,Z3352,Z5710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6020,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1148,Z2222,Z3446⟩,⟨⟨Z298,Z6846,Z298,Z298⟩,(R u91 Z1423 91),(R Z2563 u52 52),Z4052⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z7170,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,(R u91 Z1592 91),(R Z2855 u120 120),Z4428⟩,⟨⟨Z894,Z7733,Z894,Z894⟩,(R u101 Z1894 101),Z3193,Z5100⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6362,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u56 (R u24 Z1214 24) 56),(R u108 Z2268 108),Z3603⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z6875,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,(R Z1494 u85 85),(R u116 Z2621 116),Z4144⟩,⟨⟨Z679,(R (R Z7280 u46 46) u110 110),Z679,Z679⟩,Z1712,(R u121 Z2934 121),Z4516⟩,⟨⟨Z932,Z7773,Z932,Z932⟩,(R u37 Z1960 37),Z3265,Z5176⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6598 u128 128),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1347,Z2388,Z3690⟩,⟨⟨Z475,(R Z7000 u128 128),Z475,Z475⟩,Z1512,(R (R u116 Z2695 116) u120 120),Z4248⟩,⟨⟨(R u80 Z752 80),(R Z7376 u128 128),(R u80 Z752 80),(R u80 Z752 80)⟩,Z1813,(R u121 Z2977 121),Z4604⟩,⟨⟨(R u116 Z1025 116),(R Z7817 u128 128),(R u116 Z1025 116),(R u116 Z1025 116)⟩,Z2011,(R u56 Z3281 56),Z5472⟩⟩,⟨⟨⟨(R Z163 u8 8),Z6765,(R Z163 u8 8),(R Z163 u8 8)⟩,(R u91 Z1383 91),Z2443,Z3783⟩,⟨⟨Z560,(R (R Z7062 u46 46) u110 110),Z560,Z560⟩,Z1542,(R u56 Z2768 56),Z4328⟩,⟨⟨(R u80 (R u72 Z814 72) 80),(R Z7545 u128 128),(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,(R u108 Z1855 108),(R u116 (R u108 Z3092 108) 116),Z4704⟩,⟨(R u21 Z1105 21),Z2152,Z3373,Z5750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z6078 u46 46) u110 110),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1164 21),(R u108 Z2255 108),Z3491⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z6853,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,(R u91 Z1427 91),(R u116 Z2570 116),Z4072⟩,⟨⟨(R Z640 u5 5),Z7205,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1603,(R u56 Z2862 56),Z4448⟩,⟨⟨Z904,Z7739,Z904,Z904⟩,(R u101 Z1898 101),(R (R Z3208 u110 110) u128 128),Z5115⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6394,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u57 (R u27 Z1267 27) 57),(R u108 Z2273 108),Z3633⟩,⟨⟨(R u1 Z411 1),Z6892,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1499 u85 85),(R u116 Z2627 116),Z4156⟩,⟨⟨(R u80 Z698 80),(R (R Z7314 u46 46) u110 110),(R u80 Z698 80),(R u80 Z698 80)⟩,(R Z1737 u38 38),(R u121 Z2945 121),Z4532⟩,⟨⟨(R u27 Z945 27),(R (R Z7785 u46 46) u110 110),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u37 Z1971 37),(R u56 Z3269 56),Z5192⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6618,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1352,Z2414,Z3713⟩,⟨⟨Z507,Z7006,Z507,Z507⟩,Z1519,(R (R u116 Z2699 116) u120 120),Z4264⟩,⟨⟨(R u80 Z757 80),(R (R (R Z7387 u46 46) u110 110) u128 128),(R u80 Z757 80),(R u80 Z757 80)⟩,Z1819,Z2998,Z4624⟩,⟨⟨(R Z1036 u88 88),(R (R (R Z7841 u46 46) u110 110) u128 128),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R Z2058 u120 120),Z3317,Z5599⟩⟩,⟨⟨⟨(R u72 Z184 72),Z6795,(R u72 Z184 72),(R u72 Z184 72)⟩,(R u91 Z1388 91),(R u80 Z2470 80),Z3830⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z7128,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,Z1546,(R Z2801 u120 120),Z4360⟩,⟨⟨(R u80 Z819 80),(R (R (R Z7556 u46 46) u110 110) u128 128),(R u80 Z819 80),(R u80 Z819 80)⟩,(R u116 Z1860 116),Z3105,Z4732⟩,⟨(R u24 Z1109 24),Z2163,Z3380,Z5772⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16250 ok16250)
