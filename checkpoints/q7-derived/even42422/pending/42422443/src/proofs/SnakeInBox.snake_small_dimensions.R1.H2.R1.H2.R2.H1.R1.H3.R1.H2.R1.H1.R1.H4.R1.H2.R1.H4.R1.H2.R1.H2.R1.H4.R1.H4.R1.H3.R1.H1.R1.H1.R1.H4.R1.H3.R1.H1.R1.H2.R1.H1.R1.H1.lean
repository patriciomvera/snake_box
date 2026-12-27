import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s27709 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11677491246) (lf 57349) (lf 57349)) (node (lf 33538393350181) (lf 12013830180) (lf 33538393350181) (lf 33538393350181)) (node (lf 1925327) (lf 107761669537806) (lf 1925327) (lf 1925327)) (lf 8121131061)) (node (node (lf 221195) (lf 16912613500) (lf 221195) (lf 221195)) (node (lf 97318390276241) (lf 12013535264) (lf 97318390276241) (lf 97318390276241)) (node (lf 16711950489) (lf 107763145932836) (lf 16711950489) (lf 16711950489)) (lf 1139544861982818492)) (node (node (lf 85232590831888008332066826) (lf 9298275998224501112872) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622825) (lf 90169080578056) (lf 16711622825) (lf 16711622825)) (node (lf 9371954918370892693662) (lf 1062939679260966944) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3260721)) (node (node (lf 1335331) (lf 98415417753608) (lf 1335331) (lf 1335331)) (node (lf 4228243487) (lf 108861046964236) (lf 4228243487) (lf 4228243487)) (node (lf 7315742819) (lf 8707863098672456384560) (lf 7315742819) (lf 7315742819)) (lf 3244397))) (node (node (node (lf 1335431) (lf 1135014321366990912) (lf 1335431) (lf 1335431)) (node (lf 15906218149) (lf 13289021510) (lf 15906218149) (lf 15906218149)) (node (lf 14966972615) (lf 891790796242812942) (lf 14966972615) (lf 14966972615)) (lf 16443416757)) (node (node (lf 9961593105864873598986) (lf 6641539521041959993372) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1466515) (lf 135800692932644) (lf 1466515) (lf 1466515)) (node (lf 14832853147) (lf 108864268189756) (lf 14832853147) (lf 14832853147)) (lf 70927023611969)) (node (node (lf 33537051025421) (lf 138550008840236) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064504349) (lf 846751500763136008) (lf 33539064504349) (lf 33539064504349)) (node (lf 15772475619) (lf 999906875724562464) (lf 15772475619) (lf 15772475619)) (lf 3375425)) (node (node (lf 88255274414894044227608580) (lf 1112519958971924488) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 70922862567473) (lf 990868890009731084) (lf 70922862567473) (lf 70922862567473)) (node (lf 68726792429613) (lf 999906878006476868) (lf 68726792429613) (lf 68726792429613)) (lf 3408249))) (node (node (node (lf 11074117765) (lf 1144040762276560998) (lf 11074117765) (lf 11074117765)) (node (lf 26941189316623) (lf 16577839214) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430150867) (lf 8191237152325639897102) (lf 14430150867) (lf 14430150867)) (lf 8523833435)) (node (node (lf 11879456905) (lf 7822284264148849655836) (lf 11879456905) (lf 11879456905)) (node (lf 1564857) (lf 1071978769118249054) (lf 1564857) (lf 1564857)) (node (lf 12839492374438441811996) (lf 122060555403356) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3227913)) (node (node (lf 1302559) (lf 123158187999296) (lf 1302559) (lf 1302559)) (node (lf 95509714830349899919622172) (lf 8191147077034557440008) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 16443613413) (lf 129750962896928) (lf 16443613413) (lf 16443613413)) (lf 3244363)) (node (node (lf 1384489) (lf 1112511163147206668) (lf 1384489) (lf 1384489)) (node (lf 1630403) (lf 8191147079233580695564) (lf 1630403) (lf 1630403)) (node (lf 13503584176538449985582) (lf 1071986462277091436) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 94567664025611))) (node (node (node (lf 13355901063) (lf 864783497096069160) (lf 13355901063) (lf 13355901063)) (node (lf 16040452239) (lf 103358119960608) (lf 16040452239) (lf 16040452239)) (node (lf 52232641470535) (lf 122056126218266) (lf 52232641470535) (lf 52232641470535)) (lf 70926889492541)) (node (node (lf 14429642899) (lf 9371720695450234617886) (lf 14429642899) (lf 14429642899)) (node (lf 3825639465) (lf 8707493781512778776584) (lf 3825639465) (lf 3825639465)) (node (lf 69825364451359) (lf 8707655920994969059354) (lf 69825364451359) (lf 69825364451359)) (lf 3375385)) (node (node (lf 999903581552459926) (lf 139653010145376) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139101174472877) (lf 8707863076682223829000) (lf 139101174472877) (lf 139101174472877)) (node (lf 16040911047) (lf 990882086565675044) (lf 16040911047) (lf 16040911047)) (lf 3277151)) (node (node (lf 101716168319113) (lf 891811142040076302) (lf 101716168319113) (lf 101716168319113)) (node (lf 98531217785703672605851654) (lf 8781541968785162420236) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2056437) (lf 864777994370547742)))) (node (node (node (node (lf 548869) (lf 13087703092) (lf 548869) (lf 548869)) (node (lf 59927477755949) (lf 12013928496) (lf 59927477755949) (lf 59927477755949)) (node (lf 128657491869890) (lf 129751902421006) (lf 128657491869890) (lf 128657491869890)) (lf 7852564565)) (node (node (lf 1206988891270258698) (lf 8264843990133075312664) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 797232803100295312) (lf 1112485875990003748) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 136354475983000) (lf 129753378816036) (lf 136354475983000) (lf 136354475983000)) (lf 115457138711704186634616894)) (node (node (lf 102814874558611) (lf 7084360466799689891884) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685107355) (lf 108860778528776) (lf 12685107355) (lf 12685107355)) (node (lf 53332690051105) (lf 891809487940616224) (lf 53332690051105) (lf 53332690051105)) (lf 3391797)) (node (node (lf 1368227) (lf 738665113665699848) (lf 1368227) (lf 1368227)) (node (lf 12953575583) (lf 130851279847436) (lf 12953575583) (lf 12953575583)) (node (lf 16040960235) (lf 882808889648119868) (lf 16040960235) (lf 16040960235)) (lf 3162479))) (node (node (node (lf 1597603) (lf 14228676692) (lf 1597603) (lf 1597603)) (node (lf 103915728511141) (lf 14764925020) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966972559) (lf 78073915768846) (lf 14966972559) (lf 14966972559)) (lf 974951)) (node (node (lf 783713206245908614) (lf 9297870667660967264284) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11363716797751741530148) (lf 990888681219186736) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14698569883) (lf 130854501072956) (lf 14698569883) (lf 14698569883)) (lf 70926620958785)) (node (node (lf 51129505521677) (lf 7084387492795500675124) (lf 51129505521677) (lf 51129505521677)) (node (lf 35738221977645) (lf 1062924286098145288) (lf 35738221977645) (lf 35738221977645)) (node (lf 64328745918533) (lf 990900775847247904) (lf 64328745918533) (lf 64328745918533)) (lf 3227973)) (node (node (lf 8412490009117514285188) (lf 135798813884424) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 96718788228421268019740704) (lf 76974404141068) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 13429788191944845590572) (lf 8781641079862801956934) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3187075))) (node (node (node (lf 1006706695) (lf 17047249022) (lf 1006706695) (lf 1006706695)) (node (lf 61026049777679) (lf 2023552) (lf 61026049777679) (lf 61026049777679)) (node (lf 8043744303020015894674) (lf 8707854072781503954958) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16980599019)) (node (node (lf 10109185075051814371347) (lf 9298023790048298139676) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1564851) (lf 129754385612908) (lf 1564851) (lf 1564851)) (node (lf 123709890928797) (lf 129757271130206) (lf 123709890928797) (lf 123709890928797)) (lf 3244301)) (node (node (lf 52229017165847) (lf 9371972915721065496640) (lf 52229017165847) (lf 52229017165847)) (node (lf 106115557187757) (lf 8781496930589865377800) (lf 106115557187757) (lf 106115557187757)) (node (lf 16443547813) (lf 8191147092427720228900) (lf 16443547813) (lf 16443547813)) (lf 3391829)) (node (node (lf 31339370061861) (lf 1112519959240359948) (lf 31339370061861) (lf 31339370061861)) (node (lf 55531042054213) (lf 7231970430594467725324) (lf 55531042054213) (lf 55531042054213)) (lf 140203773452463) (lf 125357412974692))) (node (node (node (lf 22541666164743) (lf 11543904300) (lf 22541666164743) (lf 22541666164743)) (node (lf 26941189365801) (lf 135802839924768) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430134471) (lf 11006148640) (lf 14430134471) (lf 14430134471)) (lf 114852675792889672658288700)) (node (node (lf 18143619768329) (lf 105563719991326) (lf 18143619768329) (lf 18143619768329)) (node (lf 4362543129) (lf 5682236760618164142088) (lf 4362543129) (lf 4362543129)) (node (lf 105785658228184424664121374) (lf 882790197950447642) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3326235)) (node (node (lf 35736342749213) (lf 2023475) (lf 35736342749213) (lf 35736342749213)) (node (lf 139100905971869) (lf 1062924287440945160) (lf 139100905971869) (lf 139100905971869)) (node (lf 16711999717) (lf 1071946879858491428) (lf 16711999717) (lf 16711999717)) (lf 3514795)) (node (node (lf 12416589993) (lf 1071955127135223822) (lf 12416589993) (lf 12416589993)) (node (lf 1035941177349128326) (lf 8781641047976964751372) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2056439) (lf 954870334661230632)))) (node (node (node (node (lf 286739) (lf 1135014320964337722) (lf 286739) (lf 286739)) (node (lf 59926403915789) (lf 12617932860) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302181903) (lf 6493947546356924235790) (lf 5302181903) (lf 5302181903)) (lf 16712114405)) (node (node (lf 85771571798148) (lf 94568200896536) (lf 85771571798148) (lf 85771571798148)) (node (lf 1466419) (lf 1112496871106445348) (lf 1466419) (lf 1466419)) (node (lf 6241869907) (lf 107763951239216) (lf 6241869907) (lf 6241869907)) (lf 1148555360443547838)) (node (node (lf 981871590655615122) (lf 105564659515436) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16845856923) (lf 130851011411976) (lf 16845856923) (lf 16845856923)) (node (lf 15101321437) (lf 1071953475719790624) (lf 15101321437) (lf 15101321437)) (lf 3408183)) (node (node (lf 29140078370853) (lf 891811141637423112) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325179) (lf 6936669403027247153164) (lf 17114325179) (lf 17114325179)) (node (lf 16040943843) (lf 8191246189211708604484) (lf 16040943843) (lf 16040943843)) (lf 3342703))) (node (node (node (lf 2483101701) (lf 1144031966183538774) (lf 2483101701) (lf 2483101701)) (node (lf 130304812916909) (lf 16577708126) (lf 130304812916909) (lf 130304812916909)) (node (lf 15034073232) (lf 8117306060842591354894) (lf 15034073232) (lf 15034073232)) (lf 2023655)) (node (node (lf 927837191354310790) (lf 7084324429206577840156) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 846777897163571364) (lf 1071964475467087940) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 68725718605909) (lf 129755526299716) (lf 68725718605909) (lf 68725718605909)) (lf 3195139)) (node (node (lf 121506572230797) (lf 12080185396) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311917) (lf 7305649318299359805448) (lf 68723839311917) (lf 68723839311917)) (node (lf 13134604253569890156580) (lf 108860241657888) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3162439)) (node (node (lf 3154452519) (lf 806229005090111500) (lf 3154452519) (lf 3154452519)) (node (lf 106115624304824) (lf 8191093036038052151308) (lf 106115624304824) (lf 106115624304824)) (node (lf 130307833233580) (lf 8781713137456840015942) (lf 130307833233580) (lf 130307833233580)) (lf 3416479))) (node (node (node (lf 4764852231) (lf 711654512695427100) (lf 4764852231) (lf 4764852231)) (node (lf 11879702671) (lf 999897533902471194) (lf 11879702671) (lf 11879702671)) (node (lf 1531287651155091538) (lf 1062927585975828494) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 17114816731)) (node (node (lf 945853788618670227) (lf 138548935098396) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1564823) (lf 5682227753418909384712) (lf 1564823) (lf 1564823)) (node (lf 1135030266232520860) (lf 15838740588) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3162383)) (node (node (lf 52228882915343) (lf 15033172040) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100906021045) (lf 8191246156226359771144) (lf 139100906021045) (lf 139100906021045)) (node (lf 130307497435301) (lf 8117450188125295378468) (lf 130307497435301) (lf 130307497435301)) (lf 3490135)) (node (node (lf 10920724719606218145828) (lf 12013649934) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 11953940565910645915652) (lf 8117450174931155845132) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1144045712696787118) (lf 1135014318682636312))) (node (node (node (lf 9740205152082650513412) (lf 12886081600) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1369121227842879528) (lf 120958292295712) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 9076798001593970114710) (lf 13288128544) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139104664527069)) (node (node (lf 10268893321) (lf 774711499716657192) (lf 10268893321) (lf 10268893321)) (node (lf 12953526453) (lf 6936615357632695353352) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862863) (lf 1062934183045595162) (lf 140202833862863) (lf 140202833862863)) (lf 3326241)) (node (node (lf 53330676293663) (lf 806221308240166920) (lf 53330676293663) (lf 53330676293663)) (node (lf 9298023808194401697948) (lf 7231763265011608305676) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16644882660) (lf 8117450194722365145136) (lf 16644882660) (lf 16644882660)) (lf 3539301)) (node (node (lf 15772115117) (lf 10335182874) (lf 15772115117) (lf 15772115117)) (node (lf 647235) (lf 8781713105571002810380) (lf 647235) (lf 647235)) (lf 2056371) (lf 878307491996762156)))) (node (node (node (node (lf 1204357) (lf 963877535526600768) (lf 1204357) (lf 1204357)) (node (lf 11879686285) (lf 13154803780) (lf 11879686285) (lf 11879686285)) (node (lf 1695943) (lf 738668406630514702) (lf 1695943) (lf 1695943)) (lf 16980549845)) (node (node (lf 1171471) (lf 123155503644696) (lf 1171471) (lf 1171471)) (node (lf 417811) (lf 999889283538378788) (lf 417811) (lf 417811)) (node (lf 6376087579) (lf 129754184122416) (lf 6376087579) (lf 6376087579)) (lf 70927023841377)) (node (node (lf 1286173) (lf 9371909854331165917228) (lf 1286173) (lf 1286173)) (node (lf 35738222026797) (lf 8781343808202534502408) (lf 35738222026797) (lf 35738222026797)) (node (lf 7181475939) (lf 1062952873400696864) (lf 7181475939) (lf 7181475939)) (lf 3522875)) (node (node (lf 88253503491431971867082756) (lf 1112510063367127048) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1581121) (lf 792710503452639244) (lf 1581121) (lf 1581121)) (node (lf 2056427) (lf 8191345268403510935620) (lf 2056427) (lf 2056427)) (lf 3473779))) (node (node (node (lf 4630814725) (lf 1144037459110920259) (lf 4630814725) (lf 4630814725)) (node (lf 130303739076749) (lf 16577822828) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 738668412804562958) (lf 1728595) (lf 1728595)) (lf 2039993)) (node (node (lf 11879456911) (lf 6862999529118679597084) (lf 11879456911) (lf 11879456911)) (node (lf 1098981675319574692) (lf 108863664685126) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 12839492374438441861204) (lf 122059079008326) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3547567)) (node (node (lf 120956816408716) (lf 1144019866924679232) (lf 120956816408716) (lf 120956816408716)) (node (lf 68723570810909) (lf 738665114269679624) (lf 68723570810909) (lf 68723570810909)) (node (lf 15369789605) (lf 1062971565098647584) (lf 15369789605) (lf 15369789605)) (lf 3408201)) (node (node (lf 15503532199) (lf 846775145632071692) (lf 15503532199) (lf 15503532199)) (node (lf 1597507) (lf 6936768482219049484300) (lf 1597507) (lf 1597507)) (node (lf 1957999) (lf 8781713149551467921500) (lf 1957999) (lf 1957999)) (lf 3211649))) (node (node (node (lf 13355786375) (lf 783713206245113886) (lf 13355786375) (lf 13355786375)) (node (lf 11745419407) (lf 98417296834592) (lf 11745419407) (lf 11745419407)) (node (lf 16443482325) (lf 103364428267546) (lf 16443482325) (lf 16443482325)) (lf 9372081034554964132026)) (node (node (lf 10268893331) (lf 92369580261406) (lf 10268893331) (lf 10268893331)) (node (lf 2023575) (lf 6936606350433440595976) (lf 2023575) (lf 2023575)) (node (lf 69825498701915) (lf 8117306067439661121562) (lf 69825498701915) (lf 69825498701915)) (lf 3293455)) (node (node (lf 122608365592731) (lf 139652204838996) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115557138605) (lf 8191345235418162102280) (lf 106115557138605) (lf 106115557138605)) (node (lf 13208400242012121219110) (lf 891802894763343908) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3293533)) (node (node (lf 11342766245) (lf 806234502782550030) (lf 11342766245) (lf 11342766245)) (node (lf 1026937276495052932) (lf 882782501369053196) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1007667) (lf 954870333855924252))) (node (node (node (lf 756688309946753158) (lf 1179720) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 97318524526737) (lf 129754385448992) (lf 97318524526737) (lf 97318524526737)) (node (lf 15101255833) (lf 15972810784) (lf 15101255833) (lf 15101255833)) (lf 1139548161054703836)) (node (node (lf 32437673631771) (lf 9371954888128416448552) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526441) (lf 8781289765007005958152) (lf 12953526441) (lf 12953526441)) (node (lf 9371954918371161194702) (lf 882795691481792544) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3457321)) (node (node (lf 10625612834976808796184) (lf 12013600776) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4362592303) (lf 90169349013516) (lf 4362592303) (lf 4362592303)) (node (lf 16644882600) (lf 8191246178216592326704) (lf 16644882600) (lf 16644882600)) (lf 3457383)) (node (node (lf 128655344124076) (lf 1466400) (lf 128655344124076) (lf 128655344124076)) (node (lf 876635) (lf 9529720846) (lf 876635) (lf 876635)) (lf 9224480056518695862450) (lf 13087637548))))) (node (node (node (node (node (lf 90117) (lf 13087653934) (lf 90117) (lf 90117)) (node (lf 26941055082509) (lf 11006828580) (lf 26941055082509) (lf 26941055082509)) (node (lf 1794243) (lf 108861181181966) (lf 1794243) (lf 1794243)) (lf 8389566565)) (node (node (lf 1155085) (lf 17046831230) (lf 1155085) (lf 1155085)) (node (lf 106114751766673) (lf 8590909472) (lf 106114751766673) (lf 106114751766673)) (node (lf 136354475983060) (lf 108862657576996) (lf 136354475983060) (lf 136354475983060)) (lf 2089087)) (node (node (lf 85232590957989897477251082) (lf 9372062974519473537064) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1531963) (lf 96766150443016) (lf 1531963) (lf 1531963)) (node (lf 9371950412022486253726) (lf 1071946878649925664) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3309873)) (node (node (lf 2617548835) (lf 135798813097992) (lf 2617548835) (lf 2617548835)) (node (lf 8523341855) (lf 120955675049996) (lf 8523341855) (lf 8523341855)) (node (lf 7449960547) (lf 8781650074967428808752) (lf 7449960547) (lf 7449960547)) (lf 3260781))) (node (node (node (lf 1597575) (lf 1144021520621748288) (lf 1597575) (lf 1597575)) (node (lf 12684992653) (lf 13288529990) (lf 12684992653) (lf 12684992653)) (node (lf 16040714439) (lf 990869989521358862) (lf 16040714439) (lf 16040714439)) (lf 9298276040562678857908)) (node (node (lf 81605370723245044522893318) (lf 7084261378811794538524) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1482805) (lf 846773490995847216) (lf 1482805) (lf 1482805)) (node (lf 14967070931) (lf 120958896275516) (lf 14967070931) (lf 14967070931)) (lf 70926889590881)) (node (node (lf 51129237069837) (lf 139649520484396) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570860085) (lf 882780298318970888) (lf 68723570860085) (lf 68723570860085)) (node (lf 8634112179769926238370) (lf 1062957271447273504) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3547567)) (node (node (lf 125906229469349) (lf 74775381041160) (lf 125906229469349) (lf 125906229469349)) (node (lf 70922862567457) (lf 999876089398689804) (lf 70922862567457) (lf 70922862567457)) (node (lf 1639378441399517284) (lf 8781713136357328388164) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3449251))) (node (node (node (lf 13221601413) (lf 16644595832) (lf 13221601413) (lf 13221601413)) (node (lf 61026184060967) (lf 1048627) (lf 61026184060967) (lf 61026184060967)) (node (lf 14698586323) (lf 8707745986390446866446) (lf 14698586323) (lf 14698586323)) (lf 8523833403)) (node (node (lf 792713258540826760) (lf 8265006121918684200988) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1515687) (lf 1112519964743286878) (lf 1515687) (lf 1515687)) (node (lf 123709890977949) (lf 129757136912476) (lf 123709890977949) (lf 123709890977949)) (lf 3326217)) (node (node (lf 18144022454287) (lf 9298167925027583557696) (lf 18144022454287) (lf 18144022454287)) (node (lf 95509714816837451367415836) (lf 8707655911099364409352) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15906676933) (lf 130850474541088) (lf 15906676933) (lf 15906676933)) (lf 3260747)) (node (node (lf 26940786663461) (lf 1062947927746248716) (lf 26940786663461) (lf 26940786663461)) (node (lf 1728707) (lf 8707655913298387664908) (lf 1728707) (lf 1728707)) (lf 13503584176538181550126) (lf 107215269789760))) (node (node (node (lf 13356032135) (lf 92368640999464) (lf 13356032135) (lf 13356032135)) (node (lf 131404458745999) (lf 103366105989152) (lf 131404458745999) (lf 131404458745999)) (node (lf 12618104422856248672278) (lf 129752707727386) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 70926889361469)) (node (node (lf 14429708439) (lf 95668115193886) (lf 14429708439) (lf 14429708439)) (node (lf 3825639449) (lf 8781280757807751200776) (lf 3825639449) (lf 3825639449)) (node (lf 69825364418591) (lf 8117414153830718210074) (lf 69825364418591) (lf 69825364418591)) (lf 3162395)) (node (node (lf 999903581552459918) (lf 138555109113976) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 139101174472861) (lf 8781650052977196253192) (lf 139101174472861) (lf 139101174472861)) (node (lf 15503777959) (lf 8781650068370359042084) (lf 15503777959) (lf 15503777959)) (lf 3293535)) (node (node (lf 12416524453) (lf 990890333842407438) (lf 12416524453) (lf 12416524453)) (node (lf 98531217821735768159698950) (lf 891789700623810572) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2007267) (lf 878307491057238046)))) (node (node (node (node (lf 155655) (lf 1135014320561684532) (lf 155655) (lf 155655)) (node (lf 59926672416781) (lf 11812134960) (lf 59926672416781) (lf 59926672416781)) (node (lf 1695823) (lf 130851414065166) (lf 1695823) (lf 1695823)) (lf 7852564533)) (node (node (lf 9887652997285959254020) (lf 7084261376612771282968) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 864788446912544912) (lf 846766893926080548) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 136354475966616) (lf 130852890460196) (lf 136354475966616) (lf 136354475966616)) (lf 140204578824383)) (node (node (lf 120409073885339) (lf 9297969755648862617644) (lf 120409073885339) (lf 120409073885339)) (node (lf 16845873339) (lf 120955406614536) (lf 16845873339) (lf 16845873339)) (node (lf 70925010329633) (lf 990888681219162144) (lf 70925010329633) (lf 70925010329633)) (lf 3473717)) (node (node (lf 1859747) (lf 1112479277041090568) (lf 1859747) (lf 1859747)) (node (lf 17114341567) (lf 9396289548) (lf 17114341567) (lf 17114341567)) (node (lf 15906726115) (lf 8707854098070271393852) (lf 15906726115) (lf 15906726115)) (lf 3211631))) (node (node (node (lf 873787397950718084) (lf 1135023667417153620) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 97318390243469) (lf 16577691740) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714383) (lf 6493992582353198022670) (lf 16040714383) (lf 16040714383)) (lf 974935)) (node (node (lf 927828394321764486) (lf 92369446043676) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 103916265447589) (lf 96765613596720) (lf 103916265447589) (lf 103916265447589)) (node (lf 16846119067) (lf 12617515068) (lf 16846119067) (lf 16846119067)) (lf 14167680482238421270592)) (node (node (lf 51131384602653) (lf 9297996781644673400884) (lf 51131384602653) (lf 51131384602653)) (node (lf 35738221977629) (lf 74775380885512) (lf 35738221977629) (lf 35738221977629)) (node (lf 59930162274341) (lf 999907975236206624) (lf 59930162274341) (lf 59930162274341)) (lf 3260741)) (node (node (lf 8412526037914533249156) (lf 806222408020246540) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115691421873) (lf 6493992581253686394892) (lf 106115691421873) (lf 106115691421873)) (node (lf 1639378441399468076) (lf 990900778263347270) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3219847))) (node (node (node (lf 4764803079) (lf 1135043458626453624) (lf 4764803079) (lf 4764803079)) (node (lf 61027123585039) (lf 84665818152986) (lf 61027123585039) (lf 61027123585039)) (node (lf 1744981) (lf 8781641049076476379150) (lf 1744981) (lf 1744981)) (lf 16980599003)) (node (node (lf 10403111059) (lf 10469572636) (lf 10403111059) (lf 10403111059)) (node (lf 1466535) (lf 130853897240686) (lf 1466535) (lf 1466535)) (node (lf 139103322218653) (lf 130856782774366) (lf 139103322218653) (lf 139103322218653)) (lf 3260685)) (node (node (lf 34636831121423) (lf 136352327729216) (lf 34636831121423) (lf 34636831121423)) (node (lf 106115557187741) (lf 8191237149027105013768) (lf 106115557187741) (lf 106115557187741)) (node (lf 15369543845) (lf 8707655926492527198244) (lf 15369543845) (lf 15369543845)) (lf 3490133)) (node (node (lf 26940786647049) (lf 98415686975500) (lf 26940786647049) (lf 26940786647049)) (node (lf 11953868501719538221060) (lf 8117414146134136815628) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1144045712696983758) (lf 1179715))) (node (node (node (lf 40134926082057) (lf 98965710766132) (lf 40134926082057) (lf 40134926082057)) (node (lf 35737416622121) (lf 108856349188128) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967038151) (lf 11811553312) (lf 14967038151) (lf 14967038151)) (lf 139105067180253)) (node (node (lf 31338296188937) (lf 123155906297886) (lf 31338296188937) (lf 31338296188937)) (node (lf 3825541145) (lf 639585916024897544) (lf 3825541145) (lf 3825541145)) (node (lf 123710025195735) (lf 8191246166121964421146) (lf 123710025195735) (lf 123710025195735)) (lf 3178785)) (node (node (lf 53328528793629) (lf 135800021213210) (lf 53328528793629) (lf 53328528793629)) (node (lf 139100905906333) (lf 1071931486695702536) (lf 139100905906333) (lf 139100905906333)) (node (lf 15504023721) (lf 7231970450385677025328) (lf 15504023721) (lf 15504023721)) (lf 3375461)) (node (node (lf 11879653513) (lf 98415821193230) (lf 11879653513) (lf 11879653513)) (node (lf 1035945575395639430) (lf 990868892426141708) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 2023603) (lf 1026927928699289640)))) (node (node (node (node (lf 548883) (lf 1144021520219095098) (lf 548883) (lf 548883)) (node (lf 59927477723149) (lf 12617441340) (lf 59927477723149) (lf 59927477723149)) (node (lf 7449862223) (lf 7231817309306648477710) (lf 7449862223) (lf 7449862223)) (lf 16712114389)) (node (node (lf 94567664820356) (lf 95667712540696) (lf 94567664820356) (lf 94567664820356)) (node (lf 434227) (lf 990882084149420068) (lf 434227) (lf 434227)) (node (lf 6241869851) (lf 108863462883376) (lf 6241869851) (lf 6241869851)) (lf 1148553160883421374)) (node (node (lf 981886983952629915) (lf 9298023798844391161900) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9224227824150620029082) (lf 9127854088) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843423) (lf 882808885621522464) (lf 1843423) (lf 1843423)) (lf 3473719)) (node (node (lf 55528357437477) (lf 891787500996575240) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819226783) (lf 8117261023746805940236) (lf 12819226783) (lf 12819226783)) (node (lf 16846282987) (lf 8707755023276515573828) (lf 16846282987) (lf 16846282987)) (lf 3482023))) (node (node (node (lf 4630585349) (lf 15033983072) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577741) (lf 15838576691) (lf 130304007577741) (lf 130304007577741)) (node (lf 1687696) (lf 8191093037137563779086) (lf 1687696) (lf 1687696)) (lf 2023639)) (node (node (lf 79724190736521) (lf 9297933718055750565916) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002857885867424759972) (lf 107764153057348) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 51133398294557) (lf 130855037943876) (lf 51133398294557) (lf 51133398294557)) (lf 3227907)) (node (node (lf 121508719730843) (lf 9298023806540972556346) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723839311901) (lf 8117306057544056471560) (lf 68723839311901) (lf 68723839311901)) (node (lf 13134604257418382180388) (lf 999920069864292384) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3211591)) (node (node (lf 6912548903) (lf 98415686189068) (lf 6912548903) (lf 6912548903)) (node (lf 106115624304816) (lf 8707601870102859120652) (lf 106115624304816) (lf 106115624304816)) (node (lf 138554371817644) (lf 8707863122861712195676) (lf 138554371817644) (lf 138554371817644)) (lf 3383707))) (node (node (node (lf 9597689991) (lf 10470162460) (lf 9597689991) (lf 9597689991)) (node (lf 16040468655) (lf 999883787658313754) (lf 16040468655) (lf 16040468655)) (node (lf 14832804051) (lf 10335027226) (lf 14832804051) (lf 14832804051)) (lf 17114816699)) (node (node (lf 2080579607) (lf 139648446742556) (lf 2080579607) (lf 2080579607)) (node (lf 2023615) (lf 630578716770140168) (lf 2023615) (lf 2023615)) (node (lf 1135028616763703452) (lf 15972958318) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3211535)) (node (node (lf 52228882882575) (lf 16643981384) (lf 52228882882575) (lf 52228882882575)) (node (lf 103916399599773) (lf 8707754990291166740488) (lf 103916399599773) (lf 103916399599773)) (node (lf 134705543946405) (lf 8191237164420267802660) (lf 134705543946405) (lf 134705543946405)) (lf 3178845)) (node (node (lf 10920724715757726105608) (lf 9530433550) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 125358554259650) (lf 8191237151226128269324) (lf 125358554259650) (lf 125358554259650)) (lf 1144045712428351662) (lf 1144021517937393688))) (node (node (node (lf 684626317392527492) (lf 1135012668878323776) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1369129474381430828) (lf 135804450734112) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 15101255893) (lf 14764703776) (lf 15101255893) (lf 15101255893)) (lf 139104664527037)) (node (node (lf 12416393353) (lf 105564391079976) (lf 12416393353) (lf 12416393353)) (node (lf 12416622761) (lf 8117206978352254140424) (lf 12416622761) (lf 12416622761)) (node (lf 140202833862815) (lf 1071941382300352538) (lf 140202833862815) (lf 140202833862815)) (lf 3227941)) (node (node (lf 35736342732825) (lf 1112466082901360648) (lf 35736342732825) (lf 35736342732825)) (node (lf 9298010295745849426076) (lf 639588121490604044) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 136354878750888) (lf 8191237171017337569328) (lf 136354878750888) (lf 136354878750888)) (lf 3359079)) (node (node (lf 12550791331) (lf 12013748250) (lf 12550791331) (lf 12550791331)) (node (lf 745551) (lf 1062926486464200716) (lf 745551) (lf 745551)) (lf 1859795) (lf 107213927022636)))) (node (node (node (node (lf 1335429) (lf 1008913531800387648) (lf 1335429) (lf 1335429)) (node (lf 15906250925) (lf 13154312260) (lf 15906250925) (lf 15906250925)) (node (lf 1827023) (lf 792711602964267022) (lf 1827023) (lf 1827023)) (lf 16980549813)) (node (node (lf 9961448981879698046982) (lf 136349643374616) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1482931) (lf 999897534573559844) (lf 1482931) (lf 1482931)) (node (lf 14967087323) (lf 130853695766576) (lf 14967087323) (lf 14967087323)) (lf 70927023841345)) (node (node (lf 18143888236557) (lf 123156845821996) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738222026781) (lf 693629117995892744) (lf 35738222026781) (lf 35738222026781)) (node (lf 6778806307) (lf 1071960072789655584) (lf 6778806307) (lf 6778806307)) (lf 3277117)) (node (node (lf 88255274414894044227608610) (lf 999897532694511624) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 35738356162593) (lf 846753699786391564) (lf 35738356162593) (lf 35738356162593)) (node (lf 1941613) (lf 8707854102468317904964) (lf 1941613) (lf 1941613)) (lf 3506547))) (node (node (node (lf 9463472261) (lf 15302418532) (lf 9463472261) (lf 9463472261)) (node (lf 130304812884109) (lf 15972810803) (lf 130304812884109) (lf 130304812884109)) (node (lf 5839167571) (lf 8117360104038119899150) (lf 5839167571) (lf 5839167571)) (lf 8523849851)) (node (node (lf 97316510998665) (lf 7084360458003596869660) (lf 97316510998665) (lf 97316510998665)) (node (lf 417831) (lf 120958292590684) (lf 417831) (lf 417831)) (node (lf 12839366271999406669852) (lf 129755660517446) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3383707)) (node (node (lf 120958896808090) (lf 116561118134336) (lf 120958896808090) (lf 120958896808090)) (node (lf 68723570745373) (lf 7231916385199915925512) (lf 68723570745373) (lf 68723570745373)) (node (lf 130307497681093) (lf 1071978764487606304) (lf 130307497681093) (lf 130307497681093)) (lf 3490121)) (node (node (lf 11745419427) (lf 891811141905858572) (lf 11745419427) (lf 11745419427)) (node (lf 565315) (lf 7231916387398939181068) (lf 565315) (lf 565315)) (node (lf 69826438324271) (lf 1062970466929311836) (lf 69826438324271) (lf 69826438324271)) (lf 3277185))) (node (node (node (lf 10134610055) (lf 864777999537930270) (lf 10134610055) (lf 10134610055)) (node (lf 16040452263) (lf 90167939727392) (lf 16040452263) (lf 16040452263)) (node (lf 16443416773) (lf 107762474844186) (lf 16443416773) (lf 16443416773)) (lf 2072701)) (node (node (lf 10671562903) (lf 7084324430306089467934) (lf 10671562903) (lf 10671562903)) (node (lf 9076653869361316282518) (lf 7305541231908302716936) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825498701911) (lf 8191093043734633545754) (lf 69825498701911) (lf 69825498701911)) (lf 3326223)) (node (node (lf 122608365592719) (lf 123159664394326) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557138589) (lf 8707854069482969071624) (lf 106115557138589) (lf 106115557138589)) (node (lf 13208400238163494748198) (lf 8191345250811324891172) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3342685)) (node (node (lf 11879653543) (lf 1112479277443743758) (lf 11879653543) (lf 11879653543)) (node (lf 1630279) (lf 8117459182130410602508) (lf 1630279) (lf 1630279)) (lf 811059) (lf 1026927927893983260))) (node (node (node (lf 756688309946753156) (lf 139647641436232) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 106114751783081) (lf 135805524607008) (lf 106114751783081) (lf 106114751783081)) (node (lf 16711950549) (lf 1048608) (lf 16711950549) (lf 16711950549)) (lf 1139548161054703804)) (node (node (lf 50029859676187) (lf 136350717116456) (lf 50029859676187) (lf 50029859676187)) (node (lf 12953526425) (lf 639585922467348488) (lf 12953526425) (lf 12953526425)) (node (lf 8265145767599913156766) (lf 891802890870751264) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3178801)) (node (node (lf 10625756950164884652056) (lf 16577003528) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8523358271) (lf 96766418878476) (lf 8523358271) (lf 8523358271)) (node (lf 16644866216) (lf 8191345257408394657840) (lf 16644866216) (lf 16644866216)) (lf 3391851)) (node (node (lf 128655344107682) (lf 974880) (lf 128655344107682) (lf 128655344107682)) (node (lf 12175328519692063621130) (lf 90169483231246) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 8389599349) (lf 1135014320024813612))))) (node (node (node (node (node (lf 155653) (lf 954870335466537012) (lf 155653) (lf 155653)) (node (lf 59926672416805) (lf 16577232932) (lf 59926672416805) (lf 59926672416805)) (node (lf 1925315) (lf 120955809267726) (lf 1925315) (lf 1925315)) (lf 8389566549)) (node (node (lf 1206980094170578948) (lf 5829873772398985314328) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 106114751733905) (lf 16576938016) (lf 106114751733905) (lf 106114751733905)) (node (lf 123159665344664) (lf 120957285662756) (lf 123159665344664) (lf 123159665344664)) (lf 70927023726687)) (node (node (lf 85232590957988797898440714) (lf 9372080988917983051816) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 11585104751533025091634) (lf 103363220307976) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1843297) (lf 90168543707168) (lf 1843297) (lf 1843297)) (lf 3326257)) (node (node (lf 1351843) (lf 738665109102297096) (lf 1351843) (lf 1351843)) (node (lf 12953575611) (lf 122055186694156) (lf 12953575611) (lf 12953575611)) (node (lf 8255299691) (lf 8781713125362212110384) (lf 8255299691) (lf 8255299691)) (lf 3309933))) (node (node (node (lf 1335443) (lf 1597512) (lf 1335443) (lf 1335443)) (node (lf 15906349229) (lf 14764703795) (lf 15906349229) (lf 15906349229)) (node (lf 13893165199) (lf 999877188910317582) (lf 13893165199) (lf 13893165199)) (lf 991351)) (node (node (lf 96217938927759) (lf 8264852999531353325596) (lf 96217938927759) (lf 96217938927759)) (node (lf 93091568025198314593337380) (lf 882803945067020336) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16846151899) (lf 122058407919676) (lf 16846151899) (lf 16846151899)) (lf 70926889590849)) (node (node (lf 51131384569883) (lf 105564793733166) (lf 51131384569883) (lf 51131384569883)) (node (lf 33539064438813) (lf 990866690986475528) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876069) (lf 1071964470836232224) (lf 1876069) (lf 1876069)) (lf 3178821)) (node (node (lf 6641602578041397330052) (lf 98415418540040) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35737953509409) (lf 1062926485121400844) (lf 35737953509409) (lf 35737953509409)) (node (lf 1639370194860933164) (lf 8191345269503022563398) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3473785))) (node (node (node (lf 13221798021) (lf 16913031292) (lf 13221798021) (lf 13221798021)) (node (lf 34637904994319) (lf 1466496) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698602707) (lf 882783600880680974) (lf 14698602707) (lf 14698602707)) (lf 8255266875)) (node (node (lf 1204243) (lf 8412580074508629049372) (lf 1204243) (lf 1204243)) (node (lf 1515671) (lf 122057804218462) (lf 1515671) (lf 1515671)) (node (lf 139103053766813) (lf 130856648556636) (lf 139103053766813) (lf 139103053766813)) (lf 3178765)) (node (node (lf 52229017165851) (lf 9371954901322555981888) (lf 52229017165851) (lf 52229017165851)) (node (lf 95509714830349899516968988) (lf 8781442887394336833544) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15906676901) (lf 6936768495413189017636) (lf 15906676901) (lf 15906676901)) (lf 3293515)) (node (node (lf 22542605918217) (lf 1112518859728715788) (lf 22542605918217) (lf 22542605918217)) (node (lf 1859779) (lf 8781442889593360089100) (lf 1859779) (lf 1859779)) (lf 140203773485287) (lf 13087408200))) (node (node (node (lf 7305658333200028598407) (lf 864785696119324716) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8781505959783715618958) (lf 103362079457312) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12618104419007622332438) (lf 130852219371546) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 68726792364093)) (node (node (lf 14429642887) (lf 864777994706092062) (lf 14429642887) (lf 14429642887)) (node (lf 8120639541) (lf 630578723212591112) (lf 8120639541) (lf 8120639541)) (node (lf 105785658228184424664186958) (lf 8191237158922709663770) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3195163)) (node (node (lf 999903581552427150) (lf 139654620758136) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 103915996946589) (lf 999873892657643528) (lf 103915996946589) (lf 103915996946589)) (node (lf 131407143526599) (lf 999889285820432420) (lf 131407143526599) (lf 131407143526599)) (lf 3318163)) (node (node (lf 11342749833) (lf 999897533097164814) (lf 11342749833) (lf 11342749833)) (node (lf 1035945575865442498) (lf 8191345237617185357836) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 2007251) (lf 13087522846)))) (node (node (node (node (lf 286727) (lf 1144021519816441908) (lf 286727) (lf 286727)) (node (lf 33538124849165) (lf 16577331248) (lf 33538124849165) (lf 33538124849165)) (node (lf 6375989319) (lf 9530507278) (lf 6375989319) (lf 6375989319)) (lf 7852433461)) (node (node (lf 86321394720901) (lf 8264852997332330070040) (lf 86321394720901) (lf 86321394720901)) (node (lf 864788446912512144) (lf 846775147242684452) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 1794139) (lf 11006902308) (lf 1794139) (lf 1794139)) (lf 1148555360443678942)) (node (node (lf 120409073901723) (lf 7084387488397454164012) (lf 120409073901723) (lf 120409073901723)) (node (lf 138001394393243) (lf 122054918258696) (lf 138001394393243) (lf 138001394393243)) (node (lf 70925010313249) (lf 999895880608120864) (lf 70925010313249) (lf 70925010313249)) (lf 3522869)) (node (node (lf 1351717) (lf 846751500763291656) (lf 1351717) (lf 1351717)) (node (lf 12819325103) (lf 693631310576697356) (lf 12819325103) (lf 12819325103)) (node (lf 16846266603) (lf 8781641074365243818044) (lf 16846266603) (lf 16846266603)) (lf 3285391))) (node (node (node (lf 1089541) (lf 1144030866671910996) (lf 1089541) (lf 1089541)) (node (lf 130304007577765) (lf 14898937907) (lf 130304007577765) (lf 130304007577765)) (node (lf 15101190289) (lf 6936714440123032567822) (lf 15101190289) (lf 15101190289)) (lf 2040055)) (node (node (lf 927837190414786694) (lf 6641602571436743295004) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 134702591025317) (lf 990895278289027123) (lf 134702591025317) (lf 134702591025317)) (node (lf 9224371956933029675162) (lf 120959433146436) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 14167680481138641207360)) (node (node (lf 51131384569869) (lf 105565196386356) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311925) (lf 6493992579054663139336) (lf 68723839311925) (lf 68723839311925)) (node (lf 13134604257418382426148) (lf 1062958370958917664) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3293509)) (node (node (lf 8412526040113556504708) (lf 12013633548) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557171377) (lf 6936714439023520940044) (lf 106115557171377) (lf 106115557171377)) (node (lf 139104127590573) (lf 8781650087062056714310) (lf 139104127590573) (lf 139104127590573)) (lf 3375485))) (node (node (node (lf 1543626759) (lf 1144052856904466556) (lf 1543626759) (lf 1543626759)) (node (lf 11879702695) (lf 738675004706947098) (lf 11879702695) (lf 11879702695)) (node (lf 51132995625029) (lf 990869991937769486) (lf 51132995625029) (lf 51132995625029)) (lf 16980598971)) (node (node (lf 14161207443) (lf 123155772080156) (lf 14161207443) (lf 14161207443)) (node (lf 1466519) (lf 5239505895649074839560) (lf 1466519) (lf 1466519)) (node (lf 1135030266232520916) (lf 14899216478) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3293453)) (node (node (lf 52229017165839) (lf 138551351017536) (lf 52229017165839) (lf 52229017165839)) (node (lf 139101174472891) (lf 882780302345797640) (lf 139101174472891) (lf 139101174472891)) (node (lf 134706081079493) (lf 8781442902787499622436) (lf 134706081079493) (lf 134706081079493)) (lf 3359063)) (node (node (lf 31338833158153) (lf 135799082319884) (lf 31338833158153) (lf 31338833158153)) (node (lf 11953940559313576148996) (lf 8707709956493916209164) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1144045712696983726) (lf 1597584))) (node (node (node (lf 9740061028098481635332) (lf 105562780532800) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 35737416605737) (lf 108863664209952) (lf 35737416605737) (lf 35737416605737)) (node (lf 14967038103) (lf 12616957984) (lf 14967038103) (lf 14967038103)) (lf 139105067180221)) (node (node (lf 1261038684137005078) (lf 9371954882630858309662) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 8120639529) (lf 6051171642093026263048) (lf 8120639529) (lf 8120639529)) (node (lf 140202833862875) (lf 8781650062872800903194) (lf 140202833862875) (lf 140202833862875)) (lf 3211553)) (node (node (lf 35736342749209) (lf 16576307232) (lf 35736342749209) (lf 35736342749209)) (node (lf 7084401006900703232156) (lf 78074720927756) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16711999657) (lf 8707709976285125509168) (lf 16711999657) (lf 16711999657)) (lf 3391845)) (node (node (lf 6789194545579406164104) (lf 78073916481550) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 40136939708425) (lf 8707863078881247084556) (lf 40136939708425) (lf 40136939708425)) (lf 2056419) (lf 13087604776)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107215269199936) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879686309) (lf 16577429564) (lf 11879686309) (lf 11879686309)) (node (lf 6375989263) (lf 8707556835206096961550) (lf 6375989263) (lf 6375989263)) (lf 16712114357)) (node (node (lf 94568470151309) (lf 8265006119719660945432) (lf 94568470151309) (lf 94568470151309)) (node (lf 483379) (lf 990890335318802468) (lf 483379) (lf 483379)) (node (lf 6376087635) (lf 120958090969136) (lf 6376087635) (lf 6376087635)) (lf 9408965512754617893054)) (node (node (lf 981886983818403986) (lf 11543314476) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1548349) (lf 8117261021547782684680) (lf 1548349) (lf 1548349)) (node (lf 1843421) (lf 891816085010481184) (lf 1843421) (lf 1843421)) (lf 3506487)) (node (node (lf 55528894308389) (lf 990866690986631176) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325167) (lf 8191048000041778364428) (lf 17114325167) (lf 17114325167)) (node (lf 1958123) (lf 8781541999571487998020) (lf 1958123) (lf 1958123)) (lf 3359091))) (node (node (node (lf 2483134469) (lf 1135030259721961539) (lf 2483134469) (lf 2483134469)) (node (lf 103915460010125) (lf 15839158380) (lf 103915460010125) (lf 103915460010125)) (node (lf 15034073232) (lf 8707601871202370748430) (lf 15034073232) (lf 15034073232)) (lf 1693419988264583224)) (node (node (lf 9731956877) (lf 9371720694350722990108) (lf 9731956877) (lf 9731956877)) (node (lf 1098981675520925874) (lf 990900781685899334) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 53332555767837) (lf 13154385988) (lf 53332555767837) (lf 53332555767837)) (lf 3252619)) (node (node (lf 121508719730829) (lf 1008911876090298432) (lf 121508719730829) (lf 121508719730829)) (node (lf 33538661785629) (lf 8191093033839028895752) (lf 33538661785629) (lf 33538661785629)) (node (lf 15906676963) (lf 1062970465587003424) (lf 15906676963) (lf 15906676963)) (lf 3227975)) (node (node (lf 11342766243) (lf 135799081533452) (lf 11342766243) (lf 11342766243)) (node (lf 106115624272048) (lf 8781388846397831544844) (lf 106115624272048) (lf 106115624272048)) (node (lf 1135037413930598572) (lf 8781650099156684619868) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3441023))) (node (node (node (lf 10134560903) (lf 756691608480841758) (lf 10134560903) (lf 10134560903)) (node (lf 131403519221927) (lf 135800021843994) (lf 131403519221927) (lf 131403519221927)) (node (lf 14295916741) (lf 90170288537626) (lf 14295916741) (lf 14295916741)) (lf 16846250171)) (node (node (lf 5838675991) (lf 6346436652957855711262) (lf 5838675991) (lf 5838675991)) (node (lf 1368215) (lf 6051162634893771505672) (lf 1368215) (lf 1368215)) (node (lf 1135030266232471708) (lf 846761396367786010) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3244303)) (node (node (lf 122606218076311) (lf 16912449608) (lf 122606218076311) (lf 122606218076311)) (node (lf 139100906021037) (lf 8781541966586139164680) (lf 139100906021037) (lf 139100906021037)) (node (lf 9003074083391570215076) (lf 8707745998485074772004) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3195229)) (node (node (lf 10920724719606218145800) (lf 16577052686) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 116561454579844) (lf 8707745985290935238668) (lf 116561454579844) (lf 116561454579844)) (lf 9372022478413690945710) (lf 878307490923020316))) (node (node (node (lf 756683911430455428) (lf 123154966773832) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1369129474381430824) (lf 122057803939872) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14430150809) (lf 14898937888) (lf 14430150809) (lf 14430150809)) (lf 139104664395965)) (node (node (lf 101165338640520) (lf 9150593959243499175976) (lf 101165338640520) (lf 101165338640520)) (node (lf 12416622745) (lf 8190993954647226564616) (lf 12416622745) (lf 12416622745)) (node (lf 140202699612319) (lf 792723697592205344) (lf 140202699612319) (lf 140202699612319)) (lf 3309861)) (node (node (lf 53328528777241) (lf 806222407751811080) (lf 53328528777241) (lf 53328528777241)) (node (lf 9298023808193998979228) (lf 84671790792716) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15436906664) (lf 8707746005082144538672) (lf 15436906664) (lf 15436906664)) (lf 3408231)) (node (node (lf 102266259734690) (lf 10335739930) (lf 102266259734690) (lf 102266259734690)) (node (lf 876623) (lf 1071933685718958092) (lf 876623) (lf 876623)) (lf 1859763) (lf 954870334929666092)))) (node (node (node (node (lf 1597573) (lf 1026927930309902400) (lf 1597573) (lf 1597573)) (node (lf 12684992677) (lf 16577495108) (lf 12684992677) (lf 12684992677)) (node (lf 1958095) (lf 846754799298019342) (lf 1958095) (lf 1958095)) (lf 16443547861)) (node (node (lf 9961593097067773902854) (lf 138548666662936) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1532083) (lf 1112511164757819428) (lf 1532083) (lf 1532083)) (node (lf 14832853203) (lf 11812208688) (lf 14832853203) (lf 14832853203)) (lf 70927023808609)) (node (node (lf 33537319477275) (lf 9371954890327439704108) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723839311931) (lf 738665108095631368) (lf 68723839311931) (lf 68723839311931)) (node (lf 7181492323) (lf 891820483057057824) (lf 7181492323) (lf 7181492323)) (lf 3309885)) (node (node (lf 88255274378863047984037892) (lf 1112511162878771208) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 70922862583857) (lf 882782497342226444) (lf 70922862583857) (lf 70922862583857)) (node (lf 68726792478821) (lf 8781641078763290329156) (lf 68726792478821) (lf 68726792478821)) (lf 3252619))) (node (node (node (lf 11074084997) (lf 1144039662764933220) (lf 11074084997) (lf 11074084997)) (node (lf 8707709976289488437388) (lf 15973376110) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107603027) (lf 8191147080333092323342) (lf 6107603027) (lf 6107603027)) (lf 8389615723)) (node (node (lf 9731940489) (lf 7084387479601361141788) (lf 9731940489) (lf 9731940489)) (node (lf 93696104730989123072213014) (lf 1062971569863491678) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839492374438441861148) (lf 130855172161606) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3178761)) (node (node (lf 990895282651873420) (lf 9371900858127027437632) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 95507501207548606221221916) (lf 7305703361494888349704) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 130307497681061) (lf 122054381387808) (lf 130307497681061) (lf 130307497681061)) (lf 3162443)) (node (node (lf 11745419399) (lf 990890333708189708) (lf 11745419399) (lf 11745419399)) (node (lf 581699) (lf 7305703363693911605260) (lf 581699) (lf 581699)) (node (lf 13503584176538450182222) (lf 1071977666184069212) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3309953))) (node (node (node (lf 11208351879) (lf 1008893187614048286) (lf 11208351879) (lf 11208351879)) (node (lf 12819226767) (lf 96760446189600) (lf 12819226767) (lf 12819226767)) (node (lf 1098999269653364932) (lf 108861986488346) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 68727732019293)) (node (node (lf 10268893319) (lf 7895981169550786134046) (lf 10268893319) (lf 10268893319)) (node (lf 1515577) (lf 8117197971152999383048) (lf 1515577) (lf 1515577)) (node (lf 53332690001951) (lf 738675009874329626) (lf 53332690001951) (lf 53332690001951)) (lf 3391763)) (node (node (lf 855771350710796430) (lf 136354475212896) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 139101174472885) (lf 8781641045777941495816) (lf 139101174472885) (lf 139101174472885)) (node (lf 16040911075) (lf 8707854084876131860516) (lf 16040911075) (lf 16040911075)) (lf 3162463)) (node (node (lf 97318121808009) (lf 846775145766289422) (lf 97318121808009) (lf 97318121808009)) (node (lf 56630687899719) (lf 8191246158425383026700) (lf 56630687899719) (lf 56630687899719)) (lf 111830139851395718072385586) (lf 13087506460))) (node (node (node (lf 106507) (lf 1144037460319125600) (lf 106507) (lf 106507)) (node (lf 97318524493969) (lf 130853897093152) (lf 97318524493969) (lf 97318524493969)) (node (lf 15101239449) (lf 96768029491236) (lf 15101239449) (lf 15101239449)) (lf 1139548161054572732)) (node (node (lf 32437673615379) (lf 138549740404776) (lf 32437673615379) (lf 32437673615379)) (node (lf 16711688377) (lf 84671522357256) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918371161194654) (lf 990882084149297184) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3211569)) (node (node (lf 10625756967207516225564) (lf 806229004821676040) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4228341807) (lf 103363488743436) (lf 4228341807) (lf 4228341807)) (node (lf 1925227) (lf 8707854091473201627184) (lf 1925227) (lf 1925227)) (lf 3178861)) (node (node (lf 128655344124066) (lf 2023456) (lf 128655344124066) (lf 128655344124066)) (node (lf 1695939) (lf 96766553096206) (lf 1695939) (lf 1695939)) (lf 8121131109) (lf 954870335063883822))))) (node (node (node (node (node (lf 286725) (lf 1026927929504596020) (lf 286725) (lf 286725)) (node (lf 33538393350157) (lf 11811577904) (lf 33538393350157) (lf 33538393350157)) (node (lf 1925339) (lf 122055320911886) (lf 1925339) (lf 1925339)) (lf 8389566517)) (node (node (lf 1206988890263601156) (lf 7084252369413516525592) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 864788446912544936) (lf 792723697793630244) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1117015867253227672) (lf 122056797306916) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 115457138711704186634747966)) (node (node (lf 102815008792731) (lf 6862999537914772619308) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819341499) (lf 107761266884616) (lf 12819341499) (lf 12819341499)) (node (lf 70925010329693) (lf 882802288551657504) (lf 70925010329693) (lf 70925010329693)) (lf 3375413)) (node (node (lf 15235063971) (lf 806234502379896840) (lf 15235063971) (lf 15235063971)) (node (lf 12953575599) (lf 129751768203276) (lf 12953575599) (lf 12953575599)) (node (lf 13355992209000642732130) (lf 8117450201319434911804) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3342701))) (node (node (node (lf 1597587) (lf 139651063988296) (lf 1597587) (lf 1597587)) (node (lf 15906218125) (lf 14765416540) (lf 15906218125) (lf 15906218125)) (node (lf 16040845519) (lf 1062927584633028622) (lf 16040845519) (lf 16040845519)) (lf 1040503)) (node (node (lf 113810124972175) (lf 86871887822876) (lf 113810124972175) (lf 113810124972175)) (node (lf 11363716799950966136882) (lf 1112496871911751728) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14967070875) (lf 129754989428796) (lf 14967070875) (lf 14967070875)) (lf 70926889394241)) (node (node (lf 33537319477261) (lf 11677532206) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570860077) (lf 999873890375434248) (lf 68723570860077) (lf 68723570860077)) (node (lf 59930162520133) (lf 107760730013728) (lf 59930162520133) (lf 59930162520133)) (lf 3195205)) (node (node (lf 8412526040113757855906) (lf 74775381598216) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 70922862469153) (lf 1071933684510359564) (lf 70922862469153) (lf 70922862469153)) (node (lf 1639378441399517228) (lf 8707854103567829532742) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3506553))) (node (node (node (lf 1105927) (lf 17046683659) (lf 1105927) (lf 1105927)) (node (lf 61026184060943) (lf 1048695) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430134419) (lf 891790800135438350) (lf 14430134419) (lf 14430134419)) (lf 17114833147)) (node (node (lf 5570256915) (lf 105563585773596) (lf 5570256915) (lf 5570256915)) (node (lf 2023609) (lf 135804585246814) (lf 2023609) (lf 2023609)) (node (lf 139103322218709) (lf 14764998748) (lf 139103322218709) (lf 139103322218709)) (lf 3195149)) (node (node (lf 18144022421519) (lf 125357211287616) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115557187765) (lf 8117414143935113560072) (lf 106115557187765) (lf 106115557187765)) (node (lf 16443547845) (lf 8117360116132747804708) (lf 16443547845) (lf 16443547845)) (lf 3342667)) (node (node (lf 26940786663433) (lf 1071955127001006092) (lf 26940786663433) (lf 26940786663433)) (node (lf 1613893) (lf 792710508821479436) (lf 1613893) (lf 1613893)) (lf 140203773485231) (lf 116561319952468))) (node (node (node (lf 1122313) (lf 1026915282704957484) (lf 1122313) (lf 1122313)) (node (lf 1450033) (lf 107764152565792) (lf 1450033) (lf 1450033)) (node (lf 14967038163) (lf 10335813658) (lf 14967038163) (lf 14967038163)) (lf 114852675792889672658419772)) (node (node (lf 1253401) (lf 8265006123018195828766) (lf 1253401) (lf 1253401)) (node (lf 4362543145) (lf 78074452492296) (lf 4362543145) (lf 4362543145)) (node (lf 105784551419033653416149022) (lf 8781532969282489057306) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3277083)) (node (node (lf 18144022470681) (lf 139654889193596) (lf 18144022470681) (lf 18144022470681)) (node (lf 139100905971885) (lf 8781713103371979554824) (lf 139100905971885) (lf 139100905971885)) (node (lf 9076870067985174806694) (lf 8781713118765142343716) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342687)) (node (node (lf 101716705222793) (lf 1062947927880466446) (lf 101716705222793) (lf 101716705222793)) (node (lf 963883583311200390) (lf 8707854071681992327180) (lf 963883583311200390) (lf 963883583311200390)) (lf 2007219) (lf 1135014319085289502)))) (node (node (node (node (lf 548871) (lf 13087752250) (lf 548871) (lf 548871)) (node (lf 59927477723173) (lf 12616958003) (lf 59927477723173) (lf 59927477723173)) (node (lf 7449731143) (lf 6051225688587089690638) (lf 7449731143) (lf 7449731143)) (lf 16980582645)) (node (node (lf 95118293082253) (lf 86871619387416) (lf 95118293082253) (lf 95118293082253)) (node (lf 864788446778294416) (lf 882803944261713956) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 6376104027) (lf 103365904662576) (lf 6376104027) (lf 6376104027)) (lf 1148555360443678910)) (node (node (lf 837756402579759250) (lf 9297996777246626889772) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819325083) (lf 129751499767816) (lf 12819325083) (lf 12819325083)) (node (lf 15101321437) (lf 1062946276330831904) (lf 15101321437) (lf 15101321437)) (lf 3359031)) (node (node (lf 24741763391523) (lf 891787497708085256) (lf 24741763391523) (lf 24741763391523)) (node (lf 12819325087) (lf 6493947545257412608012) (lf 12819325087) (lf 12819325087)) (node (lf 1941739) (lf 8117459212916736180292) (lf 1941739) (lf 1941739)) (lf 3309935))) (node (node (node (lf 872488965) (lf 14362894422) (lf 872488965) (lf 872488965)) (node (lf 103915728511117) (lf 14899634270) (lf 103915728511117) (lf 103915728511117)) (node (lf 1835214) (lf 7231862345302922264590) (lf 1835214) (lf 1835214)) (lf 2089207)) (node (node (lf 927837191354318991) (lf 6862963500321660567580) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 134702859460773) (lf 999902477677985843) (lf 134702859460773) (lf 134702859460773)) (node (lf 1810525) (lf 122058944790596) (lf 1810525) (lf 1810525)) (lf 3162371)) (node (node (lf 103914386186381) (lf 9298023803242437673012) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738221912093) (lf 6936714436824497684488) (lf 35738221912093) (lf 35738221912093)) (node (lf 13134568224772871192612) (lf 1071965570347876384) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3342661)) (node (node (lf 8412526040113757855876) (lf 16577036300) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 869299194305118384) (lf 8117306059743079727116) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 138554371817700) (lf 999907977518104646) (lf 138554371817700) (lf 138554371817700)) (lf 3391869))) (node (node (node (lf 2617368583) (lf 864774701003046936) (lf 2617368583) (lf 2617368583)) (node (lf 12819243183) (lf 846761396367941658) (lf 12819243183) (lf 12819243183)) (node (lf 64327672045637) (lf 999877191192526862) (lf 64327672045637) (lf 64327672045637)) (lf 17114816747)) (node (node (lf 14161240211) (lf 136349911810076) (lf 14161240211) (lf 14161240211)) (node (lf 1564839) (lf 76974940848136) (lf 1564839) (lf 1564839)) (node (lf 1008927827197329564) (lf 130857722298476) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3326221)) (node (node (lf 52231030448159) (lf 139650862661696) (lf 52231030448159) (lf 52231030448159)) (node (lf 103916399665309) (lf 8117459179931387346952) (lf 103916399665309) (lf 103916399665309)) (node (lf 134706081079461) (lf 8707709969688055742500) (lf 134706081079461) (lf 134706081079461)) (lf 3408215)) (node (node (lf 31339370061833) (lf 9529876494) (lf 31339370061833) (lf 31339370061833)) (node (lf 97926681115941660810297348) (lf 7305793435686459179020) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1076488969238724782) (lf 13087473688))) (node (node (node (lf 9740205143286557491204) (lf 1026926277821235264) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11215908654132681343016) (lf 120952453488672) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14430036119) (lf 13153894432) (lf 14430036119) (lf 14430036119)) (lf 139105067049149)) (node (node (lf 1261038683667218440) (lf 139648580960286) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 8120639513) (lf 6493893499862860808200) (lf 8120639513) (lf 8120639513)) (node (lf 140202833862871) (lf 999883788262293530) (lf 140202833862871) (lf 140202833862871)) (lf 3277089)) (node (node (lf 53328528793625) (lf 135802302988339) (lf 53328528793625) (lf 53328528793625)) (node (lf 9298023808194401697964) (lf 639588115048153100) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16711983273) (lf 7305793455477668479024) (lf 16711983273) (lf 16711983273)) (lf 3457381)) (node (node (lf 12550791341) (lf 135799216537614) (lf 12550791341) (lf 12550791341)) (node (lf 180324806475784) (lf 999876091680899084) (lf 180324806475784) (lf 180324806475784)) (lf 2056403) (lf 1144021519011135528)))) (node (node (node (node (lf 1106053) (lf 954870336271843392) (lf 1106053) (lf 1106053)) (node (lf 12685025453) (lf 13153894451) (lf 12685025453) (lf 12685025453)) (node (lf 7449731087) (lf 693632416530776078) (lf 7449731087) (lf 7449731087)) (lf 16980549861)) (node (node (lf 94568470126724) (lf 105563317338136) (lf 94568470126724) (lf 94568470126724)) (node (lf 417827) (lf 1112510065246175268) (lf 417827) (lf 417827)) (node (lf 8255168603) (lf 122057602613296) (lf 8255168603) (lf 8255168603)) (lf 70927023841401)) (node (node (lf 981886983952621714) (lf 1144008871808401452) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35738222026805) (lf 8191047997842755108872) (lf 35738222026805) (lf 35738222026805)) (node (lf 6913040483) (lf 990895278289027104) (lf 6913040483) (lf 6913040483)) (lf 3359035)) (node (node (lf 55528894341157) (lf 990890333439754248) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325151) (lf 693631317019148300) (lf 17114325151) (lf 17114325151)) (node (lf 1925347) (lf 891820486949388356) (lf 1925347) (lf 1925347)) (lf 3391859))) (node (node (node (lf 4630618117) (lf 1135030264486920288) (lf 4630618117) (lf 4630618117)) (node (lf 130304812884133) (lf 15838666860) (lf 130304812884133) (lf 130304812884133)) (node (lf 1835152) (lf 8781388847497343172622) (lf 1835152) (lf 1835152)) (lf 2040053)) (node (node (lf 9731956873) (lf 95667980976156) (lf 9731956873) (lf 9731956873)) (node (lf 1098979476296319140) (lf 999907980940656710) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 68725718556701) (lf 120959567364166) (lf 68725718556701) (lf 68725718556701)) (lf 3326211)) (node (node (lf 103364630364300) (lf 12885491776) (lf 103364630364300) (lf 103364630364300)) (node (lf 68723570810925) (lf 8781388844198808289288) (lf 68723570810925) (lf 68723570810925)) (node (lf 15369789637) (lf 1071977664975962144) (lf 15369789637) (lf 15369789637)) (lf 3342663)) (node (node (lf 11745435815) (lf 806234502648332300) (lf 11745435815) (lf 11745435815)) (node (lf 106115490054320) (lf 738667313292935180) (lf 106115490054320) (lf 106115490054320)) (node (lf 138554371768492) (lf 999920072146010204) (lf 138554371768492) (lf 138554371768492)) (lf 3539327))) (node (node (node (lf 11208302727) (lf 774706006990356510) (lf 11208302727) (lf 11208302727)) (node (lf 131404458762415) (lf 90163376324640) (lf 131404458762415) (lf 131404458762415)) (node (lf 14832804037) (lf 96767358402586) (lf 14832804037) (lf 14832804037)) (lf 16846119099)) (node (node (lf 5838725143) (lf 7084306415907579953182) (lf 5838725143) (lf 5838725143)) (node (lf 2023591) (lf 6493884492663606050824) (lf 2023591) (lf 2023591)) (node (lf 1826911) (lf 990876586591125530) (lf 1826911) (lf 1826911)) (lf 3260687)) (node (node (lf 122606218076303) (lf 17046683720) (lf 122606218076303) (lf 122606218076303)) (node (lf 139100906021021) (lf 891787501600555016) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892455) (lf 8191246171619522560036) (lf 1892455) (lf 1892455)) (lf 3277149)) (node (node (lf 92919941079177) (lf 98415820406798) (lf 92919941079177) (lf 92919941079177)) (node (lf 125357547602052) (lf 8781532961585907662860) (lf 125357547602052) (lf 125357547602052)) (lf 958563) (lf 107212853280796))) (node (node (node (lf 756688309476966532) (lf 125353990062152) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1369129474381414440) (lf 135804584968224) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 16711950551) (lf 15838576672) (lf 16711950551) (lf 16711950551)) (lf 139104127525053)) (node (node (lf 1269787) (lf 9298167911833444024360) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 8707502788712033533960) (lf 16711622837) (lf 16711622837)) (node (lf 140202699579551) (lf 846766893925957664) (lf 140202699579551) (lf 140202699579551)) (lf 3375401)) (node (node (lf 53330676293657) (lf 9127223304) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592315) (lf 9395503116) (lf 4362592315) (lf 4362592315)) (node (lf 136354878750888) (lf 8117459201921619902512) (lf 136354878750888) (lf 136354878750888)) (lf 3424615)) (node (node (lf 128654538801314) (lf 417824) (lf 128654538801314) (lf 128654538801314)) (node (lf 647179) (lf 84671925010446) (lf 647179) (lf 647179)) (lf 1728691) (lf 1026927928967725100)))) (node (node (node (node (lf 1204359) (lf 13087801408) (lf 1204359) (lf 1204359)) (node (lf 11611185293) (lf 13288128563) (lf 11611185293) (lf 11611185293)) (node (lf 1695887) (lf 882783596853854222) (lf 1695887) (lf 1695887)) (lf 16443547829)) (node (node (lf 9961593105863866925062) (lf 139648178307096) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1466531) (lf 98417297588260) (lf 1466531) (lf 1466531)) (node (lf 16846135515) (lf 107764756545596) (lf 16846135515) (lf 16846135515)) (lf 70927023808577)) (node (node (lf 51129505521691) (lf 136350985551916) (lf 51129505521691) (lf 51129505521691)) (node (lf 33539064504365) (lf 792708304429383688) (lf 33539064504365) (lf 33539064504365)) (node (lf 15504023779) (lf 990899676335603744) (lf 15504023779) (lf 15504023779)) (lf 3350935)) (node (node (lf 88255274414894044026257412) (lf 1071955126732570632) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 35738221944865) (lf 891789696731185164) (lf 35738221944865) (lf 35738221944865)) (node (lf 59930565189677) (lf 8781650085962545086532) (lf 59930565189677) (lf 59930565189677)) (lf 3375481))) (node (node (node (lf 13221568645) (lf 15436636262) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 15972884590) (lf 1433647) (lf 1433647)) (node (lf 5704933395) (lf 8117414147233648443406) (lf 5704933395) (lf 5704933395)) (lf 8389615675)) (node (node (lf 11879456909) (lf 864776895194464284) (lf 11879456909) (lf 11879456909)) (node (lf 1515699) (lf 1112518865231642718) (lf 1515699) (lf 1515699)) (node (lf 12839492372788973043740) (lf 13288603718) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3211529)) (node (node (lf 120958896808076) (lf 117660629778496) (lf 120958896808076) (lf 120958896808076)) (node (lf 95509714830349899919687708) (lf 8117360100739585015816) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 125909316706469) (lf 1071986461069115424) (lf 125909316706469) (lf 125909316706469)) (lf 3195211)) (node (node (lf 15503581351) (lf 999897532962947084) (lf 15503581351) (lf 15503581351)) (node (lf 1614019) (lf 8117360102938608271372) (lf 1614019) (lf 1614019)) (node (lf 13503516619794991923246) (lf 8781713150650979549278) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 107212853870620))) (node (node (node (lf 13355835527) (lf 10604380190) (lf 13355835527) (lf 13355835527)) (node (lf 16040583343) (lf 135801497583648) (lf 16040583343) (lf 16040583343)) (node (lf 1761367) (lf 120956614574106) (lf 1761367) (lf 1761367)) (lf 70926889492573)) (node (node (lf 10671546515) (lf 94568603549726) (lf 10671546515) (lf 10671546515)) (node (lf 4362543157) (lf 8190984947447971807240) (lf 4362543157) (lf 4362543157)) (node (lf 69825498701855) (lf 8191147086930162090010) (lf 69825498701855) (lf 69825498701855)) (lf 3490067)) (node (node (lf 999886538786652302) (lf 138553498501216) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115557073053) (lf 990866693402886152) (lf 106115557073053) (lf 106115557073053)) (node (lf 15504007367) (lf 8781641061171104284708) (lf 15504007367) (lf 15504007367)) (lf 3211615)) (node (node (lf 11879653541) (lf 882803942785318926) (lf 11879653541) (lf 11879653541)) (node (lf 98530627489893313900199942) (lf 8707754992490189996044) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2023669) (lf 1135014318951071772))) (node (node (node (lf 122891) (lf 15302000740) (lf 122891) (lf 122891)) (node (lf 106114751783057) (lf 8590352416) (lf 106114751783057) (lf 106114751783057)) (node (lf 16711852185) (lf 103365099356196) (lf 16711852185) (lf 16711852185)) (lf 1139548160517701820)) (node (node (lf 85231410240267290920763402) (lf 139649252048936) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416524441) (lf 9127067656) (lf 12416524441) (lf 12416524441)) (node (lf 9371954918371161129118) (lf 999889283538255904) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3244337)) (node (node (lf 10625756967207516209176) (lf 74770213502984) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 8523341883) (lf 107761535320076) (lf 8523341883) (lf 8523341883)) (node (lf 7449976939) (lf 8781641067768174051376) (lf 7449976939) (lf 7449976939)) (lf 3195245)) (node (node (lf 1417261) (lf 11006271524) (lf 1417261) (lf 1417261)) (node (lf 1794255) (lf 103363622961166) (lf 1794255) (lf 1794255)) (lf 8121131093) (lf 1026927929101942830))))))
set_option maxRecDepth 524288 in
private def p27709 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b4624f8ed09e5f15f40fd4ea5807a3a92734c4211cd13cb61ff84ce8f1f1d943c74f2b8a6e151c2fc4f298d0a1702793c037042214ac35a4f258c9a07ea78fc0551e3d3c8e0e08f218aae15d278fc05705b5379e751806f05d6379a71bce3703a13c7671485a49e3700ec04846c38e3e1b0a78cc45f01ce121203dc1eb00f301e400b807a87ab0efc22b804507a93c5e2ca825303ed3c5633284bc9e27012c75141af83c60b6a0d3c1af0036069a221c44309593b4624e85f88dcb1eac3724e4b8b2e3b423aace4b0ea939e62bd85790a3e159a671c3bf007e39e266ac3bf07a92e4666a8b9b1722047c5e54cd599aa046c0948ce299ab345c0918cd49e231afc363c7ab0d8d21ce1d3865f10e53c3e1e184089e1b144c2174f0b877e01141eb4d899b0e197c6c44dc9853a37223abc7570f1a1caa482c49b099d2406328869091ef240447b869d12093c2670e827299af097416d4313853a0e3c1894125824a049c08e812b17252e361308dc6824b335c09681251719335e5d0812119ad3c1e33288729e0b0fcc3318f038a1a12f2780c29d06253bfe130859503ed3bf61cf82729df716642fc4ef9830a07ea77bc59503f11c1638f87049deb11042fc47978f2e1772779ceab11913bc600f81169ddf00840d44eed811e244a76cc2610b2a3b62775cee50bf13ba636586ef02fd3b9e05e84309dcb0f142cb84089dc316647704ee380a602dc0554ee18b2e17e276fc2610f451bc638f86f09dbb10242c9c5930b2217e276dc39f02f93b660fe802101613b5e1df803f07ad3b56139817d047e05040584ed3804e1022768c18b03f93ae60208eb89d9f0f142fc4ecd8b2a3b2e10f867e9d9306140fa4ec7830a0692762c50709793b0e00c81149c57087c7154eb58082061475a4ec1816a38aa75fc4a7022d3af63c183410e371e3438d46cf8e3e1b3a75dc457099d3ae610f80968ddf1e343774e9f8b2a07f474f81f88f6b1eac3aa47a38b2a17423bbc7770f461ed275bc59508113ad610f81a49d6709842ca867e9d63186433d4eaf825612f2756c59503f93aae489808f10e53aa6017808687eb0fd474a4ea78c6618bc27c415b82b60e540584ea5830a00aa751c02f00e13a8618481128dcf1e343734e9f830a08f274ec18503f93a6e10e8e99830a06a274bc20b1d2b3a340434e938b4e3a4628087589d1f0a8414f802a9d1b375c2d3419983960662745c1c104ed39d613080ac8e071d943814dc3806e39d23c2c1b31b8514063b2878489fb14041ff84fc9d13100420384fa9c8318bc1c88e408d2318bc3484e8785360bd415a4e8580de1b4636887a90d791d1e3a383fa8d831e743604e83889613323bfc7ab0efd3a0624c8151020139fe16883b49cfb39cc0434e7b8da61c9e3d587269cf3115c1ea4e778dc61b1273ac085079639ce367871f0e5d39c616a815c8f671cd43ce86d48e2f1ecc38b4e6f8246316a736cc6f16fe046c62d4e6b8a6a17e2734c46b09f5399e22985f89ccb0e241da4e518c4a0b947284e5f872a173a3a6c6250bfe373c31a8e5f0e99379e0e8870d857a379c37b46b98d721c32153c293054d398e31786470d191d263d887489cc30a6c1ae82f10c360ad272fc7b30f3d396617686251cb11be63c986f89cbb185c33e4e5b8c36395a15cc29b057139660ea86350df21e4c3d24e5785360bc415a4e5582363162729c2ed0c4a0a4c30081911ca318d415287090f41058e1cb815c82bf057c16881629c9f05ec726c6c71c971eac3764e498bda19e2723c38b0769391628a84ce8f2b145426647798f261de235dc6bb0f2a1772721ce350dc11c263d887089c83194c348470f8d761c3c15e47738f661dca076c0ed057a379c3704e3f8252314a71ec61f056d38ee0d285549c73048c08d8c729aeb0a7431786530bf10ace14d82b2856f0a6c15b4d719aea197c6b8437d86fa18fe31f8305852a0c1271bc7730f661bda71ac7b30e991c86323868e8d03163c33fc18503ed0ac614d82b0876f1a042f0867e87530de41d482bd1bce1c821d9c3b705820eca719c94b12c61a6c4b24e3180860242717c46b07cd38b611c8e2b8082024a714c7810e531e743944e27859e0eba712c04307ad0fa61e083e89c47010c049422b8456024a710c0350406021c70fc2711c3b1b1c3d586fc9c3702ac056807500e6038c1c982ff1b95386612985ce8d6b021c36486b50e520f3270bc2f1076138563658e138f1a1d5a708c3bb0a560f32707c3bb0a5600e41e64e0d8c2e17e2705c58f081138262c484089c0f062c2fc4e05844e16c2396c72d0deb1d9437a4e03894617e2700c5890b6137fe123809e9bfb107c2194dfb894e10226eac0351baa021e03e80869bf302fc6fa4df78072072c1f6804b00e1027e03f809e9beb08640494df384a202b26f8c021003637be0f580749bdb12c42d44deb85f60ed2398c7a90e6137a615e87071bcf1ecc3874de583ba01d26f1c02900360f5a6f0c051013d377e20e84329b9b0e5c3238dcc9bbb1b146edc7a90da11b8e3d486e29bb31b943d586d29baf1e143b286cc9bab067436486f38f3a1bca6e9c41f0159374620084309b9f10ec2314dcd8c5e13cc3484dcb8c6206e416d4dc98722194c1894dc7885602c22e4c62f0b9237160df8566832f0b7c149819706520a920edc1e903b60b6a6e1c5170ab1) (q (ReplayFast.packedGroup 6 0x3b761e08edca063376c80c502f894e0592816c7810f0e1b043798705033a09dc006817300d940ae2c485d0a0531b6c3a34e7b806610441f68ea51cf60f327cec5951f39409e00680709e670fb40198f32a04b19347805021840a4082811c5431c4940862bf87131fd51cb6396819ca03f00840fb4f339bee14ac799501d8a3e17e27fbc4a51fed1c4e2808712a03700e429583d0a0330144208809ca02f0b540b2501589ce117c1f34edd88463b72809c2470141404620081fa8f33109402c83e90f320f9a807c0590ca537d601d8df49bff105c6ff500d82620242805c65f0a1a1302804c0a3047e07e2803c7410ea5401626884cf0c3219242fc472380be194e1e087228723194c1c8868ea00702ec800c23301253ffe2cc8f649ffb12ac254853b8a7615342fc4ffb9c260fea7fccf611faa1b6c3ad4ff78b3210227fac5bf0f1e1b627f9c1431d493fc62a581aa9beb02ec6fa4fef8086115c66a4fed882616fa7f5c52b1fc93fa628784cc9fcf1b3c0454fe58afe16927f1c0f301e20b6a7f0c4130e213e160c28f8499af096466b4f618a123d827efc6bf0d8e3b7a71bc2c102c11da624c81008e97016c02e82da8bbb1d2c2ee474f836638dc3b447498876118c22887490e9d1bde24981430dce04020eac70f0dee07527eec30f06221a3a7edc6ef0dad3f662a183d29faf018c16d4fd5882a053404e4f918b1e3e427e9c46708913f4602884110286046c7e7c09d1bba0212213c589084d3f36024806e9f633ec40424fcb8b2a109a7e4c1f703f606dc7e3c38d04c93f1628384b89f8707dc00d80969f8315842ba4fbf8472010404b4fbd844e025a7ddc203010d3ee60c585229f6f3ebc6f04fb5882a05440504fb3870e0eba73ac42b1ce93ec673983cc9f5f1b4c36380869f5b16347d5c58b0bf13ea630f82b89f4f06940d4854f05693e961f0823f0aae173a7d1c6cf0e8d3e862c6858b1ec93e7e76885f90b1a10227cec26103f93e6e29283cc9f331c543af4f97877e10227cac60f0cf93e3e7c785b29f2712ac18881149f23086c2d84f8f8a8219f27c6cf3d0da201b27bcc4151ef13e2e01281a89eaf105c7ab809e8aa315447854f8985ee0ad27c3cf571bc11ece1f087b31bc13e1611081a89f07163c10d81f69efb153c29e8f7c9f0312a42fc47658eea1d942964f0f8b5e19c43358ed11e1e17e27bfc5410a6a3df676884d1099e19ac7334f7b840637dc7888ea89ef3054404e4f77844216c27bac22701251ec621187b09ee7150c76b4f718b1e086c7a84f6f8d8e022a7b6c6d30d8e02227b5c6c5011539ae2a08e6a9ed314b43b7873e9ecf10042d846df8ef21b7a79ec4171e793d9622a845b0bf13d8e24981049ec3123c25d4f5f8e5e3d7636780849eb715140d44f598a8a16c27abc23f0d01381e1c68f008217042c25484ab1c0e07ea7aac54d0b6a18641ec4f538c3219f27a8c5430b613d3e32b83129e9b376c04e46e78dce1b5c04e4f4b8cbe16aa7a4c56107c937ee1eb8cd508aa187429b85f8884f109c6fd4f47847e027a7a2c65f0b4d3d0e23583e49e673ccc1e64f4187da0f2a79fc2191c453cf60248dfe9ca3061c7284f3b891e1d1a3dbc49302051c6638c87b69e730fe425e45538a7e154c2fc4f278ad2173a782c5570d0616f276fc02f01093b6621185610b9d3a96024809c9d03082c7544e518a7215742914e2f8092027a70dc40103ed379e212805f0161373e1238de09b8705443c287bd801602723ddc57f048e17023d8c56107d11ebe212805f01551eae02486c51bb6027a3d4c05907823a923cec42b1db11e6e0178de68f33014c70d479780fa370a35ac0370d691e4e3008e508f1b0eec793478982563c123c2c0811d011da631487848e471084717455b8c52156a2acc6290ab10f2e1dd83ca879f0eec1e743d187760f421e6c3bb0799118e31584628c6b18ac6e746258c4a18d2232c62b08c91a2631386888d0f189c34343e3877a0f8a07fc08101fd041604081048207020408143e1877a0f82080c0810201028603f80a0854b0a4c15242a985260aa204dc07f0135028e03f80a2813b01fc04e43df877a0f7a042c07d0109022603e8088811701f4045471f88563b7a38cc7230e311ade38f86b68dd31c7c37446db8e3e1b6a38ac7ab0e2900563d5801481931da406447518ed21d423a5c7690e951cee3b4873a8edf1e4c3b7477b8f621e5a2c3c7b10b0d1ac63d886b08edb1ec43d747658f621db23aec7650f791c763b2871c8e8b1e343dd46b38f3a1aca39ac79d0e691c463d487108d5f1ea435747438f521e223a0c7a90eb917763cd85dc8e7f1e642ee45878ef6161a1fdc74307f51cf63a083fa8e2b1cfc1fd47138e8a0fea388c73d07f50af638a82bc8dbf1c4c15e46dd8e220af2064c6df01911ac636e80c8802b1ac400a46b78d6e0052359c6b300291abe35780149bc3104403f8de08e4318bc39043e587820f92346c62f0d191a5631786948d1f18bc347444987861122349c62f0d25034615080d0856b0a6c15a4dc58c6237122b3c6310acd065e305819687d70f041f543e787820f9a291c3c50a450f4e1df83d287b30efc1ec43d7877e0f5a238c63308e13b8e20f8ee28d0308843404e25877e389279bc44b099d37ce02f84251be51d863c687609e6b085433f4f338e4e1afa798c61b0cf5) (ReplayFast.packedGroup 6 0xc1c0fa51218396080c13b511f8612043a88ec2ab03c6069288dcf3d048e4462858c4152161446681b8270a227010488951178446025a715c0b51c55445602082350125444e11a809686830e841a042b185ea0ac2888c4211e854426884809ea21f1014015510d809a051c04e5045a08a01ba885c3091c953bbe00b8eeea2131b643c785c0a20f103c1f851058832440e02c83e8a2031d9c36d809ca1ff106421850fd83ea43ee0128114a1f3124c0a18102a1ef014c6e950f58076024a879c117004a07d21a0c663068143c60988f1aa1df050c0be86ed0dd61b946ed80a101360fcc080c00b020143b617982b0a1d704ac76d50e9843a19fa873c05f0f61439670a8088a1c708dc2c7851aa1c3153c29e85f89d1b19942bf8e8ca1bf06cc86ec5170ab5436e1b083b6a1b3053485450d782963a92769c30903f10c36255830d1da5181620886049e331b2436086c50e62012c207806f1e320f7a868c2211df143362bf85851ed13e960288ddb0e623e9404f422b817e08aa85bc513216d418e01d80bd0832418c77350158926047c0804f5d825614242478f149e6f00ec11180928f33049c045477b806e0f2a3b5c45707a51b7624787411bb614247ea814d008e4052302c7311bb6014483f809d08be425a296c04920f2064c751451b830a0c240fd43f788320fd628a843087e3012c1f041e78416021a0e3c1191e6d053e10583f481931454217406980d21454205842e80d3102c0348cbd081a3c346654069881628f452090cd19961054605805f00d202dc77183e907ce1e6405681bf01c600ec01e823f07260b6c5c48c8b1996105460580b701e601e40e081e71c42326a034d0cd19961054605805f081601a40648b89016a0f9c2398430819301a45888cc5005e435c7ae844b219a332c66283f30976141c66940699622433466584151816017c66290d9016a02e45c48c791936435c82485090d961bbc8688cb3019205f482486cb0dde14240bf86cd0e061054605840b028205140a4814f016208fc0348fb100d609d2075c5450b6d01a61f990490d96384c25d844d00d103261d38cd280d30fcc82486cb1c2612ec25e86050dde1b243668703005e0fdc1f88a3b147e05fc0758275038e072c034870f057a1b743b580c90d66146c3bd865d0a5943461f9850920921b2c70984bd07a6150c8688ccea1b3102c21950d7825231e286ac12921a712f47aecf5d0eb5434632f8cd2a19f033c22450cd88163c32865ce770109425684a80888c6b035c31a438f871e05927ebc0611fad43261cb8116a18f370c36250c58832106c23850c38936108427c50c1883a10ba85fc1211b8542f602583ed00dd42ee0ef81a688a310ec22850b9823641ba7a4c05f084a0f9a462c4231e91230645f88c107922312769ced3022942de20d8430a16b0a0c1d950b388be104483f50b182a23a92857c20d011542b626386190cf124361cb8692864b04d404b4321865e0cd41928928862f243418d88ad062e22c218dc90d06360c8448450a980924114038490d915e241c195890c979b42a45e6490f9a962f0a18ec31d1226242c18b890e863b0c74486832312110c7618e832d120d036606e80d9005542ae01b80869d0b0124742809ea153082c6a54dc38dc6376c20a8dc29edf3ed43c286d3000a3dba243c6330c5a121a56dc04900a22b6a7d8c0371f6135b614f818b1da1353e20383ff0bab18c431785d49773188415b4bab97562ee26a2c213042235126a5cd4f1ada08346a54d4f840e080c6a74bcd975a2f34853c20117650e3e1c9838f1d59429622c8ed0a147014420880a2975b082c10282091759428601b8e7d0795427e318862f0b952cf60288049167942760248070a137101c04b801b03f52eae1078baa8d6b0eec35a4dd984e640dc6f047859f6a37643c24f4d80923d3436250998416169a84bc14109f51ef63de8100a12b385425d509380a20f82848c2470b7d423e13986fd0df61b1c6ed80870002026a846c407021a07f2845c037208d42260398075036e3f8a801c03b2005421e3a984bca10b107c21850838d0a13a2840c135045e02523c8c6cf0f213a36746808aa0ff01441ef507d844e41ee2c781faa0f300bc0248e2f013a3a8c037838101a609a40d8879aa0ef045483ac02503f541ce02583dea0e3048c837c037010907c600b801f094204c4204811503e2025a836c30902291be637c873e83a706cc0e94e5980d63962324c6490c961022835c017004206b2834c0590f61419e2ca8f34a0cb191c33c46018c021892780c3851e01418e02c83e708f201ca189c107062541862c485b2a0bf191c3485029817e0252762c48f1d89384603f8151093240a404e474f8d921b1c3948e110e9e0f3282ec03520b7084404350598002021224fc215030a101c250849f0cfe07ec1278f00a0af15f432d85b2a0ab133c26a848d0cb6414e388877d0b4d08ae020822a9d13100474484f9072e1a3a3a7c04b0d7e1ccc037807107c20bac3a7470b8df21c2a828c4070b61413e11f8de0a09b101c267504b88a611647d65049805e411e0948084a08b3d3435e43fb87f6410e70984b8a08318b42b94fab8b6e16c43248faaa07f1acc36443d9808a152c1ec503d82860272358c6b10db940ee6eb8086a073124c38a50379bb61bea81ac70304ed40ce20a814d0141))) (q (q (ReplayFast.packedGroup 6 0x3a1a703c4ab1f012a4e7038e771525381e2a28a4c92ef149455189770a8a2a1a6f7c1fb1c0e07da19ec33d074229fa512ca251cee27c2556c58f1bdd2aa62c785b494df00dc5568aa914de45361039071229a021a054c0a9231b00544e7518b88d217e2865c01d0052069207fc299052a00dc08d90cb01fd460615581a69f4716ec7d1504188a6134a19fc12914490a2e318904083d30e8c19f40a98b1e09440fb8021017202a4144828b071207a48c083b0a30f049c0948aac9e53104c7944a938a8a2a4a8c0c58f04a216cc0fc834d0515436601b80850d9a1c7414a8293041a25dc1a185250cb616da396c0390e593a361098e8c9c23105470846f7823e1bda085c40702150c8620a90d886370c8418d419980620662833c41120cd43e608f90f88f3300bc3cc4d45841635127acc22d1eb11e4e1498792a2f708948bd50938182377a7e9c4112125146e10e851a9e6f02f479b460185ca180278ec4a31fa510a678e83cc82b710a40ad510986ba4422868c58f21a13ee60218cd49ca3165c7dc4bb985ea2ee22c8c5911ca1455e20085b2a1230a44526896b21c13d5e01b8f569f77105c7174f8780b23792535c4a1057528ee20c85d892ef00dc1068a6b010d25a62a28a8a8f53046c0908a608d67106421945d9818210ca07dc3a704e5005600a8a2501f60a5c50f44b3870e099214bc419019103ee01b83bb00fe0a6414b80510d661b5407d84b31f0e27fa07dc0fb12ee12cc4ff8969052228cc2ec81ff0416084c5038a0f030a44cc8be8f1f1bc9176607d8977096600545128037077601fc14c8297010e1b34362878f0d5e011c0288a1f13fe1ea41e084190bb244141f3855701c2111c06884a11d6e102451d857d082e4242259c0371f7628cc295821122ae12ca7ddc0370b1e4604507820d1f76281c10d9157041a00dc14b8293033e14942d84fbba302283c10680fb12ee00dc1dd807f05320a5c7dd86cd0d8a1c0c3578051143e41a451d824704e60e8452151818b1e0054512917f8cee41fe11285b29eaf3eec1018a6b8d9a1bd48c340fb802a289401b83bb00fe0a6414b80490d5e1b1475481ff01f627fc108820d1466283c33b858f0b6503ee5358a07077600dc03f8299052e012435786c51d521acc36a903f002a28947ab8a330426283c5c88a3b082e15fc04e873d028203ec75089f09eaf3d5c5c88a3a9eaf01247ab4a6b877600dc03f8299052e012435786c51d5207fc00a8a2514d646041038a3b1466283c33b9060a0eb079403c4df1891e139a516c57f0b7d1dd60608df085770f0483f40158eea0eec03f8015145a403c15d8a1e802b005451d8417077601fc24789f7211614240a686c51bb61d0438880a11ec716ec2744def861241d40874a6b80fe0a6414b80491e7a1acc36a4775877601fc4bb804922fd176e28390828bb3281c6f289fe896708448c34015802a12cc7b14587818237ba259c3bb00fe0aee028917e802b16e401b83bb00fe0a6414b8a6b00a21044357903f0d8a021c00a83ed12ed005614b83bb0532005439986af0e4a1adc2ec82bb0bb60f2c1e683e1096615643a387750b3e161a535c3bb00fe462c4c78049207e04a4535518b80fe1ec41dd804722ff40fc09489f69bcb00f46f25071840e45fa7b1d069143d39de09190711cee3d8a8c4c2531da53d8e14c82951ec540fe14c8297006e40fc8374e5f9cbe172a8c3c297052600d40cf41c78ef6071c837518587761e5a8c1c043012d066614b8293033145fe14a8293024e45fa8c0c299052e40fc0f3517f873e0cf27f5c2051fd53fa624d8fe8a2fb085c183824f03e945ee2c7830703f10dfe05b837e9bcb03046f25179883603228bbc2471c4145d62f186110ace15d28b9cfe300ed45c601f8deea2df10641f3516d844e43d278dc0bd1e3537b680d8ded0e2945ae11f8e2ea2d311ac462516780923f527c4c6151f1145966e980af05120a2c02d838903b5458e24784bc9e8708b42c78f589be702e46f94ecf87863b3a782c42108d63d0c78284fc9fff0efc2048ee51ffd38662ca8e188a97152c785516188e60f928afc47307cd45761de848f081a1c428adc52507a545667a985ae8ed7150c3b551018a860f5a87bc58f03ed422620a86dca0ff10647054f4f821a3d3a396c72d0799419e1f6907e9fc3053420a8509091e4402771c46b09091c6620a809c8d0f123c7f046438406022a2e9c0bd216d0dfe0298ee3211243da182c37f0c860c1438c86868b9b174c20085cc89f711b427d4b9184a6419a092c1251721455e37a86cd010d18fe38b863ea2ab06c40e851538c0e0a9a884c2f10567186c1594689872a1a4a31dc63b0d113d367a68edea1df047c877505b882e4422739c03720b639cc80d515189a6149422583d09fbf00bc0248fdf00e1068e179861f03460ada8a7c5251f613e962088fa4a29b1c6c365514b8d8201b28a4c6770b65451e394873ca1130e4c84450f5817a43d28a2c2771c3a02228a1c1bf04c9440688084e6a2831b6c3b3513f86be0eca89ec0a1227740dc13951398742198c35551378252022289ac1430236028436986c70dca021400280fea26700f415581e1034944c613882e704e544be1008efca25b04d4889512b8262025a894c0351f75449e250906ca24b19d42fc4ea1894204cc75051238a2a421266bc2db19ae) (ReplayFast.packedGroup 6 0x189c36986d90daa1c9c38a878f0d820f341e5843d0c823a8c2948527145a0bac0d989f70df207428face390612128412681150032032c88e82da8f47094c3d151f38f1a2c728f8c11b160a38e457e51d38232474c71c897ea3df1e346344f9b8e4e3e6a70bc525034e0d1c70b497792ee168444051ed853a0a7c0fe491f9222248c34f891ea3d7198474c503b84a20a222d5d03b0b5547a620a871087f7104c1fd51e78cbe3a628f2c6cf1d513c5e10b8f16a3c740ec2d251e18042006c03951df9c2612fa1fdc65f0afe01f41dd8507091e1a1c1fd877d23bb0f248ea51db8bde19e28ecc35103f5475e3cd8084a3ab15fc2d150458092411283cc6bf0da641e28e9c18503ea0d44269436d85360a741b651d187fe10ca8e7c21505111d3e01b874e8c0b126c3024f93980e194c6014f319f263cc28e6c0371d291d3e208874ea3973aa47888fcca3933aa43cdc41700921b143648ddb0d82027404f879b00dd40ee01b903aa38f381c08b4e8d825a3a328e2c4b10e21470e024857f20b547062bd85790a3e15523cdc0d3070209243cd4e198846158470c51bf8d8e1c9c0e351bd899a399e22c8e66a37704a478151b98236051472a4f038cbe3c0a8dbc6270c5216f28dac4a1026613428d9c39902fd3bee0fe8e4b1df546c66e4879ca35f04a48b1c50922c51ea625387a8a35b0fb47894293881a0a4a2c2c585092e1c428d5c4a1022d46a670f81e6a34f16640fb51a588260a4a8d1c6390af1468674885aa89fb1a0c27e4df188be05046f844d58cb6112c26a519f884a0fa28cec63905b543362c190cca3370dd40f783708c3f187c15a51998c5a12228cbc3cd1c5216a28cac57f0d0d464e2bf840f0e21409e2bf840f0e291cb60198e0f0a5608140e5872f0e5a1b0c81351918ea218d2761c2090cca3b0a438c87111061a4e1c58692a31f19842d546ad8a1a1ab28c6c1350129461e23385f8a303051424c84e8a29b194c69d46ad874e197c3564523955232aa0c3c1870a4543662ab83e89d7b0e8475e45dd874e1a1435544518876177422850a58412199474cc57f0b4d1d96020821f1d31156628b87650ab10aae0f182ab223a069c0168f9a885315fc21450218a564082214c0390a5608142145091800a4052838c57d0b4d075e0f081d705b53bf61048efca0a705147e14eb3843a3aca810c57f08513f0e08e8eda9f170e9c5518f4a9eaf1d642808f4a9de3185c72485549d8715fc8294ebd8412198475e85a69d2704d41118fc29d0f1264741c3bb204139561d3850b02f938e60c28e38835f07640d74e3f826212842694e3986122abe10e81f495472a8c13b4aab9eba19947494aa984460c24097909b1d86025a551c77f0df92a66342894e951708d48c04a87826229be2508112852702041494a5d8a5608142d24a4f874e09da526c12b0a123d743aa8eda8ceb292c26786751da1292e26890a509a92896093817c932b14344c6c3a302f925fe71c8e3f18bd25de0d38e61051d25be00c8f8a92d3049c72a49079c2a022a457c493024612f23d4c1571de2371a38ec1270a7919c620385b28a7b31cc0968c6c86e708c44ca4343846245221a0c1291ec10cf620790728527126438842918932051408141e985360a741b940ff85420a7408a40a9886e120403c4015802a273c05481ff006e021c36680ff01520a4c05482250522049c0f4429384362972148c21b154504162c785ae81ff1c7408280ff0442241a07fc0a903fe00dc04386cd0dea06644bf80ff1f0226320f4c0a903fe00dc04386cd0e3a0a54149858f04362a8c1a1865b12ee16ba082c225015103fe01b914c8153463414a8293006e03fc0f480a9020a0214366871d052214947ab8968820b14f44fb40a983d20d0407f841f052a0a4c01b80a9010a1b3438e81050523081c838833c820b00dc04286c50dc60a64148829512de163c2da866b0ce23b3c204848d0942041452740a9815203fc1a083b303d2107c3d488af1496298453f84a1040e0e843f88e0a915f03fc29ec127141d07a607f80a9006e2a8c52e8127010a1b3438e858f12ee07a21a0c0ff083e02a414a803714de14f445780850d9a1c7451285251eae25a410390710681289601b80850d9a1c7414a8a2514c2081c1a0c34114fd289601b80850d96384c37786cd0eba1c74838858f0b6a196c655850d074e3b1425e86ab02fa2abc4b6c48d0d0605044b5c51309fd241e545907114ad22be096918714c114f605480ff14de2a8c52e812d21161b3438e90d9150e163c2a281e9852a0a4c2da865b03d22aaa07fc41f015200dc4578525144a19dc5038f57120e03fc2a7853d12da021436286c90dc61ca41e8844b149a19dc148896b1da21e52526c44b05320a54082848d0f2925b629286771eae241c07f853d0a9e0a44526811b12da3b448688e0b06160f0c8704a4d8a7a153c148896b1da24344705830b0786424207fc03714ae293408d80ff010a05143648a990e52144424d8e8307a1241e2928f57120d2a4e28a84d0944b22bc29280a9140e3d5c54980a9140e438c45785251eae27fa457c8af132b19dc55448af944a22bc483d0e313fd22be74382950526080c89486cd0dea0664554899512fe04a4457835706d2241a457c295052622b41a888ae92ff3e044bf4995932a3e0605b8dfc9d0f02a45034e778c3e)) (q (ReplayFast.packedGroup 6 0x1d3c5ff820d1e862fea069c0d303d603040c9843700f200dc435c0870d921ca41e6852510c712042bd419383d603040ff8289051e0e1c03c82fb0a72032c43180c1146a3c7c6f28c890326064443b8e3d10d50cfe18490fc81a7032c5878b2f019600dc43a91cb1d52428436286c91bb61cc4360844b01ce012463b8a3301a63f5465d833f199121d60ff80cb04ce31dc51b812910ea330a51bca37146600dc7d88fdf010a14940c981c10d8e475c83c8ccf08223f0465d48758092032c01b81270236329c63184a1166201bc0ba81730a2a21d4064893504fe10047694b318d7e1af436387271bb6071c7ea851119912cbe0658c089527145421b4a5b9e4a37ba302c419085d0e0620d85110c09034e01b909d05d60124208906707e240646f0862b01aa06cc1c080d3057a3f548c840d385d60124717809d0362034a52bc079147f10dc514c53900ae120473c49f7843616ca4fac2310b6e19cc7d5498b88363c32483c037025a241c4c4c6631d8925de04386c90e5225da4c2c5251e4103b67f990d70d61034e069838101d90b7e24782de8137163c7c885b30a4a0f34392872f1bb61b0c04d823f032e0a1a482c511120925de1e685251f2124c68a78f909197050c80a479b82d605d48224797a0a212a4735474f8b1e0d0a2cfc4170932054484142df8d0a139212ac25505bd0eae1d58f1e8a7318c43168578893f0a6c14f81a48197032c060887885bf095c16d4197869a07e2065c19705be032a1b6c12716090b7e05c81df04a2473a124c133224d032e065824884a7145486042498b3e065a065c2490196065c0ff821315fe077c143818503ea0e148f88e171f61092e1a383b08493092c0cb8b91047e032c12482ab032e077c0ff80cb006e02147d886cd0d8a14943c78ddb1dde2c4457382531bc2106458442ab82522c2a124c19701960924155819703be07fc7d8852512ed0aae109811b07ea1004582851b15f909260cb81df172208fc065803704fe09240428fb10d9a1b143c78ddb05562be46f0829716a90aae29280c908163c84516425395ce378420b8b0921b228b2124c21303fe046408d8b0506da25ec1248afc8497032c57f42498556146c25083090a9214e42cc8115019e17e20cbc249032e032c01b824b05be383c39786cf0116049c094841f017209446e9802100b60fd44cc899704a62d1a16fc0cb1601094e10b917d03b60a22125c41f017207fc108898b130e09448b241978492065c06580370496022c36286c90e52383c57682df04a6107470c85951f4a2cc216fc0cb006e022c36487291c1e1b3428082df165e47ac59c42df842e2452129c78d166d092e06581270f1a2cbc10b849e8493032c8f94197819600dc0ff821104262c744c48985165e2bb424f80851f621b3436285a10f1e376c12988cb12aa0d5c0fc8595166e105c88688cb12aa249c1b483630492092c4988937032e0b7c6f44253847e094c59b857f082e16fc6f0809f0aae2cc402386f988320fa224fc49f16391ad61848ed303ea101c87d409b80923f340b3809a85170f14290840881970a2c065859f842a245219fc5131dc50a2e01b80cb010e1b2c37786c90d821ad4292878d067e02e420f82511ba602bc023805d00b6050475181c105120a3410b839907120a2c63f8a250a5b141421b428b8516296416d82fd0af50cfe065833e887b094c756433f8f1a00dc043833f087a099c03e83bb17f6012481f8a030f361be221ec127087a085c63f443d824e127c63f433f84ce00dc52b8a5b18324724681874f1c3233ea065c0cb13ed0aae25081df034e25bc08a83511525032e0ff81df019602e481d40cb83be2e4410981ff04ce00dc03e83bb019602147d887970d8a1b24292859f1bb61b0477782ab009210f481f8a3f00d214b2155c44b0d8a2e4401b807d0776302c1558c050d0e301c2898f191f250aae5c88c0b17fe12bc1558d1b02662fda155d1a503a345e460340cb83be2e440e8821303fe1e342cd80370232046c0948d1b019632a45098a0f12d2328c20b907909421c9c1e683cb0a4a112c0d3896f1e62134a065c1ff03a2077c094811b02322e440658069198a3cd463240cb830a45f40ff81d103be04a408c878d082e27d44bf833f144e28a45158e390a360c2483c824d080e045439380cb05560b6a4fac41703fe074408d81190f1a099c01b8f3513ea27c43cd8e849e6b00dc71c8309094208fc08a8e2f12de3e6c3694e85882e15fc0ff878d006e01f41dd89f513e241e43938715079a0f2c24685250896071c0d391d30a2208fc6308c670d0a470a68dc18517fe27545fb8c0513a245f48fa49f793ee299620f8a61817210ca4fbc1d1042607fc3c68267006e2fec63f89ff1406127c04291d70df31d3c6458e191905127e5028a010232046c0948c55190a0c2475084a1022a009406580cf22fa07ec0b285970a22401221ec57f00921e3401b807d077640fc21e808483a307fc8f781d10172077c81d41d18f1a084c8f78267006e2e445fc86f903a2346c5308a650a7a105c3cd849f20f21c9c28a81c68df301243c68267006e01f41dd903f010a3ec42cf8c79087b1b343c7879b082e46da0e8d1ef1722077c63c811923de06140ff81d1047e38e41438f3503ea25fc203834d1525074620b857f00921e34133803700fa0eec8e18e2f1d0a) (ReplayFast.packedGroup 6 0x193c3464e69836e0992704c6210359143e2158e0882c7143c24d846b0ca639a4861806102c5477e2658363076d06862c781f8833700c403640078342001c0cd4fe38cae37ba7afd1df0f05393e2f085ed0aa938ce27981609b8f0f0420c840892570b3c16081ec92530d442da491988be1b7620a81290db9244e84486c52091242e08d8dc30d8a42e2484c1450236393c85c433b883e032219cc5970cdd015e03c807500ae3f8a131c2631b8d0cd625584a91e550cbe197833906760cd44974339865e244c19c8908865f0cbc199832b12150ace17982b291c30e240b24337866e0c9c49448dd883e10ba26ec3111df5136e26e88dd09b6238226ec4dd09be2462194c31906620ca449549219ebe38cc490894ea40300fc02c80769ebf1a0c7af4435883a10d2149c3bd05252ab61128aac83e3008c0f847bb882e1eea156c41d2401078e0f182ac9b1700dc6c551898b2a4622802c40720094846327840885bf104c16f520f818242da906c6d30d8e44a2905c4a71ffd3c3620c8f0ca297072c01791291baa1b24006914aa413195c2fc50599c9a41ba36ec6dd1fc21b1482c5207889645f23d9c5d10b9608fc2ab87b2a40b37748245203882a01fc6ed8711001e3f527f6c57f1fd9464e1de9192a4030efc75b51ff8062072c0384f9f8a6a3e7a3abc3cd0eae12f28ebc42b23ad1c4e2bf87131fc947f611c85b0a3f702f421951f98b96397c48051f7843e43d28fac4731e9147ce1d38caaa13315fc84c51a3880216ba76cc3ed1f4909563d885611db2018413e91a304a947c6188867ca3df010c6fc5045842215fc82251d79cea16541308021004610240578f4f1d59404e20b9012a3a70e9c46051cf817a43c26ebc57f0422375c82e5189842e46228e5c03f00e53be610e8ef8a39304b470b4dc5869607ea6a5c3950d1d06fe6e281bf0bea0b6a6a2cd451a95355e2718d56a387008400d80749abb080c1058d5ca2330e340fd4f5f9c663d7c490c69f12413d7e34b894c92431a944b347a79222248434d89228e771cec3d34b71979e01445b8487d806e3d7c1e8471da232027a290c3c10262128428a871d081207c4802852107d12176285868510ba243443e519f894246fa8c8c0b7224545f61a081291ff21d6c000916f8d9e411a8b5c24704e50c9611d8324a2cb01641f4856b00e93d1610591370d9a1b2c2808e131e8a0fe48dd4f39817e377a45ec5190b3a18f47b448bb805e022a45cc12f22250c6e0a19018862f022436686cb0a02384c79c85a881bb0c5c18d80dd11720c6445d40dd86520c7c45e40db81b6037405550458cbe3a52278c0ad072602aa276c4f109da1022223c1230109038602481430dee001482240d1888e0384068471980921c628a7c38b070a19627f8c04503be3fc2893c05f233d44962b08578a1fb072c71050fb8afa47b286cc29f053a3e724d8c9ab028626c286bc5c90af142be2a185aea1073c24044507b844a0a7c14e907a912b0e7c3e14887873e1fc20b7c21f05960b2414f829d03ea07ec2ca826482d705ac0b78167118505ae44a816b110d40de81b8efca0fb0a7c14e907ca0f33774837502f853a0a848d549f381fe27ca68dc2cb05920afc1668d1a9c47388c718822f027510f614f829d087926c60a0829d054226ac4d8814d022e129c4df40ff85920b3414e82a1021e40bc07f5031a0621b1275fcebf133540fe14f829d043641ea24fc215093d3fc614f829b1fe1127e0ee849e9baf375c2d448ef8d0a23ba80ac13120293afe0a08ebea07708ec04b5015894203fa0f4c1350cee08ec0f44f9f8a823e7a7f3c21120ba3f7e6eb8fe49f770b0c16783b081c7038c6f34fa1842647aa7cdc68517153e4e3428cb4867f085c19f471d88d21c72156c2ad0a92069a7c1ce1509811c76067871c9e3b033c78e4f519fb23e847a84f5986120dba79ac6c720913cc62a18fd908aa27d2781c493023e3c0a78ccfe70f0d3bbe32f91d49dc7085c7694ea3845e04bc814433f894204cc19f4e8f8ea6458a742c6cf0ecd38661df803f1d1d385e01a90ae9bd33f8c0394d8b806a320268dca39146a0b6a68cc039204109461288f82893f00f424f4b9187f213a2598c47d00f10ac61588078965f046c6314a7994f229ec16d4a379c7a0dba509c1291981284633b91b48cdf19bc892497798e2046c62e48b3842e07da196c32d11650db61b68afe90eb29640948a9490d740bc08a471d88a61122361c6c3024e04b469a46c39a3204a46c5419380b245ba076c51501a7030421b409b806e034c04d81eb01821acc2ec8ddf086e01e407681ff10d503b61448f670a6a12046e285788137034c01b897701da034c04d8f910a4a3ec40c7c2ab15fd026e0ff80ed0326034c01b818f0a4a0f347d887250e5e376c361909d0382026c29e86b78e3a10e60948ca2813725fc2c79189006e163c04d8ed318f208fc7dd418f9f22034a076c0d3006e25dc06980ed0e9e21d2076c03701a63e4429283cd0e5e1b0c7d88545032642747e6874f01da08340938c6881db07fc7c885450b1e16cc33582eb009200dc29283cd0e4a376c39785410a6a00541dd807d142a284c5088c7f0bf23b44767818f038a31b421c8e0b0d6e03a420580ec8327034c01b897703263e442928fb1180a04a45fc4a339bb645aa43acb05041a163c7ac8b008327)))) (q (q (q (ReplayFast.packedGroup 6 0x415e01b81e6a0871a144b3495f92ba257c35289408acb1594881443d889610f2812cddb0afe1c440078dfe9497163c2d84675949619d4229866ea023163c8bf4ff18c6618c41f24fc583ce37746ff4fc18406452a797c2c50582059275fc131016a057a758c41922c937166e280969c87101401483851c130e1c0fe4df3957216ca6f6c34f03f5346e22e85491c112cc62a285ae957319b43398ece956f123c32f8fc484b3062412c90f69303072c0188980956b192475847578b6616c432d85250ead2a36285859e8ca70e84100827283e3058c329842103e129b63da871520ae12f2435c48f10d5298632f91a124452966225915a94a3082c7f2877d0f0e376c3678dff0002079a4f3c4e9047e1a0c2e849e1840a323a4eec2050396446a4deca5b0b6526ee1af83b09373115466a49b1841626c463b49b78b320c2c77c49b38836128c20449b19362080c2a28c6890eb150443a85b29363163c4d5c1ff0b61180e30188bc9323163c86886811f7e15141c687af0b6906ee0dd8264930f105412386850b8513c627881609303012484e86d11bfd25f62478f4b0cbe141c821878292eb02f46ef491384223aa243fc01722bd21de33290d290eb19b42fc486b80fe47a217bc61505ee0ada433c0d50876119472180ee8f5f0d5c8124747a186398c2d9473d80320442395c5f703be28622fac65b21a510f62928e7c85430fb404d429f87da0fc210ac0bf0865077e0ef8a09207e346a0efc1df141202fc05486b3042a25e41f68a20842b28240ef80bf10f1077e0548a09042a077c0658971136600cc14f82a1079a1c946ed85f5087a3d222fac9ab136201248b3809d137e105c54642a18536149429590bb136d0a7e50481df019626cc0548971042a0a6c4dd829f135626c443f8e7b0a4a42ea14fc41f14c228220efc215015228240ef85f5053e26445328981006e0b24166829d054225d47e8805112fa21ac08c906f0d8a376c7ea8ebf20310a7e1f68a6d053e29b405c912313ce2ad43ad86cf20910a7e14f829d0e562ad480880c88e57278482486c51bb6459c4c58ab68beb25c41f689ba83bf077c4d6443d852e26f422f846b137e486c6f989aa83bf262c14b807d042a0eec05481df0e561cbc3948e130d9e289c21e848f0bea46ec82489a48beb1ebc433873c887b266c8248a7483bf28bc14b82150b3617dc50485f50bce0a7c14d843d0aaa077c0d280170f62289c51e83fb148910f614b8037042a02a4504829b21761d1c21e8997130e04a4247821101161b2c70991bb13491d1e01b807d077629c452c848f0a56084480d87af10ce1d1c38886cf0efa022c25b85a890cf105420989d721ce29f23d7c29f053a3cba21ec037087a2a54295821110ce021c05c86c513c6376c8b3443d806e10640949049091e142448986cb21a61bbc709865b0cca197c7b083c9087a26e44ee80b910cd10f614e829b06de0e640be89eb028202e43d74215941217dc2fa85e70b3610f410a8554887b282410a81ff141221dc05c828104f221d416585f50aea10f42b3487f92e226dc4d989bb135614ac4d88e7a90eb02a450484191f82032443f80cb21f600dc04386cb1c26478c29583c9152a21d454f900b14b127ce2bf84170e8d21fe1dd8971136e26cc4de89ab138e14ac4d8807f0afe105c75286d30efe1c9c6f6487783fe02a450486b310ee00dc04386cb1c26279c43f898693cf032c21b851513cd21de4b889b7137614ac43b49e787da29b455a90b702522ae49118ab690ff14ac43f449f80923842054c49f141240fc054449f893e2822054c5f70bce282406081eb015247022fbca090bee00fc66a80c1086e07ac59845f7941217dc7f88a008bef25e492289f91412492453289f3059a0b244c581650bee279a4f9c119023627ca2fbc2cd1412299416492491316059414e82a10a0a10bc20583ff022e17dc82485090d8a27945288ddb1fe5279e4f385f7944e17dc16685150192115c862848493cf412436286cb1bb6384c926844b07a614942a189e7157a2b14108865f062d279e8b389e7244627aa926c129053a0a841a084bb091a124c08b8a50a497377438c5249a3de26b2546d169138d26e64dc821104262a324dcc9b7041e26e2923c02f1d291eae3d58ea891db1a1428588eca48700bc92180869fbf3f7c7545245857e0b3407a471d848e105c38e52439e2246b2920c3a104e539f601b8e7d07a148fe1e183bf09a2117291ec38704fe0ed291dc097018548e69198b7ea46b25fc91a8b829c0719447014bc7978e197c5e1523798de047c62d523596ee047c5ba5233995a04a4637487787da21da6aec2cf076907d69198189037a07d25d7cd5d17ce08145d752338312443c0fd4dcb8af6372c2b8523192560ed2917c2f501e91f5e3eb802a91a7234434b88d2a45748ac64f522da45a3624653522d8cc619846cd415d871221ac0ae51ab827e46ac09b48f98d2e23e2915c12d195921ae435810ea453084c33283169e0319347805227806a3a522e3c4070a06171c6a5516fa2de1d6a912ccab2447197c7625221894a3caa90fc227194d487632d8e9887030fb41c0521b80923f8284bc07f1bb61c4404e848d212d486636d91669f5f00dc7d78fd4a33f14548cf52179cbe417a90ac4a11b8d1ece02884110f653ba682481291dd1484e0a69012a187) (ReplayFast.packedGroup 6 0x1e523dfc0e104a2327420281d50b6215142d980372252021c54f8aa115724552128c0e11cfe00a43df83ed04a11efe13381df080a07542d885450b66038473f824d165626a459c8ab914ca32ac57d820d00a23ebc4c58b6484a3094404d437f877e32d4070837f1cfe09341fe803701960fb459580c914ca262c5af8afb16ca04a42088051075305347e740e1877e03845ec8e7f049a0ea21bfc0e11716075464e820b0ff109361e08cbf049a008c00e8586849b09340ea8405077e00a40fb81fb047e0c0c1bf87bf1a4e31143ca8411061244d467447bf880a00a40ea81f7047e327401b87bf13623edc61447bf880a00a40ea81f703f60c0c14e823f193a1e5418583090f7e3b3c3f88c17023642e436286e30522262c62747f1806e07547e88fb70406082c66e8cf10a9e24a23dfc03713de3f4452a437f880a075401481fb053a0074524837e849b038400e89cd13960dfc5b98ba903aa101420183c500520f0c0fb81fb047e0e34181824d1bc21efc369830b06121b945cb90f917d619bc3ebc51523791efe64e80e1003a27344e5837f16e61fc4655424d803a008c060824d1bd11e568aa8c9d03aa32ac1d9888689930be413d41d581c22e2c0ea89a307fa02dc21941d5962607544d184c9117a39fc0ff88b121561b2439486c10d8a1cc401b83ed235a0f340e08525199a103479083f08993319c4588e7f03fe42ac36487290f2a112c3bd83ed18f6046c4d180e1099212bc09c89a7162513263ca8c7b02360ff466387d70f7e132421847d7934602dc4588e7f03fe42ac3648729089649343bd479598f6046c73f89a311621f5c66384031c8a0754201836b0f29269e05b87be8faf0384014801d0046009c25781390f7e02dc58983ed0fad22f60ab88bc93470f0465f81d5042e32746068c7b03fe22c485586c51bb600dc0ea80511f5e3f4480c8dcf028222f4677827919e522f620191c2912b39ac2d7481d80a23eba3f8c0e117520ff421785050192262c5f58bef025646a213cc513218107563f88cab03fe038444a8c9d103a1f3485a828104f2030440f87ed10062c6c0ea83a9917a2b920eac1b105ce1fc40ff90ab0d8a376c39881d514fe2a0c5fc83a91656406406b906683ab07fc85586c51bb6327415089a713462bec208910d03a92c6e07083bf1a4e2f646228b4d0f321b146ed901922ce05c46d0851310652256070889523c62ea244ac7f103fe0efc8f187cd1a4e225405b8b2b117b0fb44124895877e349c85586c51bb600dc202802907fa2fe47db8dcf047e350c0fe85d1131639023f8ccab03fe03841df83c117c634c46cb8127006e022c3628ddb0fe2478c64e47f18fe2207605c87cc902b06e42b347f187820ff462385d9078234c45ab898b22ce36ba070c405003a03843f8881f102a02fc1d9823b20760d8c2d94815803a024c0489001227d1fc6070822701c21014014801d012e1fc42d987f386ae07ea3f8c01d012602fc92247d586ae16ca1dccded034903866fc83b90faa038440f47d5880a100c014801d0766444c11a835b06960d8c86581ad05f20ed416982c9071619642a48ece877337e42028029003a0ee41d982231b891f0e17c923087730ee445888951bf2327466880e107821f0c6ac8b3907da20523e1c8b108060f141df82050a561fc440e808f0aaa1f5430b861d1042205c26984b7198d0ee66fc80e1003a024c048913f0f8503866688b1b031a225445887f31956444c11a88b9225a04647608c7b16260ee41e08cbf07da012c6068a43148e319c663807f08220c6c0a1849301c21bdc3698e7b02ee031c3da87150a5222f425e47f3845632741cf8209078234c444a8b2b11620fb410f87f2963737e458d9245a48a32aa58dcdf9193a225445883c119a22c6c65f924d87da2c4a58dc895116200741e0924d16562d5c59c8e0f04462aa439280931636376c05a831b15f54936646872d1161491664e839f18f522569228f1b21ea37e489f8c9d017a225463d4df9803a37e2922cf37195547a600e809306be02420aec01d004e025c3ee816702e61f9440f8349115a05728f1c26719560ecc1cf881e9e4b101401483c30b6216cc7928e6a92531014014801d125206b26f9c405046237ca73fc3c1197d22c61df8cb4915b0b1473f432d915a0cb445851c3804e04441a98116a0ef0c241129076a383162420e85d0a3531034028814d013a46867ed8eda9cdf04ac4c4453d9cde32b221cc53d0872049c0958b82890718b424151559956081c64e457983d615e2899cfb91c4a112c29291a1097d2f2e105871d048e00048d4425f84be16540fe81f7060e08f2385c1050479015e01f80568c0f061410e91328a7b14f45bb41e183c200f403c91c305ea069221cc607087245145e546078a7a2e6a2ffc5ff0c4909ee1c3827b07690a963038191054a1c2c8aa51998b1e086c7bf85b09caf0d6c72b515584d245528c3c49b09a118fe31f917e8e971d2c058517f85c6454a8b2c0251d59457e38487a10c01456e17e8e468c7f18fc383514b85e20d641d7514582562df2891c22f21e9446e01a820d010d3bae7fb8eea86f3450427441d586f206c417381d4a20716242e54ff58916121431b91868baf3cf412384171fe914ce1cf8127228914be29785d70a6543ee01f8cd4a18b18cc8cc50bb87fe10c20b1c72302c5)) (q (ReplayFast.packedGroup 6 0xa541bb82bd0ea211941ee882483fb02cc41241d5904e20f41e4882c83570f24412419581c20e643f840b390760f24414407781c20efc03b8195023207f411781ab066632c405982dd109902ce0fe80e103560ee41df819502320ccc0ea80b30d36202c1958c9f06e20c2449443758b42207a0eac077080a00a40ea867b06ea1ae41db437583aa07f414d862d078a0f0c3378f8883ab0384117824d03fa18b414d86151d9e08bc0ca8119016601dc070840508060efc1fe882310421a6440d81d508f632c418684d30cc23622117c1fd032a046420183c50786009c4d380b306ea08bc41081fd032a046403b80e1078a0efc1e18333245a0dc46ba8613102e12dc656437583fa0efc3078a19134508be0fe8195023201dc20183bf06ea11fc269822f032a04644d481fd06ea11fc20184d3077e202c415832b193e32b425a8837022224a21bac9ef032a04640fe833300ee0efc117c22f19610cce20184d108f6134a117c0e10cbe065419989a9023202cc03b83bf1b120dd491c8d1f045e0e9c6b849ef832a0efc3e8817318dd26a60fe81950232100c1e283c3004e269e30a8d75022a0752458c8450d4e20ca0eac1fd032a046417b8f89222607520fec0b301c206ac3f841118806009c08a81fd022106ae1dc81ab00ee0edc0ca8119077e00744588077076e065408c8403004e41b2494c3bf02320074458d117032106ae07083bf03561e5664f83a318dd06ae1e283bf078628740d5467b8c3619341a8867a8d730d9c0fd437f805200741bf81ac8c6b20cc35488428b4321243508832832b06541fe80c8832b06541dcc0b3103d06563ee83bf01c201dc35c922d07720d943ca821d077e038403b88b10b421a9c3b888331076202423b882f032a18d43f648b19aaa197c6a846358ada20941ee883e8b430efc1e08d930cbe363a1dcc07707721e543b887f91076168431a43b9877e038403b922d080a00a400e83b9077e038403b922d080a00a400e87950ade37b40d6479581c2196c3ca46b9880a1ae43ee8077076e0dac01487f28d731ae4070879581661fc23b8c3c5077e18442aa46b9908a1f7403b840500520edc30786790c9a0dac0fd4635877e32c22b9c3c5077e15542b790ca8a5f183c83242dd8cbe32b2154c84310921a5c42242518806184c91f41ab943219ba059c405005206ac0fb80b304fe1f320d5c8b1016505764c58692812300740488283012d02ce1cc8403077e009c1d981ab227e0d2408a8251076a0bec3ee8a551cda47a411a8c91077e1f3c6408c6f039605740598b0684a310140148e0883570ecc00e8029080a371420283bf005207ec1a58309035507f62798e4083ab0efc73641918a7a2dfa03bc405032216bc2a085b300ee09441e181d5055207f473582d3149107f60fe83b2855301dc12882c9076907f620285b30692100c723865883ab10142d9807704a20efc1fe82c7057e3b3c1d9835f04760c340d5ce6d0fb9064603b81fd038209440d5852f14fe01dc88481d503fa09441df87f9101209a40c88803151e2a4455c8fb2835701dc128840500520d840d582fd135106ae128807706c2269c0fe81c10b5a166c1e283fd078215cc0d5856720560e1c7d9914b05ba2024154883a8c17186422e41ab83fa07042d6807704a20efc1c5914b035620ec4048195190114be014801d1eb50aa60ca860b0a5e1dc435c82a880ef01dc40f41d5877e0944648407784a20efc3ca81fd03820074011863500ee2cec0ea88248c6b038431a83990fe20ff4240842e8f2b18d41cc81fd0382094407083bf003a008c1d083a71a261e54494854519f2072c59187f1108a1a9c03b8481106524a61df8a6712511f961b391d88c6b094407083bf0c6a1e5455c8aa5074e299a3cacaa7074e29a231ac25101c20efc5a6825101c20efc58d41ab805200742a281aa85670ff421741fd84a20384159863503fa18b41df8b1b077e327c50c8ab883fb07f41e283c10fca1e542e485708f2b18d43ca80e08fcb18d40708795056616b42a08405078a00a41e18d7503f518d6550881e85671fb40708aa118521fc20fec7ed080a0f1401483fd23da07f44f782b30c5a15bc6148f0f0c9a3e52159caa1103e03843ca89ef080a00a40fe868101c20f141e18dc91c8235d47ee84d716720acc30c8809108620a435488330c023734277879f0fca20bc71a8634985310142b785ae982f2c6c5a6cd6b074e344a58dc3a10746341a550c251080a00a43f682f913522a841128b1a967310141fe85cf0ad616ba58dc4050b652a863f682f904a210140148e43075e0d34541c36103f529fe16382bf15720eca52ac7ed05f2207a4d4cfb313520eba524c225075d27be2028029044a07da4d4c38503f9269e1618e26934b144c34849a38c5e191c7674929880a2ae411285b486ff15bc0d2425181c209441bf907b1be50dfe20282310b6618b4317837f117b2124421869f103d0dfe1a6837e84a3038412882c705a618b4317884910861a7c1d8881e91630a0c3e64887880a100c17e914f07611fc642288430d4a207a3dfc833108a1a8c421479590921a7c4214251a07e09421bfc4050052086c0fd425184363c92126c8490d3621120eac06b0f9d0386458837f19a2038401b8e7f049a075420283c5078616c429282510f7e1b2439483cd07da2cac4d489a510ea) (ReplayFast.packedGroup 6 0x20481c44b58a4a294224ec3c30959120e76883dc88eb3dcc63b401d803a3baa213c01d1569036600e80d8881300742874405803a109a201c01d09d90ff600e8f9e87bb007475b43c5803a3f2a1e1c01d0c910f0600e8ff6877f007470543b9803a1022015c01d00550ea609f885286f70c1c12e81f881d708dc07542b1a1da0ac21bac2271a1d0a561e5829507990d7653686d2868f0e4c738826486373f8c0fd42f18dce1eda0ddc1fb072606ea174c22323ad0b962c789bc8567485c88142a9808637ea14ac6090ab10a160178033173908be0968f1483fb47943ad4171891607f4244416d8c420bcc15b412382a210540918fce82d726c4855416982d605c40b68169111107f630e8ef483a7064c8828ed721f615ac23a9200832b135c0a6885c82bb15fc2eb400580a2104437b80051fa1032e1e480ca81f3007448092110d2102ce08d80b281c3007420d84a71dd5035e00e841b0a2210247728ea7200902ce7b6831a812313d44804077841e2782014c1290751008e3198482803b01dc00e822f07320074011838b0052057406b80b3076a0ecc04887fb05e2295418a884b1ca6202a06bc029003a1682014c0230f9a1014014819522b502ce07c83b2804f2aa40af40238552007601180d70c1e03840e980b308060ff401380c9085e0edc86d91df1cc20d1c08a801c83a70ff40e940e18c1e035c1fe80e103a7191c064867881c302cc06b80e106ea120423d8477104a07f42b4856f0ee20634142881f0c4e0dec40787cf105e20fc3f6829503a50a16411881310621f4c3f7884106f60a5431581d380d60ba406a81b30e1a074a06bc40500520acc01180b308f607f42d681fa81670a74326862d0c1e3b3a00ec0e1004600741ba847b03f90076011860f104a00741b0809707ba0b92011c0d701661f341e283bf003a008c1fe80e10552185c45e811106ba0a1426482f9076a0ecc169838906c60d8455c80b1247607942aa435d8166038445e811101ae03843e688bd055210141fe83c10a720d741d9827f0ba23eec125435d8c2e0f141df8029003a0d841ae8ab91c75044615f82c9096d035e05983bf078607f408880d68763091c1d7c0371f6d04461fe80b303fa10bc26382a881af182c15440b3822202cc2bd87cd045e035c1c582850769035e11782f90af502ce1df83c301660ee408881fc816702cc1cc849d01c102ce317864701ae210c059880881af0f141e184b48167044441280d7076202ca172d2350ac9035e17281df04ce179c16482bf053a101401480e101ae2a0c1d741118b0a134c32382c907fa269421740d78592191c1df83c3093a1a446e684ef09ae1f8c40c80d70e9a205c263845c81f302443e6838b050644fc1a48deb115a1f7c08888110fa203e471987e68b431efc0704585812221122b9d01b1c5229722b2c7d907921f6a269c617134505760ae87cc832b09fc0ca415d84fe05743e644b783be099c1da44b58536186c2fc437b86f60ddc409449d8c6a207a232c36b0fe510ee1048c7687bb0efc1e1845c8773131c30543b18c32268a1c2cca71a8a429c487437f871a43421bec1b712560992154c091055221321acc4071d110d1e3088572866f163c83b4333806642f2198c12922890cae1e189b285df087c4c842e385c60a9a176c62f1c050b9e198833685c300dc1e642dd88461592152c2ef0bfd09ee1c587208123196c048425180363dd2126c49d2081092e29c8e78837f18c40df41d5882616120d8c3bd204d06ae095899482cf045491a40f982ce03e4629415d880a00a40ca409182ba02444214195850607da0aec22f05520244424838b032a0f141e085fb104a057413381ab07620c540d887ed05da18943cf871703aa435c40141d58f9a0a0c3fc82a506fa2024125880e836308bc1548849071606542fd882502ba099c0d583b1080a00a413d88b283570f141e082fb14aa1f3c72c81b10366200c2e4883e82bb08bc154884907160ecc1da831505f60bc43e788090c021e84384917e8123024423d822f05fa18b4154807702ba221c1d882c907163b3c30881d482bb024423d822f055201dc0ae824d12ae0754416880d0ade15a423b84810fde210441887d305c20b720aec22f01220bf47238251062a10141fe8433247a0a0c0ae8f2708f601dc014801d03520bdc19581ab0ffe1fac3fb82e7100d0cae3f487fd0fea0b9c402425188f601dc2b782850f921f141e487c6812308bc17e82a91092391c04882850f99024611780910c2611fc17e82a91092391c316838b076201dc13381df1be60c541e283c10656202412889bb0ff215cc2ba85c90f9e1fb440182e305490cae1e183c50c2635d4202802906b207ea048c825045e0bf415488491c8e18b41c583b100ee099c0ef8df308061334195877104520dfc3088403078a0f0c0138d751cae045404892350fb90cae059807685cf0b8415242bd82a2314a154c0e10d060af4154424b85e20e1412542bd8d0608bc15e824d8536093215ec0e1057a11ec4148077101211dc240882f104a1f3c05982e30ade15a43f6883f05bb01ac1ee8866857b211434c8832849b18b420284030c2a3b3c32c83471f1108be40f819581c222c40ca847b045e07f403b422f81c20f141e1856f0c2215a4240824d10521fb43e7883f08ee35d41738629036620bc407843b01aa))) (q (q (ReplayFast.packedGroup 6 0x438c2da45c18b1e008403181fb1f8e43da2dfc5c3219a1c542e085bf0c82145c7b445c38c4e18a42e1459f80fe15fc7cc859e864b4694629431b88d6140a0f1c185136e08740f18cd68217010c192858f044e042c1df8f551ada0c6a4d1c0311901265608d8ede8c673a84124824f01bd0fae31983ea81bf037c0b24719857a1c62085c0431f7a089c2c783bf1eaa042a4aec5e31c9122de36386e52122411a404c8091609206615e88b68f47163c4fb46558caa25722a6c54d0f450ea621c83a88f473eb43e945cd8d061e8a212d189195508be109822e80c345a40304423884a017c237846b09e1095e247920280c3108c7f8856108461ec4030801f04ae206472f85cd080e43220f1c1e30bf1264610d81a0931b08fc3b8498788f23d224aec657077116d683d82250b1e1dc418481fb004a06240c5826509660b4c1608393238e19cc51b85b492b7429412387870e0a3bf249ac12b0a1205348d092129267081c1058ca6925f082c73e49298416013404349239bba404a34ec69d1f690136366804d0d89246e1039082921f163c1128fc892070d3453748f986fe450a47bc3bd110d23d6249848f19d5190e01a86428fe31fc47c248df9c3a09ba466d031011122f66e18c5290bf1d4c1a043eb8c620faa026c7030f1e376c026481782be205c42f48b795d6051457443838ac20e0a459c2bd013915ce2bf857291631494728483b877620ec79e48ab877620ec90948898da60282443c83b1b9d1386270863e90eb10543fe46158092072c30a871c8ffb00bc3fe44e18f76138480948678586099242ec205176d214e7a48df11bcd21368948c8490973b847e4422f825a439411744df9236237c26f8922909305345264845891e04a428490948f971f2c34348158ae220542bd4843805e4352420cee1077120fe0a18fc28f433f2475a46df8ac2108c1c1c5950f410136105857f048e105c5288bcb1bfe1eec6e79013226216fc0d990df009a0e0c36f483da02620ee36d88208d73162c2c686b8906f099c2fb85431e6218c431685709067105c7f945a18cee08c41a186710b4120c68dc8e4d217120be0a691671fb61faa416c03721a91946861868d0ca20ee21fec037215641bc0ff81190b6e19c48a8424d8fce19dc09a823b080209341fe85b690570ecc2e489409053200c09390588a3b1ed43dc439d840e20a20e1c24708261a1400a8203225245dc1d786cd0d8a07240e187030f1e376c13989870b82404c1ce86290a3a156c0a986de887f10fc14c48299e1242aa413c9610d262502412d24b1d51207e331881e8f2f446c70a86e68d4342c434ed1410b3d0cde3cb833689c7258447584e312b50c7618e869d0d521a844b2469d863a253c34e894a87cb11a41f2469f926e1a7c4a948238b1e2cc23fbc95312ae1a5c4aa47f18d021f3e1bf8e688e470ffc8fc46238fe21fda251c4a5094517be110863481af126c06b44dd8bde13722a7c54f0c4518362a287ce8637101c18d42e38c1a0b8a358c34d1e01121e2438ff48c5714d443a44518c56114231fc07f20490a6614c86b08a4310642904533840e14ca0f8c72303e113762f484dc86470c8c31f482180fe27ca2e3c4010b8d0ace2c482b2903f04b4869481b8bc617b433e469f8d3e255a40cce41071a1732311c2af0ce6188a40bc817188234840a18ce4902f0af460f81451825204e1a690d08d3323dc34c86a31205204646688cf0d52231a135c8c7115609ac45b480f91ee23e447a4397872e03e2406c39707261742194c3c31cb90c764b0895d0d3e2502173c329063a0b9c497831f12650ca61cc832906391b460248415213a1b4404f480b884616242b091f8901304ac57f48078ce6381a402d0c70111200e0a681270fd51ffe1d08ca483b7462465240618f6201847eb81db0c7244923fec049005113c627880aa8f7b1bb437586e51bb61ef2175c08f114503be17580ee8ff70e7c51247f9829a44f23fbcc7d040e31fa324c23f0c911fd63f88c2d040e30aa3f8c20d0406323a3f7c03f13711e5e2558796879f14941e747ed9c821c7a3f5c50b13191fa646d808f10b51f9e11d91488cdf089c7de801b0cdd0af60a682bc887b16bc21e84cc8fc707fc40e47df874e14340be47dd895212ac73547db82a20bc23ecc3a70a1a25021a2c3a71da90a8e151834488bb17bc2f0845c8fa73ff41dc47d1878619f23e7c2371c011f36109820b191d1f26581820716091f1e24d8a311da11f162a48ee08f7f04a466147b78252331212dc59503ca00f43038ef921d20c1c78f825b22e51dc62c787708f43397c07c85ca8ee308947694751844a32923a6cbbf19c62eea131c39704c51c5e22f84848e1b196c7c14709a3621c7a241c42b09051b9e09689888947128c7958ed68d733d947ec467b9eca3fd230fce6904ca3ad43b282c30c3d0f1655483c48cdf163c8a482e48cb3164c1dc46498606068231ac18505c91876113858f04a226f230ac2050402329a309c48d077118461d985c910d9182e2ca851a8c03128409983368bff12841ee45fb89360f722ebc3b3126a17262698c9d0746323a2d0d04b0999085e10b830921e516168b28116878b0f14652456b955230b22b2c3b3076e25322acc6651d5d143e5548c7e89df373c123903689db163c70244d3873e47ca0d5cfdb035513267b98cac896f) (ReplayFast.packedGroup 6 0x94c0a983dd07c6123c20e85fb2182141436f866f188e31c465f814d10921d544d98ca08cdf105401983bb009201fc1f6866f0d7a1c9484e83cd0382149429c85750af6155c2ae863707e21ccc39b87150db615f48b3832d077227e470346df891e10541dd807f18d6459c0a6921b0da61b5c22f87150ec223142be84e919261a0c1f687b28bf70f8c033809916ee030c90d845f118a2e042e6c3ed10f10f8e20e8f39091e10545bb850922ce053436b87610b9a13a21eec415083a31cc8b386df07ba1b5465b87230e6a0c162ab829e85570fb45ed42998412490212dc2971701090614b8bdc82a7054c5838153161e09e41208153188e2c240288411083a00dc5868aff019205341558fce848309e40a98c471612096c12081530b72094c57f8b0d1616123c58184110a1221240a69019160a1b4c36b8aa90dca1d8457e90f909d21d54182425b82a62b3a122ce411d3909060a98f39159d054e0a98cb12126311c0a98c6f0482091412d8d6f1b1e3d146cb425b84f209149198c91041623340a68d991e8a3682122c41d0bf6020c648820b195e17fc402424192ea2dfa0e4c3b3076e23220a9cc4704b6424c4338c7100a2104420e8037077601fc6358c7713f6415c10586c5075e376c398823f048a09042ca90191316173c2e88c750aae3de40a983e308c239047568e9d030231a4357852b1baa072414c4867a12633a465d8c9304a6219a4f3c415029a142424789e7206533a601b8fd100a210446748c630bfe330c0148279199133a613c8253006e33a4105881d198233ae7a28ccc99d301442088c950052325a66fcda5189e36aa146c079051a039c8d9425b988e25d4849825317022dec5c38b8304b6236e4c58b8484b72ddc02889ad135e21247ea8b7d0da6096c3bf8b790a5608147a58b8a85d70bac46d4cdd9e962c4a45ec8bd18e9313e0a68e54988f45a436f4c41992e1b7463541ef83de39048e042b3883a0aca337c411077a01fc388857d1f4917962f291da8ac31074217856107d116161848584886b10d460b866e985342fc7b54c1789420ee2609c0a10d8921462c4841d213e39aa262c41d07b9130e0618850886b162420e83b90986131421a808f20c1221611990288b5b05a44428bab1145127624e83b881bb15142d68fa901b9059616682c902ca40ba5e6c1410fbd028620a8ddb0e820284274823f0d0647024fac589083a427c11889f50e46418430b901c9797162420e909f0fa63b5a5d6cbe9175a23346d44bad9b72082c5f44bab81ce05dc4464b4d828605346764b3b829a422437590ea9673099c3e6820915b122960a18755823e3c0c3aa87de911b223447381731149219e4338cb6900b2dfc736880518b50eae79b813a845308a41d54b318f06384c78145ff883a17fa50dce15226d1f3e8688681030a1f3c1c647779ba218ca31dd2131b9e32e22adcc571216325a08dc11b18ad0fae0948b7a80b3089483d858f00b2064c1f582bb088a18aa0ddc58f044a0c243b881bb1559013e2bf8247082e0e7c10484ef1dfa44f437e86fb029a052c3bf8ddb0e86169c8f58fe51bfe28b43dd8527009e18ec3bb855a942f123c455404d942e32c450d8a51009a24a41058bcb0a4a00b46c580890382049c74d8c9e8e7b3cdc65344eb89d60aea270c74309c118ce20d873c81af087c57440cf8266092419f80cf01ad0cfe319833e9637381c6e34339819e0ce2574c4a90956438482845538aa63c2a2c3c0c11f0e077401e8586820314ac77740a38dc604040514a3f88360f024f9c4b70da640f22c3c587147e41d2314ca3b13e5064604180990b7248ac2da8190871b163c11090d10d0206147e4838d0c512ae685286651ebd22ce2a2858f1eed109e20d842689c3105c2704337844a0cda197c03520890cb620a88b2821741f4085424d865e0cb20f4c1e90499177628585dc8a4340542904ab584ce2f32391c4070e4513762f884dc934700cc4d148878952433a0b8d0c502e106562dc81948c5718ac2d847db882a1f6a31fc4170c7d13e61de8887091a13e2553c3c30cf12a9663682179dc6101c10b4a7f8776105c03f857f14fd2a8601a821107f64082548ce6b0b612a3e102897c95073a4477746499d522c02051cddb0dc6028c324810294ff451c80d4a6fa41a3cf2501d20d1b9d27fe63e8c89140627fc4944a57873e08041374a55817e4202310c0310092072c7c642b98572186c3108e3e949b05340a18cde80ef07fc8c6807687d310641f491611493005c66a42e792420b9c6554a37829a050c5ca49058ca2227a288c511230d109e2888905084e461a518cb231a46277467c4a29887647aa512c2471646349c6898f3d182e10ec89d49f7883208524f9c0bf086e00ec0f58587145201e24f7c1eb0182295c8b849e18902092a27cc57f048e01446e7905b0daa1a0c39a90b309f126f624d841b077d16fe30485be8f9f0d3c3e781a493770e4c8e349b98b2e146a41ec2bd18a6126441e44d5894213521d5c3ab051d167e24c859e93672aa462e49a9975a2eaa4d3c43b040a33da26ac13109a10f462d184d507a10eb68078cc887570eb41d549a5811e455a270cddb09c1248e0e08eb49123196c83848679e8a32fa39ec4a70771190648a806b112118a64338fa68c4f04c4250873d2019170e85c81431245170611385c08b6b)) (q (ReplayFast.packedGroup 6 0x462419840a180aa018412985d91706389405086038a86330a050c0610232460c0ff8e250a4a3c6c05091670da61dfc5548cc7231e328a050c59b167e2aa405045d980aa094c79c84a9a31210e202ac25300aa176425486030c2601847dc845b08aa094c3378fb908b611547129023083a2af455f86c28cdf0184712841d0cde2b1456386c38b260cd41dc466f8b36197c5548ca5076617241db8ef30412325a309c0990619180e2ec825300aa12a479c8b848953018420e84a91e7217ee7dc844b029a3d847fc87530eb6012402890890de22d5c3ef8b3c895302641868061083a49242fd8b870b123e5c84f84a9095615344fa915907a517ee27d875324462e2a27dcddb0e8213ec12b45d980c23b5c2ec897500c227044df83350559176603090fb0896424c02a841d12ea0e0e284848f029a3fe425d80510ea61d6c84486f1177a1f7c5f1405584a601546608061083a2e0c79c8fb91c4a115455485c9071e26644cb83830a9a2d6a1c7c38f198d0e0e2cd83b707662d7c59f8b470cc208241c1438fa2ce1b5c3778c4f19290156030841d19c601548fd8be480ab053403090fb2126338c20e80990bb23b9c05e85fb08fa0ecc2e491cb23c2216c02a838e8bb3018484983c720d217622fdc12f1e3517660a68beb0e9a2f6c72a8fdb2031172e03f841524320c821fec67707f906ae0d590188b0b082c10887cd0c16351a2b2c6c3194e26246a0455b9e0e32aa2a7d08b02d513ee2be89e6862f197c2868316870b26a41c243dd8396001a175c3b30b920baa1c1ceab03910de63af87b513110c161f6841100663a9473d90a90daa14940e08735060a15d2190c3bb1e7509567008e5d20c106ce2ae8e0682a70edc1d985c91956031e32f894c81432d1c1cf83b707662d7c330894c80c3262c06380a100c232bc63784150ffa094c6564061818e02840308589083a427c50c8caf18de2dfc20a9167029a3ce436b83b919221bbc3b0848d04a632b428490eb09d2327c341823b0b9638048308cb50a3e185c72a8e07246d031e4c580a100c210745838caf019217648fd8c6f247232d48608c9102a6031a06bc50906f1031e3758c4e8143262c05080c70106019c04c830d04a6028406380610b12107484f826703be035c6608c7521161b1476c82551971035e13381df04a601842c4841d213e095405080c701320a8420a8cb70ffa31c2063c0a100c210742c480c7170a31d479c83b9192e035c63081430366202c65c41b3806610441f68e7b215214940e591fd190d035e2c4841d077228bc84f84a909560f8a063c2530142018420e83dd0706105401980490776035c38c82bd0da61b5436b87b50dca1c9c36086ef064206cc50f8cb718e2324c5118c5d23fe232c08f84b7079a031c14ac60322c506ce20a8033057a42a438c86d70ec21b5439a86c10da61c9c20e85890b3616e43d98fd30d0606cc27d8df7052913ee6358c57192a14248c0432187da32dc6388c9318ba32fc08f8e5481af00cc2c4841d213e0ee427d854f18e22e046498a210642072c06b8c828a9f162420e83b9091a19ba27dc589083a0ee425584a9213e0fb45c08a2107c7089c54843dd882a094c050804900c2162420e8f3916ee2e0c8b3814d0a12123c7f086d50dae117c39a876109d21a0c2e58557053e23145c0430d8186377a12ac2550d6502864c58061061a094c0508b0b161a2bfc284814d091e304c84540a180c2107486085d9014225fc83786c5117a0ebc4bf906f0d961bbc362855b02a6318466681430fbd0ebe6608c731216317a050c0612182141420e85d90b120ee425584a9075e02841ee906918e10f762468505006e162420e909f0252422c86986c50cb6054c2d78a2f1cd50286030841d0bb2430428283af0b120ee4246909f144e33046398c95198e32dc0a6882903260b740508ca308e611dc70386c50a9e21321d7c0610b1210741dc848d006e427c1ee83e318d631ec4d8881f075e263463643e380a210440308589083a0ee425484ab091a427c094802921a628bc32d889487bb289c6608c73192a20740ff820315d232121d4cb0d15fe242c57e430d84a60c345678b0b00c2162420e83b9161a0ea44058b0887532bfc0a68509091e02843758589083a0ee420a8979213e406436b876109d21a0c8e0823f1e722c4c58183a71caa43bc4048afd047612a4315430d80c2162420e90c10bb247ec2828b7b170a2ddc5c18b8b029a123c05086eb1caa04641989235061a0ee439184a9135a162420e909f10a2157440385ae82a7141420e8589029a184c050406180c232c413c8061195e31bc0308253195a10540a991670ffa1b4c5bf87b51e723d746488c9f196a22945548c5a80c309e403081531992094c661848f083a31dc90d845f118a19bc65d406184f201820aac15509f5018612983a91982054c04c83dd170a018464b8b8519d631d2030ca2f0066026c63a83ed208e32e436580611c263184666849323750f766608f39192e333432f8c75074e22946308aa90ac90ea60a9825307ba0f8c0248415006600a409185fb009200cc09184150052020c03380990186314c635820b23a220943d58141047e16141d445fb8132099c04d81df18a60fb40308c7087c7054c1ee825300920f8c64a820b1f5e31ca1f1ca270132026c63983ed121632dc0308c5e87bb) (ReplayFast.packedGroup 6 0xf5422b86d319161b1c82e8fd9199d04ce63285791996331428a83d508ae128463c8c8b099e459c09986d319521b1c2eac20d0f3115e6017804900d2332c0148c78870f0154588428f840e241c5b54289a08e095c36241eb9b023cf46df41bfa20221fc7ec40f3920a01ac47f40f180c2349203dc1eb00f60a2414780f101e612041c381bf0af10fee1fd809a8b0b03040f5807b10c6034a2b2c9b10761095e3a08ddb082e095a2acc4531e39154e7ff90fa8a9b145467180c3086d148e4de8da289f7313c7ed8fd4851b03040f580d30a0a0a3226ed06f1f9e1b140a08ddb1e8e085a12bc509091e053412b8f632065130e2f084dc8953489465244438836126c7f48891077110ee7709214884b01545a443c5936e154a1c7c05516cd0e0e7858045136e14fc7b28cd486631494777430da0f2373a185c12d10ed0bae8528e910ab10b7624685f50ce10a8e1038798845f4294332839f03b61e0c0e0871b05463ad20edd0a5073e2a8a097c3a7073e199a06bc415029a035c8b340ff8b2a03fa08ec20b04222cb207fc1f71d5a08f418583090885023e2ca85d524123a72044cbc70cbe217202ac27900c2026402a8083011e04740448c6b13620c3463d8c751dae43ec2a18525089625f463b408980aa020c04c808f061a047404c8061083a0154041808f086229cc0448119070603fc097411d80aa020c0308089013210740478431087204641c180ff061a04a40308cc7192a0e9c660814d1456107476b90fb0a86115422d87bf0b2616141dc908f1c0e08fc885408f823a02260448c7500aa0264041808f061a076c044806100aa023c76b90fb0a8614942258c7718f631ac4d8897c83b7022404c8061083a0154041808f086231ca044c22f03b60154047808301320c340308ed70a86332416e80890416325a16ec06121f6112c20e86cb1c26402c56283310a0a4302117c1db00aa0264030841d0106023c2188cc0825f3b5c87d8455025d076e02a808f00c2107420a81db10ea45f422590fb19aa00b4014904700a21b1436590890dde2cf46278b5683b70264030841d00aa020c047843103b6331c62f83c51929076e047805501060264129830d03b601843018ed683b7053420a80610b0a3d3404488cd0d8a1b2c6ed86ef1faa011c0ed822f16be313c59f422f883a3fc487d8e1908aa116c16e8e071db9076e66f8d76811f0154849808f03b631d420a82bd1e9a2bfa0edc08f18ea01540ed808f00c2107421785050192099c2fb9093091e08bc57f802f010a1b2c70984bb08960f4c1c791890ac908be247841d085e1414849822f15fe00bc869865f0849076e047841d019231ca097c45b0d85023e20e80c900aa020c04c81db02be04e4047812f18c2050c45341db80c2107413385f7011e04bc0ed82eb19920e3e2c4909f0fa50bae20e842f0a0a099c2fb83d707a600b4225845508b6411c3658e13097612341dc8589157e164a0edc061011e04bc20e842f0a0a099c2fb82eb20921b2c709833107a6149491481da8663112c22a845b0976402c2468ac70cb10bae8498b0c825f018420e917d09f6112c3628cd5005a411a047c41d0192330420e80c9212610540a68f4d161501560308055011e0bac7f780611f72112c7128c730a8631dc08c8061230607fc2928c7512fa31ea08ec41d1e720cc406484a8811f0154030841d023a0bac7f78fb908aa116c0478c5318e6124c0978a7714ea343469e8593077212b41c790231a710e3e2cd865f226610ec1028ca5136e33fa097cc7b00c2023c6298fef12ea31cc09787531f72112c55b902318ed04be6ed90b115fd023e0308fb908b611547128fef083a31cc0478a7714ea343469e85930a9a0ee469c848d0956197c2a99133040a33fa047c0611f72115422d8e25083a023c5408a850d85023e04c80611fde10741c784c3025e31dc2c48ddf1f2e023c255825489873ee471280ff0a86107422d845514f61b0a1c7c0611fde3ee422a845b18e63894292859b24461d64280838f025e130c7a5854b134d130e712841d0bee297c361438f80c23fbc6398e250a4a460c0ff8a6085d701545bb411d80aa3ce45bb405580c2107404c805505d6046419883831fde010c7dc8e252306112c29281ff023a047c0958c6118ce31644be903b18c5047608c918318be04741118ca2870710c491a4331883a3ce4064923485d70154030841d066212bc1c783831f72389422584550a4a148c64b8ccd05d604ec2618cc9114a3182175d18303fe38c4021809902be17646308cc9028640ec17545d99eae402a291c06112ea10742fd44c38b1208ec24e906087070154198838f095e02640af8a370272130c1c18b8489870264261438380c2107487d844b07050e3e257809902be3ce451b8139114d0cc602a8061083a0cc42918fef12ea33041c78b5f167e0f1458a45238132148c5f2843199c6145406184308a47026429180c307ea2e0a291c3c719c61d345c98beb078b313c6e186ea8663107479c80a181922e0a02ac25300aa0284660812b078a2e12050c09900aa046407f8061083a028409583311e363ee471291830896115429281ff0a462aa46538a150a99148e2ec91670da61ed455b85228bb325f458943318132046407f85d906622dec1868b8b00c23b5c87d8bcb0a4a112c5c3897d040a182c5bc45d99e72))))) (q (q (q (ReplayFast.packedGroup 6 0x48c0a58151005e105c04c81ff042606ec36986c7010a046439581c5049e044c6348c6d0a360c2406f4113829607fc1098133005e048c20b819503761b4c363808502a21cac0e2824f0232026443a81cd06120cfc642851b01bf101c08980df0229073608c8c7f142a1adc28a84a107aa133c64f845908a60a8477092151941071608c86b518fe31b450a86b7030a19fc28a84c30b2e399c82641bb809238bc7528fd5047e050455241958266048c0a580f7082e02646308c75190e06541098ca51c720cfc11f8cc1240a38ba0cac1330246052c64380f718c2105c75487ab0d9a08fc2808e390375052e0a380f70266048c20b814b032a3184664891304221eac36686c5047e14046ed8ea50282085c0ddcca51f4233320cac1230266052c0248417032a04cc07b8147029602646318c7710ea459c66186d3067e1b1c2ea8ca6832b244c10887ab0d9a1b1411f85011bb63a941968fd502822a940c8cfa118f5052e099814702a2012464b8c9912261b146ed8fd518d5051e0a880f7024616e40418099028e15440a58c57192e31f42a68c950b6a323c3cb8c9c82973dc40a3c1910296051a0c0c1951939051e0a381510266048c20b8c9718d621d48b3814d192a1b4c7a6851514221b1c39381c4829706440a381330246105c0a5818122ce05343698f4d0d8e1c9c0dd81c5824e1adc28a84a1052e071c1f68ca08377052c099818110ea06440a3815103be00bc0248123082e180451581ba830306440a3815103be04cc0918181005e012420b89fd0377137408c8336830306440a381330132163c0c09215054231c20c0c191028e04cc0918417010610e40c0414b829631d20c0d06f037628cc362414b8322051c0a58133005e012409184170c02284c26e414b8322051c0998123082e3294093906f0d8a1b246ed86c11c5e08fc0a591ad0b1e06ec90a8cb88297086c0e081330246105c0c88ca5024e41bc3628ddb1c5e08fc36586ef050e0e6449883ed00d605fc28286051971051e1dd80f7026600bc0248123082e01fc0fc831f18a60c9c6528a53024e41bc7a68f91043617bc17286c50296051c2928cdb030221f41068dd50d5e07140e6843e864f314c15e89691e990c7e0a880f718ad07e607b8c6101ee04cc629871910ea1b4c363872707fa0eba0c8c0f718b604cc0178123082e064404386c51bb607e475241bb843606ea0fcccaf029a31ba0c8c133005e048c20b8191010a1b146ed8e2f047e1dc464f820d0d0232020ddc58f1f2207e43d1861723e106460c880830c0248e20c8c191193e0834640419182a21cac08c8c91143a48ac7c885151ef90546091813301ee05440dd831f1e7a1b4c3638267005e0c9c0c885151422327c1038086832306440424327824604cc0a881bb1e7a1b4c3638a6f0aa2281450086b90c92150c4d5431f98b615445378c5483773cf436986c7009200bc7e28267196228e451a8ea9225224cc1c189fe82a30544099812301ee06ea18cc02b037a09920ddcf3d0da61b1c89483bb0daa1cd436c878f0e4e01240178fc5048e099c20b85b900fe026418f81bb18aa318c4f8868111f20dfc13281bd0df20c6462e431f9e7a1b4c3638ea9040e44a41dd86d50e6a1b643c78727009200bc7e2824704ce105c2dc807f0132188c4998a0f0d020e3447c80170df2328418cc3ed20ce118417085bf0ef506ee79e86d30d8e41bc08c91290db21e3c024802f1f8a091c13385b9013206ec4ff851b0afa3ca466841bb84ce06ea0a8c13301ee048c79e86d30d8e05446528049005e3f1413385b9013231842da8cc882a30a8c63a41218802032207bc37301ee04cc09184170132057c0a88ca518ea04840a18f4c82a303dc041813721621b5c3b0815118da2a346554151a1621b4c372849902a200bc0908c2902060c9c18f83191152228472d88a286e704cc09183730d8a376c858883318e90dce1d48515070e099c099812308621cac63a89fd2162126436d843b18d20f5463783bb20de208408c8c771efa0dca21dc9130e9e31da218c99502650ea61c38133005e111c07b83af195a152c41b8c851226330a1c3c133005e111c0248123070e32547e28cc3225222cc64243878106026428a80c3070e10c422b8cd521763744796801b08ca13321c3c0990106030c0918387195e31bc0ca8cb4870f42e40b58c6a86db123c2ed413386da00dc0998123161a0e1c584436d8266048c5868b0716122bfc1b68b01008a0f5466a920716150db601a836c870f2bfc1b6c29705122c2a099c133161e048c1b68b0d160e2bfc028807f1faa1b4c36381b120ba123c58083d516150db60288123082e026401b8387161a0ea457f814d00523f3c585833f06d90e1e0998b0f024600dc0288fc5160504ce099805102462c3458383871faa2bfa1c3c387160600dc4bd897900a2105c36986c715fe00a48378b0b06da14542d043878762080c4598b008267014409184170aa22c34580813314062c0a099c551160200d44bd897915fe00a47ea8b0b0dae14542d086ef1626200c582412382460e1c02a813319963314659857918ca10ec0a68c788877128428a8a41147a01a47528f4d0da604648df84d1099e0fb430c8453087632f22bcc90b18f104ce1c380550af1048e1c38055005e012409985d90246332a2ecc38700aa04cc6658cc52162) (q (ReplayFast.packedGroup 6 0x52c49a8caa81c300045c58225029605342c7848f0166105c051800101321a141b680d70ebe1d9c37286db24262b5c2da8059171e2ef408f88cb02060144070414b829602cc051800101322e6412381510b6a314c34e8ba882a3028c000814b01662ea40008b9b173212bc34291390f721ed421c89888297000428485071751048e08a81fb03ea062c4dd8264822b0c3c0f983188147037c3d1865b0436163c7c88617207e105c000814b091e05444c881fb047e00940c580a3022a26d45d48b1b238e1a142838b9f028213a48a090a2822b009424784170a12053408a812306d90456000807f139a2c6c7038be3022a0ef4851811906b9028e247841700020af40c0812306da2e5c08f80a31d1d048e0918766830300045d48c530a0e1a720a8c7a31f22185c25781330132086c4c5815f02960af42dc8747000223bc5c5414b9f22086c3d1898b0cb6185c20b84af00022fbc5d1850d029604cc51b8b950926047c0519086829700047a18bb11f22150c5e980390a6a27043d186170a4a086c2c7903f095e26440fd823f00421dd456f8049013e1b4c393811317ba106415d83e71636111424e41338c9a0c2433e400f8afe3ca2005c00b001e105c099800b892615fc20b89f31042002c37488ca828f0d3c3d040f781ee003c099c0130ded048e36d903282270fb41e640fd847238b47df80410b1e3b2c86887cf069e09f475a40f7828612dc44440e1860603f480440df80aa02ce0008b88810b0124123905a80d3108418d4029a09239343ef400583be2ac2000c00113160212000c00501da015400080df0052403c20c81931996246463c402981be00040598055000a32cc0348c79197a00dc0288029241e332a06fc00100aa3312000c0050002037c51d8cb681bf000463983db01660014060805501a632b485b807b0fc63302000c0050166483c002800118ea04a4657908b0d8a1b2c6ed86ef14760a348278cb8800300140608055000228ec2c380d318f631bc634807b0f2e2a84636823118ed00061448001006e32d420b814d1faa45041b640b3800a030402a803f1dae3ac44f7401da00e0db2002c01d000a00dc1e380610166037c07080f718f2322c7e882030b1e319440e8633199503de1e38061013215941d885c30406188c2da8c5481c300dc1e38061013231ac7e88c570b6a262c311881d192d037e00e800501c2037c6358c93201e325c64e882900b2323a070c01d000a0f1c0308c79197a403c20c81931996334c22f890b0dba20a46328cc50c0232a206fc0b3003a001406f8c691906403c02c8c87191a20a463f40dfa2521b146ed80df18e2262c31d40df800a44a43628ddb003a403c02c80df18ea070c63d40df848e484c2e4839d194902ce00e8005078e018404c80a9807a163c0c28221071a243c76387e51045007600283c700c200dc00e84191fe2064c807845f0152333c64d8c79147a332c48586dd18ca331425085151b8e3b942be85991cce3a5c32d84cc8153001400e91050aae064c22f900f083202a40598c41192902ce20b8037048e01341d68c770512330a054c2970039013682b8791145900760028037009a145405980a9141a31ac64c8c931fa2014462b801d04221f3463e8249236a0ce428d401d894228348558faf0d9a325c280801c8167145401b80b301be00dc02883b1061a15947e28203126604645978a39146a32244dc8674816700dc1e38061199e31e45208a3d197a415c1058fd1103a1b346328ccb0a02129c00ec5590836110c22c801c809b00141e38061009a02cc6678c79198a3d1466940b3806e02cc06fccbb143e288c49440b3806e014418685651f8a1efa026c037078e01841dd807f193632546358c991926105c0948fd10afe41bc62b86c51bb61c446f0823f1d1a323c71c8c7d1ce614ac10884b10b55001602680df19c643ec05980a9192e31ac64a8a0d0836403c64980052416315a059c0df21f6116c22a8ed70a4a338c059804d14a2044c07b83ad1986332451c8a35197600140708c6281ef3dcc06fc04d131632ba059c055009a02cc06f8ed70fde332c5208a3d147e14ea06fc0b30b3601540268d9f1a4a403c6ca80df0a46367206fc00519ce163c31940b380aa32cc02a804d21f6332c64d8c79148228f4667841b201e082c7ff8cbd0166129c632404d81be135c02680f7022711d463740f789ae013402a809901ee07fc10182070226338c28a8a19143a32c4640803d0f9e3df43f8411380aa044c87d844b22fa330c2a88c84822705346598cb1195a320464f921321c61b4c45b8c5a81ef0214026805501ee044c8be913708961b1487d82571965044e2648cc281ef01540418ce3196632c412380f70c02316c7368f6e81ef01546718cb324261b5c3778c9f100632d2026c08501be03dc2cd8055022601346594113829a166c02a80850106074c76b90fb19c614942258a5122fa1edc5d640f780aa31bc63c84b51dad037e6358c9121f6338c225917d192902160a881330246020c04c8085192e31ac0618875192a14540c040858296051c0998099010a332463b8c8910ea330c1ea8cb105420a5c65d4085829603dc0998123082e02640ca808518aa314c15e88751e9a317c1ea8c5b05420a5c4bb4085832a04cc0918049082e021475486cd0d8a14046ed8fd5032206ea042c1950266) (ReplayFast.packedGroup 6 0x25b43dd4109820e034400980a30112003c3958a5f1a1a33d40728a3f02120aa468341098a26106c0448b1f00620124051857f082e0eec29581010efa1e0484b872908d6044c684410781a2019400980a30112003c24781070a4a3894084811519ea14ac6834115882e01fc5188e8310762c72084c06518ed041e0328c77014615fc24784d701a2004c20b808900aa01fc072865f0d0a141c777877d0e86464c343863f0b7a0eec0a88d071a12155c1f440e5993a34144ee8b2a81a3019400980a3001e02fc85b8c7501a20eec63b857f01ca21ac3be8eef18f503962958c6881a3003c06885251c4a31ba068c0e5001e041c2bf80d0820f02fc257865f0cca349c6558ea31c45034600780bf01a1039600780bf1e7e348a068c07f23aa1f2c3be40cd817e027a032c065001e031405f8c6a818b12bc04fc4330802089c04f82510b6602543f9861c80cb01941338055001e12bc04c822720fa163c2768aa90b661504099867d03f617a40d080250036048a04fc4ed0a82089c2c785b304a204cc0fd40658146091c20b8c5300ca0af47da86d30dae1c9c3b0836d04ce262c0448055001e12bc04c82270b1e13b42d980691656149400790231a4e00cc0898d3080d3163c20c85c107ce11a424e406584ce262c00790230026028c0448055095e026467f8d21164e26041f68d2b083217041f382270b1e0aec23485b30c9612b2015c6a11939004e00780410456015404c821f1d7206140098aa90f9e00ac1fc848d091e019430f9119001e0154115821f1d72004c554809900821f3c01583f9091a123c032861f07260e54200896b18e9019608c818503ee469c76484010606041c187868f12d634e46868ca51d7a34f2015c00f0456087c0c280a300ca07dc015824718d501960098185001e3ae410f80410456015404c823f005607ec08481148057003c75c80550456087c04c804100261f3c554854b014602242be802b077631dc20b807f0e2a1c44369877d013e012458f8b2114522caa015ca251a0d004e0078eb90232061410f822b013205bc2a580410146105c0448055095e314c1778493029604ec0a3840700560764062910f008e0334764823f068e39a404f82d1072a1b6c032806902aa124c009882118ed03360238099001e08ac75c8147080e100408c821f02de0c0c183834f06960d5c1c887db05e206bc835814101ca15bc28189211a7903164db854b029604640c280c501a205647648307069e06bc0d680cd0f8905666298099047e0d1c0c041558f0a0562015c099001e01541158eb9095e0224051854b05de314c249813b028e26dc08c8185043e010475a834f1d9208fc1a381550056031406881818f0a171c0accd391a42343441d8b2682ab003c10f8eb9095e026402a8089014608ac2a582ef18a6124c0a5813b1d6a0d3c764816f028e0abc770835b06d2061402081a9080206f413282d1072a01941f28569124231ea0a3c185043e051c77c414b94d2260c52f883b14f5028e02a8c788113015400790f50112028c1138d3e8147003c0448f1b0232174c87a80550c523cdc90f800f06ea003c1138d391a821a1428389890a3a44e2044c00f20c602242928e25014603c61dd83bd1a39028e00780890a4a38942e9805500fe028c20b80f11a4214ac8fb8cfe81e3149471285d321ea07fc2bf86870efa479c3a9848f1e36046405e8d270a5634143149115193a3b0c25440a3801e02242928e2500aa03c429591f71a05022600785d320c601540078f1b023243d40ff80a301120ef46958a611a61028e78d811921ea07fc69d8a611a85022600790f503fe01fc20b8c75091e1c4a007c0f7001e052c0518055000201fc044815517ae2f545ec8bd3082e1434342848f029a13a43af876303621e3c5e787bb14762eea0aac08901ee028c0008b8700aa00045c28b89082e00040a68b8b03021d041b640898296106c00780a3000202244e289c302aa2f52044c14b0836003c02a80010112271c4e48bd702ab128c2a940898296483c8078513083603dc00784af000202642bf808917b22dc45e78bbb048e373c47b905b0dae123434186ef09fe48e45e640898afe052c907900f0146000476b90fb0a96149422581550b4602242d2415580021df43c18ddb1c26064c80583eb1b9e2e02007c00f01ef00045bb400f80aa00045c4800f00022e140518001170e052c80785130836105c0c880010afe26bc5bd8b81135a091c4ad80511b9e23dc07b8b7d20b61b4c2468b750d061dfc0aa84ff1fd605645bc81d7007a2e2c1988e9a8327000464e8dcf17c50646007814b0002030485b8b84801f052c05180550002003c5c484d7078e12bc2c285871de2393c5c38b8b0d1a197c821400f80aa00045c4800f029a1054051800103222f0c90986d70ec20db45f94191801e05342478415077601fc2bf8a170e2a1d7c1b68c9c801f123c20a83bb0296028c02a800100fe2e945d3857f10d61c543be878b03222e64123800f175106462c283311751052e0008b770296000446d414b8296037a031c0630ac61be20c0c7530efa3bbc52c8ab682a320e473188348297123c0008acf1f36035a081c4931ff63c0a051c0551316028c0008b8481c310bc2a28f66814702cc20b80a302960534070810306da1d7c3b387b50db6484c7378c8e8207028c64e80b301c2))) (q (q (ReplayFast.packedGroup 6 0x172464e850b0d0a239c486894480b3037c0288059194a32ac009d213048e004a02cc0df048e105c007800b000208041cf805917ca376489e8bdd14d628da02cc0df048e003c20b839f04021fe2028c05500022e2407b800116f6002c000824700a2144c28a8beb17ca004c909405180a2026487f805901850146123800b000240445ed8dcf17d6004c4c58be4801f003c45980650456326402a8065008208ac04c80dd043e06140b780510a2a44ac04681070eca3ad42a48e771f120ad40b882c10c3e469a083c18502423f22046c5ed0b2e37ba028c00b011a2d6c02a8db91e7a34d412380511b4e36ec0098f0d1b650376032800b225a330a06bc521018b10647f8408da3ee0192028c06523ee2c3c4c58cc90a960184658803307da0144032822b001636e46be8dbb1e7a091c0098d3480a31044032822b225a145463b83b3029a175c2e4861111ca1e6c75f88be80771b5439a805108220fb41f090670aae117c01986d30daa1c9c3608fcd00e2039c01d4065800222cc5c340138dae1d8436c878f082e1a14285814d17223ca2007c98b001e00045bc400f801e3224811800b190a0184645801319ea004c01384170a2a091c67c8cff163a00cc79e86d30daa181439386c10e6a33ec199829f20ce0fb4073855708be1b4401dc4850382112c1e78574804f145405e84368027321c0308515002613543008e6318fa323426983b30d0a142c4a2401398fa315490986d70ec22a34646400f9912221408c9003001628145008c87190a2c0428a85a1191a31fc4178c688017003c00580bf1e7e00ec0098027001e002c05f90b7199100ee0098027001e002c05f8055095e026431489f7216e00ec6d0865f102e220475183b68077003c00580bf216e004c58685cd1971004e01381070026123c04680d70d0a0194668857f00750236046806580ca002a046c013029a009c007800b020e105c03f8df5091e2c3c583857f07761c543af836d162500ee24781070026035c2e58f92804f003c00580bf0189002e005898b004e015400784af0132089c2c7809f20fa13b42d9854100762aa40998ca50766397406e81fb034217a40468025024500ee005800f044e163c2d988b30076041c04c805522da050c79e86d50d82262c8118027095e01a40a98da11aca37dc6d741538076041c0078013048e002c8b681431e7a1b64381898b004e14341d390ef04ea072c66d41438016262c083803b048e004c013800f16ca14341d390ef162e22cc59a8227155232941d982011221002e009803b004e041c007898b0286256c0058ca502a62aa479b8b1682a7009c083803b0026256c652800b001e27740a98cef117235920a9c03b020e3cf436a87350d821b643ae87030da61dfc0ae89dd048e004c01383a71dde1ab413a85170bfa073c312879f0f4a1dcc71a876f21be14c447b90670666124406a84628287262c0138cc881fb12bc0a940479552315a01dc98b004e325a015ca832015009e015800f004e004c0a684d7020e105c02a8099202624d436b876106da32ac023803b1552319c00580bd19a22c4c07e837d191a072c46c4047820e004c49a8417029a009c80986d70ec20db46558247001e02f4284804721de2aa46334047820e004c49a8417029a404c36b876106da32ac12384d7001e02640a18801008d050e45c815f11c5011e0838013029a404c36d848f1042105c36b876106da1b4c6688b13020e004c49a8cab001e08ec284848f082e01fc646862102e629b201dc393202e0992013c013029a142426b8107082e015400780990056091c80989350dae1bbc3b0836d007632ac88a802706fa088c554809502be046442b885504da05f2013c02710b100ee009802b020e053480986d70dde142400790f51e3600ec0ff811902f6039c0398079008e070438e402b80261424083800f0286323c79b8aa9160600ac62b4143802604ac0a68107082e32741bc836c820f003c0838159017e3cfc0a14107820e015464d815500aa003c3148b1082ab05540ac800f00aa27dc1828cbc82b3041c02a8c9a82ab041c02a800f02aa106c10a8c9a82ab004c0a6810980aa332a083c14b0212041c024801300aa003c0aa814d09f606ac08f8ca9155231920aac0551316332a084c0551316332c083814b021201240098055001e486c27d8ccf197a117c08c812b083232a41f380172075052e02a8cd28213042420c859b1316004c1338055001e12bc6658cd3114a319455485091676054a0a1c0551965042602a8cbc820f004c02a800f0212052c08390630ba645b46d88dbf1b8205340d541078026052c095810900aa0e3c5b5858f0a1a041c58c863316c646a45aa84191675041e009850d0256124c0a1883f0dda041c3de414b821201540078b1122da1cf2084c00f02122aa40a58013001e02f40a8c59b04ce12bc1db83b30b9221cc2ad414b801e0424554805500261094424898b16c504560e483b31dd904260098055001e12bc0848b19114a2daa084c3ab1e35041e3da878881cb072c52b40d1894a193c1dc40898f9e3efa032d1ef001d004e0328c77020e03440328013014602240078109022a2c7467f8f3d02ba106c28986d30aae1dfc88880e51dde33ec29284f91c4a0fb451841158212041c0688013014602244ee8205164e106c07291e70efa376c3a1863f2026) (ReplayFast.packedGroup 6 0x2dea023c00f000200ec0058b83008e2dfc07b852b029a39ec12d40478a2a0f5422b82f707a6122c17a8e3c8077135c00780550016000404c803b008e2e0c4d68b890afe066c5bd81a9159e012407b814d019e057c5ba87e11c2106ae0678b748353011c000819b01bf037c5bd419b800201540238b8916ee06060098b8a810b00040078055171215fc7cd8084808f00ec0078055008e06048968191032b064c6458b010afe02143428c8c8327003c102806101d9064609a8f1a8303002c0aa8f3716150556007800b00aa331412389dd1e7a321436c8703124609d2023c03b09ae002c04c8047192a02fc75180cd82be0af442d40478076003c52a8fef19220eec09a8f1b1606012402a8c9b0afe3844023403b8016000401d8b7d194614540aa80cd191d0556007800116fa002c651805519520264133817b03fe081463f81071d6900ee0078055000200ec0aa8b8916f205cc5bd820902f7003c8b584e10df505ce000800b17060f540b7cb7f01ee05340b780c1159e0c1412d416f8002002c5498b8282cb08ac635415580760554091816300ca31f20b1c21f001e08ac7f78c910776015464d857f008243d48958b03093e315a0aac00f0412048c0aa815980aa31e412384150046376415e80d718e1055600782090246105426b8055013205340118c8b02873ae4098815f0fd1048e20a800f00aa002c6628c85045632541048c7302170534011403b801600ec63980dd81ba03b602a8c79001e277457f80f71fde1054007807f239e31bc7438c5281bb31ac03280f68077003c107800b0002018406e8b7b170614540768acf22ce10bc12d83ff00762dfc75d8119105e2e2a076c00101bf002c0768b8281bb003c1078061013a002c64a80bf001e083c10c8864813b003c10780611fde145404e8c91019b02fc21b409d801e083c030809d0afe05341dd852b152602fc05e8b030147012473d8e111926035c62b409d80aa002c0008b89193601946624061829a105402a800100462e2402a8415029a008c0058cc509ae026402c8b11017a43c40af885a80b3072c8b390350db1008e123913c801f003c01180dd00b2028c06680bd021610043f3809d00c2091c06f921300261b64655870301ca2c4a06fc061001e0334085805900463fbc04e841b083202f45868cb9195e0fb44c040618216106c0308ccb01460534066810b00b2037401184010fce037c09183ff017a02cc05f83b30b92106c335809911d23afc0af84cf202a114c1f1409d819a042c02c80dd004610043f380bf01be028c64e85c907660274099c50b128102760518023019a02fc085805901ba10043f383ff0766037c64e80610836048c731831d0b92050c09881330816106405e8b3d028202747f78d73168200ec6bc41438216106c01180dd00b2033405180bf08021f9c1d985c90132057c52688e88267133c23f81690b5a222c0ba888c82470ffc4d284d08217037c21740618046016403080dc81bf145402c40a38046016400780a31fde037c06e810b048e048c5918a691e7a1b6438181e91a4e194c68941238246016428a860518e1048e085800f0146037c6e786d50d8237dc57f410b8046033405f80590a2a3fbc06f80dd0e562c7c52f8d07137a089c2c78d0d0c0a16c46848f7f007604c438c40cd95260162030c061083a162484f810a80b30374011916d019a01640058b24819b015402c800b01be2d740668b3f13162d640098b5e819b0374066802281bf03748b6802280b3015406f8143024604cc06e80230016135c64a8cad017e08cc3598747198e016465b40df81be050c091800b02a7004c66341439316002c66041338046408c06e41238016331206fc0df0016015469b40df81ba008c00580df019a342a06fc00f1302099c04c800b0b72037401182270b1e41f45399023131616c468f85b30a6a15041f68d29163601a206ec00b1986008c06f906301ae058c06e8123071e2ca40a18b608247037c01180d702c6332463b8055199e012400780df01ba072c01180d70e321b54360819b0db21c0c15e809902c6057c28a82470c2a09d409a83991755037606f802301ae058c831805501ba36145a18d0f19c204cc6c040df81ba326406f8cbb00aa333c63b82470046003c6e786d90e06048c587414380262da2091cf1b026a44bc65340df9976037c0914133a2ce1b5c3b08a8d1939048e06e8c9881bf003c0e584110062008c7f7805501ba32c46fb83ed0d7a26048548ddb070234fc0a681ea81bb002c661802300cb02fc54940238002008c5c340598d0a0fb443d40238046014600580011705008e14b80011702262c0008b850a2a1dac000805101da0a5c56d802317522b940328fd48047145402880ed004602cc04c898b02ca1dac3008001052e2b6c567805902324662059c2d9058e03d4862405980022ddc0008fd5105e00ec5e440238002014401180ed0a2a015404c898b085e057c20583ff08020d0c09b80b309a2398c02c80f7052e14540008a371d4a01944768bd300760902032c00117b200ec5f140598132057c0008ad315be2b9451b88ec804714549248457085e008c79685a1026d01464c580df00a2000402c8b9917362e8c5d4800f0402091c00580011742105c1d0858f227a376415e9215173d016606f805100aa002c0008059177e2f0428a814d0766)) (q (ReplayFast.packedGroup 6 0x12bc03380510b7201840138b73074e1a142858515104d0186000802716dd015e32d84af00ce01440418057000216e48bc8e630cb612bc033805100c201dc84c87830e8a177460640778002310c62890fb0d0a142c263896080c3000432d80610416080c4998c51186a181c1d386851062253c60a8e6506c6240a030c00121561b34280875d1d32177462840598002074202bc001184e2dbc4d880570afe489c60c40578002309c1ea857f239a307a02ac0011819014600591910091013e20083ff22ae07fc21e404980022ff2021c23100f500ee0608de503ba00f41168021045207847d34023817210da009c0b91105002e005800f80023012005cf811615000604c800b001e0154009804904ce000401d804f00862d644cb851308360f0401181ff041208145a38b332226051c020854b030a0d642cb911d08da119c07a8d1b090d008e02480430016013c000801316b22c945af83a70a26003c02a8b5d048e15fc20b916b0046376437d8141169e1d0c78240438002002c02a8cc5009200ec0008013001e002c4ee805100ae356c6a88a95152e010c51f8dfa80af0144000800b0a9632b2028c049001e05742ab80010026002c0289111198101460288001001632da028c00f009200cc79e86d50e6a1b0436987270026002c199906707da03541e583cd0a521d22027c0490076000400980550016174c83190f51b6a34cc6d281ff048e37641d38db680770144000d179002600045c2898b0026015466580570092004c00784170afe3fbc28a804f194a04d48968f1b166a2d2c102803a809f3fbc02b80490026003c0278b4b20c634842778d90809f013c0098c74809f0124027800e80af012402c8247001e004c02b8ca51e7a1b6438182991dfa004c69e40598026042202bc04904ce004c0078055013204d4896805715862b046b18fef0a2a08140e58d9f0cea3ccc2f985e31b5a035c111818b109634ec5a6815f11a9015e89681350092004c007857f1e7a05744ee86d30aae2a7454d877f0e4e3fbc28a8d530cea00cc45883d08093004c4c58c9700ae01940244057802600045c2917900930144009800b1982325405f90b6808f251473189428077003c29583bb00fe415422585a51c52406a009c415001e015400080990076011c00989ad1712012402c8b7f077603dc5c583a30a16167c02b40598002004c5c580130002011c07b8ce3159e459c36b876100aa2e2402489ad007602641d18a8d00af06ac5be404980020164009c0470076004c024822b225a17240b240498026011c0078055009231f464d857f1fde32441dd80610a5601da024c065008d004e02a805718f2015c0098049001e15fc123905b0d0a31ea02bc013008e00ec1d3814b074e099c02b912d0b91015e00789dd1919004e023803b00aa004c5888f1b18f204d41cf8ca88027011c007801315fe3fbc83191cf01e220f2009c03b008e099c00985c903222c4a023c055001633140238c9502a631ca023c00b001e00045c1822b017e015c6428b0b18e6459c36987271e7e32b470783ed13ee32da01dc00b0002011c5c1803b192a02fc02b8b0b18e605348b386d70dde086481481190a5a05f202bc00b000237d45c1403b8016011c02a8cc500022e0c01d841500ae2c2c87a8c7303fe042a02bc00b001e015466280011706055479e89dd0db23214381916b1d7208241ad8ca2808f00ec000804700ae01665bd808516ed015e000816f00021454007805517120f54671845716f22b3c66a89dd00362dec21b842f050609fc70d40478076011c115912d0765011e7f7800f00aa011c02b8c8b00ca31f402c8b01107612640bd8c550412143a02cc055191643d40ff817a80af0194023803b001e015402b8c9b040a03b402c8b1121ea44fc78d4057801e14ac1dd857f00ae018403bc0bd18d62c0c0a680a280c3003c1fb8c9300ee15fc29585a51a321df41f682931606473c62b4057801e08140bd4047882a003c02a8057196601946488205048e1fe4076403b808e018401d80bb03263fbc6488a55013a327a05dc03b00c2011c02b822b225a033c1ea8415001e01546598c9f18de082408540579fde320201dc061008e00ec14d800b145632b47dc845500ae063409183c51945015e01d800b008e01846568e2503463ee4515829b09ae026471e8bb905823cbc639814d11ae222c472806b161602f402b4061808e00ec26b800f00160264030822b017e02ec642852b18e60534437885b1e5e38f205dc03b008e018411582f714aa3ea4876857a80c30184023803b001e015405d80cd019e064c06e82b919162c0462a84991075037602380bb019a033c02080dd001e01540ff8209225632a46368c59093222aa06ec04709ae02640ac814d0285033e0238c8f013a058c63e409d808e027406e40cd808e02ec007803b0536015404c912d026a0bdc0668c9b141a31f428a86750bc60adc17a80cf14fe112c24540cf826a135c246849909a2315c1a88f2f150d0336023912d00c2003c02a819481770184023800f00aa002c6628c951616277441d8123190a126465188b918bd0186023803b001602ec87a8f1b03fe0d940668ca3024632540308c72819b011c05e84d70132473c06640bb817608ac89182b0808f00040238acf16ee037c042c00100aa06045c440478002011c5bc8173010a) (ReplayFast.packedGroup 6 0x11e0d5858f20fa2c6c06b88f08083163c11385b3116616c40068aa921ea16e41be8fc90342006c188912b1cb90036020800d0b1e012411385b3008e06ec02a806d074e244443483630d6210b484d83be808f089c02084af05ca006c09d809680830034024822700d20104099819b073e0ecc4884041844e00342c785b9137a057c1d987470b66296c00d8097099601042e489108083137c085400d8b1e0124113804100d2003431a8051076617242d986350b1e02244de865b14b6006c04b84cb008e0804030405183360804067400d8092089c2dc800d00a101a6808800e8083163c11384af0082025412881fb0faa04ea020c4af0b1e00ac0188033044e16e40208505085a16cc1df848d037606f408f875707da144c034819480830104036c58f044e43d42dc85b300da43dc0fd9119068e0d5c1a6826505aa0b0c07a81bb02d216b4447817511d501b62c782270b66012400d809706c606ec3ec80548083012411385b905ca06240c28051008212cc03680899956080406a406d895e163c3ec842d09da0ca42d940418092089c172818500a201b4100839f076603543318041083610b4023406d995601241138041083610b4030c061194901460a1820101b901060d083bf0cae12bc2c78f8f09d900c611390f501e100ae811814c801b010404440078afe02340dd802b00a208140e880310396076c07e8fe501b23e2c3be87810f061e1c3a186c10de6384c3828199000e067413b800d03060e941cd806d02ee03a405d82e30e0e02e438740fd8a4a14ac712814c81b3072c0188205205a3f9205dc4c10976454c1f98707236e1c3a028c049017e014479f814c80a3014407880bb1d4600ac2958039011a15fc0d88665041e465c1f689f7032902ee0de808d037600ac02a8b31020100ae015816f04560122015c1bb011a15fc01580d902f60824555898b017503660dd808d01b2099c2cd80fc81b306ec083808c805700ac0dd808d155205342bf83bb037a0154040865f1e0614341d381030eaa1d64209840f02821d740e181950d56144c23584fc8057036418a854b03d606ec046854b1c4a14947dc844b0346047c01580d481b303642a591ef0325041e104812b045d036606c854b02f5036604681bb04ce12bc2cd812b0cca0e7c1048151076e045206bc3ed03290236007810701ae048c0288135026214542dc816f038a010410f818501b20232083c0d702a6041c0ff8097008205ba0a9cfef01ae3ae40c5410781ae048c0838eb90325041e0838eb901ae0372083c51501ae048c75c818102ca041c0ae817b01aa03ec11f815282bb14541cf83150b3603541d984270cc2011e06a85b90176142c342804682a719d42cb8e92820f0eec2bf86fd0df61dfc74c865b0a22135405d91a50345023604681070eca06942a48f89056a05c416182c104ca469a06cc041043e036206bc0d7001e3fbc0a640d78246054c1dd80510afe06a40b1815d1e66297407b877d03e2035c192810a83a3014407841a980a203c4024857f040a072c52e87870e0a09dc1d3805482a7048c2bf800b03a208140e58a5d0f0e1c140998a4f02a5048e032800e80a337d479b82211c4a14947dc844b1e36046487a81ff017a019c2bf821900a2323c33285a90f06384c25f84c10926123c28281a90eee048a10cc22100ce0864671800a8433088410c8f371f72112c78d811902862ae424785d30215088679b82210ba643d40ff857f0376070c55581b0844308840a6852b23ee05ba110c0bd00ce002c1fa840b1e3604c42e990f503fe418c0ca81c3037a0ef424c80810e25086671285251f72112c0338ce30ba6002c78d811921ea07fc7f287831c263d840e142178826123c32f868509ca1d7c3da877f23ba2ada10ac3c32159084e1028f8a83f301240dd8f4500a907d6105804883e745bc1a040d9830a036491780f505fe3b1a000c0010fe907ae000856a83d300045b641e1800227920eec00115ed07660008af883af000462441d1800230ea0e7c00115dd073600089de8393000460441c5800227420e1c001180d06f60008bf6837700045fc41b180022ffa0d7c001139d06b600089d2835700044ea41a9800230420d1c001181d066e0008c3e832b00046014193800230aa0c8c00115e506360008af0831700046174181800227620bdc001185905ce0008aec82df00045fd41658002276a0b1c00115d505760008c1a82b3000460f415580022b320a9c001189905360008c008297000460541478002312a0a1c001183904ce0008c228247000461e410b80023092084c00115e903de0008c2081e3000457340ed800230da06fc001186903760008c1881ab000461c40cf800230c2066c00115f502ee0008c32817300044f640a38002278a04ec00113d5026600089e8810b00044eb407f929224e41e4893c80f7049c70b407788463d2202cc44d089e1aea02bd23d05f22a2c1d9404f913a1a5c44d4027886e030402c8027086e030402c84af00ce0144217917919c6015c000840b00fa16e40308c450776013c7318677076617244158cab22aa253c093891b215613647d140618b720e9c342850b104d015e21b80c100b212bc0338051085e0ffc30291790b72015c26684d108a6018402a83a70265018600083b3115a1a4c1af847111c2138c26d850b04163142013c00122f2)))) (q (q (q (ReplayFast.packedGroup 6 0x157c5b5850b10620d1457e8119182e11cc80240ff88ae0022026c039161e048c07e800907ee030c893855702aa115c58383bb022a104c0b1807d095e112c2bf820b125e415c02690a11d2a14a436686c50d9608fc1f7878f0e2207543778de70e7216f40a0876d0d0a13643fd86688013048c07f8ace8007000c0049194820304a457f40ff8016058c2258aff0286082c7a2810081b30b1c16b81ed0a71033606c80ff019a05a4129819082d300e40ee80fd039e3d1457f4101931633344228b5e81ff094c2ca841d131603f401c8123011e040407f8021171a1c7c406845d0d2103fe130859501fe054a080c98b0201023e1308013083a115422d82ad02ca3c2c29f808e82cb0ab41308595083a03fc0108b8d072e174206cc44b131603f401c812303d225cc4b88165160e05a456e845508b62b942c980d902a614947858de304c203fa0b4c09902cb262c091825315ba00e457081e908960594295810115a905960918ae501b3048c07e8ad713162b7c01c8ae112fa2ce409180fd15ae262c56f803915c207a454780d8822f045c00f815a82c703f4581414380722c3a083c2c305f2092a07eca6501e1026622b8b06807302647a18038812b16340a940398072058c0b9407b8cc6081c0a1403995fe058c0b28b0700f6002c04c898b021200e42848095025203f203dc09914ca02642c7834300f602540c6820d22f2042457f81270f46086c3a380cd020e22d428584cb123905967b8809880f7058c0668095006a02642c48aff00f606341a1823102d2064203dc16315fe0254066841d0b120594093807b03221b2c8bc8c170dde042440c87ea82d3418432d916f0a1a04a476288af0212101457e4165a3921e5c28686630d9604247098405115e2bf20b1ca650131057e209836c82bb0ecc09e88c282ab048c56741438a1a04a450d84bc826b0f0c70640998132181428281350d6610641ed8b030246004c4c58297037e2bfc0618f4921ce11dc23c84730ca2050c56f8ae515c61a144ab896512b2227c1f7873b0549050e5838155001502664c5812301322b7c0f4833b15ba2c0c5728aff083e23742828013028610240ae8ad9025626243ad86f10fbe414c0a08ad1095609540f7879c82bb050c09181e9024210220a1cb0302462b9457f83a715be07a409a8ae30ca22a641d988ad0b1e22cc11287c304b20dec8ce824a81332bfc09a898b16060264282851502be002c4c5801302862c1c0aac58f006e04a40aa83b90cb60b742d785410a6a05747038afc82bf107420f842d020e03341d3887082bb422c36586ef02ba20c48298225195505765b286630ea1055684586cb1c2604a48b1882d021212340a9c41f0771050e094801322023f6435c802d089642bc386904682770894525413585b20b1c16982d70bd618b429c8dcb0a8a07b2099c29315f904c61308e750b2a0ba480f4123806203c2090c71f04c208948bd80911dfe00845c6411f87da490c7919106822b00dc0178b0682230eec36487290d8a00bc03e840f238a3d02085c60f0cf1041e06681090d0a0762081c3ed085104061308595048a1c7a07ec48f01eb17d43d140d99d662b5206bc3b90656488206ac41f1fb2150c22d87d1020902ee2c4841f0a8616bc1e98455093902e61eb8409003609848468b8c81471c7c25384f50e11027e112862a813b114c770409991ba025e21b800d018502560068154811b02d488a4085880a19cc0d982b280db3e642724069883e1942030d1371c2a458a011cf110a9d004e4c58005838a436400280130bee28240ef80230399004e00288dd013a099c16482cb04ca02640f080050be21a5434289610a0e028c09091ec800b0b242f88695057e00140f08099010a02743428061039a17dc13383a7076a2a62002c5150a0a0b242f88695083e01b4517800515662aec540848f002620b44e580b50865004e03682c90be21a5451780051566077c56584130a2a2aec24781111502141414e829b0cb6004c0468ac905d615fc655837106de046411189cb00fa01a2046c65b1566145455d808d0082272a046c1df07762a0403e812920de1b3436287030d0e16ec411907b153e44bc655408980fa04a4034d06f0d9e0c82009c65b0222077c28a8abb150214140098ac9129e41ec26940138826123c08881df07762a0414e829b05d632ac423837106de465474181190d8a2a7c83782351395001628a85f10bce0b2c16482bf059a00143958a7114fa299c3428111129e0e84531907b0cf229e432f8966800b01a40028a090d0a004a034c2c9057e099c1d383b500d101b616485f10d2a0afc53283b5145e17dc52289f9074e01a654c8a3c80c3077c08883a7129d0146028841f00a9014620d8507083e070a027c04f113d011e47f88fb0d2e23f2020c00d006302d46fe400d801a00ae4c581c2801b00ac018800d083a162421a800e801b00340a54031801a052c0dd841d09ae010401891fb01e10106095811f0362162420e83b9213e08ec8308e01038a06f439186170a3e381a018c0330a12162420e83b9091e135c018823b0eae0fb440581948063003411384af0296107483083291c01003600680bf0f462214800801b0466163c0fd835703ee093c3d7864d0626189c04f400d806201242c7800d155200ac11385b10a8214d4459804102de072c02382010361) (ReplayFast.packedGroup 6 0x12646988ce808b01dc000404394ca000201dc987000100d61628e36804f47d4000401d8002129c0ab8391022e1c8200dc95f00361a9c351894a803725343548962802337f4000400f800212ac04a400d88260074762400b800202d485b40079a8a0e12002c20b1fbd00064c5801b029a00046ef800700060304002800b0391001601a8007000600140f480c103f1001e0028007001a019c0f480c305420652006cddf000100160038035000200140ca800d07da25d4001400d837600340e481ab083a009c6ef80bd017e000c024872d02de164402a865f074e255449b85e5026a015c766400b806a00340f480550386012403d81ba800f311c000c027001e001c0e1801b000a05340a58001002207a2000c00100aa052c0d580c1001600ec51d816f086e1e5c02181b080170fec0e440078386006c005814d0296072420980070afe06ec04481e88017070c00d8045001a07a403e800100ce123c0d781ad029a052c02483bb006e104c0dd8509025220b483781f30d9a1b1436580a90e061bd4371871103aa1bbc0b785830406016400586e1037a03bc2da81b0808b00340f481c3091e006c292814d03761424416865b0209006e0e18027001e006c022800103a60652022c5610036065201ac027001d006e013800f006a006c225804500ca07a479c804880cb0194849804880cb000c01781f303750116225804500aa01940dd81c9108a1544101816e80cb3d140dd4045889607a40068e250a4a072402a8a8f0a9605ba01ac01b006a03340f44011801a004201ac44b008a152c0dd8027001e009c1de8065006a07ca032c07d019e03b406f80dd232a217a022d101004e00fc000800e8037009c87d801b0002051c1e98fb919aa14940f48045019e3f647f381d68037009c007805507a63ee466a81e9003601142a1816f03921e5c0d88f1703763d14024402784a601940a58027002614541ea8fef08ae02cc0f483d30a4a3f642a385371da2133432d816f1bae0722032cce3004f06ec0a6851500ca009c04d80970391026e01385151316070c04d81e9000e094c0a5409b800600cc02480831d02030c36286c921fe1cc43608729032a0ccc7a083ed081a039c225871720e5009e28a8253004e052a032c51501a6000c0a68297032a0fb404d806503d101ee247807b1e8a14344168831035607140e481b10cb606f4065841d0b120ee43ee85ae81973d142da81c8805703e44904001805601540a58001000603340f4802f01c606ec82381290d9a1b2c2808e131dde402c0fa844b0a4a032c07883d3031503c62a5814c81c7052c000865f0afe000c066924703d100ae0a58001019a07a41978054800300ac24781c9000603340f4802f00a2000421980c30f46196c86981290375000606681c90056123c26b800501c601440f48003005e106400080f501e2056207ac48f005e0a8407b80f1825203d2000c003029603340f481c90056123c26b800501c6100402880fd1ece16cc2a280f1000219b434680550d0a220c216896081e303f47b38525083200bc0788ea881fb123c20c805103fe3aa43658e1301fa468c32d84bd025a08940d840fd805e1494078c14d0d921ca4089819481c701440f480030a863f6422580e323463d9c32d81ff03fa12e2071cfd90a8610bc219847b018615ec2b882810c623d42028c50500a210ba066c00d0296004600381c8801314ac2d5400381e2048c567833b161604040018b010286002408a80030022022c3668501160e14ac66e401181fa0472005c1450ed20a44484817d00220ddc191819e8007038c19d800b00122c1c1dd8115028601f44c580fd00062c0c586820b232a3daa001c0031d662c42004c14306760334005816301c603fc105800907b22cdc1e986430a4a1b342808f4b16d503fe105800907a63354292802d1e323f92071c33b031d03364c58009009b0ab41308595083e33542e8801704c6240201cceb304c2107c73a80af0042016c7ce825f06120582001c33b0072038c07f8b0f160a0334005804d0cca15fc74685a700061df207fc00b131603f401c812315c22b7c56b8ad90afe2ce45558afe81df0e7c76d827702fe052407740e38676262c07e80390246038c5708b4316c22d6c653848f15fe01ec5b440e3867600244c580fd0072048c0718b0701fe002c5b18b4915c6123c66a802d0616142457f40ff84c20ab474f8f4f14922e32071c33b01c6262c07e8039024609843f68e9e81c7262c07e812300162d8c5a48ae3051e2d12066c0fd0f91026677f83551f3901364c58b0c801303c4004815501fe04540b1814303ce1b1402680cd162215fc07181328013055407f811502c6050c00481e70d8a013403e80cd1316266c4ce8b6323261164229848d0131038e004841f182e145422c8453002602cc77040999dc2054a026c0090132058c0aa8aff007201345a980cd16aa15fc4c58b510826082c4c9898f00fa112c1dd9057125e1b3436285290a4e1c0c3c781d50e22125439f8b570ef21a1407d85bd04864372026caff0012013404c898b0212058c0aa803916c2082c7a48441224e03345b1899d1336112c2b99057166a1b3428087030abe158c6668fa101f6329411f80e303c5013602680cd03b2017c0aa816300722d9c105899f1342106400491271e92110407f8b0720ae1b3436587030dde)) (q (ReplayFast.packedGroup 6 0x12140b2845f23760fcc1ef409d80fe00b403e806f0166032c04480fd07da06448248fb10d8a1b2c2928e13131603bc8ae91630afa196c2d74095a0921b2c70986c500fa0a548ae40718b1e41fa016c0b3005901be065808900fe00cc1f6804b012a1afc399806f00e203a40e0804b00fe0fb425780b3005a038c28a809d01b2046c85c91851f621b1422585250c121b8c057849b01de1034149829107be14643228450815f02cc016807f099e133409b836b06d219dc0d3811d0f1a02f204ec51501da01fc04d872b0942305c057872f0d9e41bc08c84d1099e186404e40af8136305c2be84a10a2a01fc03e80e307da12bc1dd877b05c2071c30486c5015e1d242ff833d01bd02be304804b081a0fc41ef87110a2e125c228409580fe0fb404480b30d8e00b485c919f01b1023e4868689015d01fe00c80f080f7234435288ce80d3163c0a9404d88261c4a021c68500fd00fe09084c4803300fc00180190a4a150c018809500d2010c668800519a6094c13c804c8087026c064803f000601ec04a8043039601a410180a1074e00642a187bf0c8640d4366404d811e0132050ce811c3a293a034c069013600c4050406980622e2c04a803f0006010c0e580310032150c03d852504262e1a021c0310a962de40cc8043012a152c03d803f00060064292809b1e8a001403480c91abd01a602180190a4a02541058199007e000c74086cd0a0216942be815300f61c0c07d823f00d21b2c37791b91e8a004c2a582531a9e0cd466c41998a963232034c043012a00c42a5803f000600642928069176e333400282791ad101a6018854b16f20254021807b002600642a385370a9600fc00185251e8a082c74086cd0a0216942be81530f8e3212021c0190a86152c644400180d2000201cc001008600e2047c0010086023a0aec04302b9054e0a980008147028c000404d809a0002090c1210001026604c8000832b38ac000408d811a00020c9c0431cc9064602183ea8237010c08d418f83c600020c6c8530001062e7ce80008313098c000418389e200020c0c0430b9105fe7598000826304c4000417b971a00020bbc33b000105d6021870a82e7010c456417184b200020b7c74b000105b60218bc682d3010c6474165808632720b1c8dd0001036e06d800082b7449c00041599e9200020abc7a9000105566f38000829b056c000414b99ae00020a4c043227d051e38f8000828b1e7400040ad815a00020a1c0431b0902c605880008267010c505405d80ba000202dc05b000104b621580008247010c5e1411d8086326208bc0431af904560218d0e821b010c6c04109808635ea080c0431afd03fe0218bbe81fb010c64a40f78086342a07ac0431b0503c60218c9081df010c64b40ed80862832071c043140d037e0218c9a81bb010c68840d98086315a06bc043171d0356130800081a7010c1d940cf80860ed2066c25d0001032e0218c928187010c0f640b7816e0002029c053000103060218d48817f010c6a340bd808631f205dc0431a9902be0578000815702ac00040b982ae0002052c0a50001029e0538000816b010c5e040b3816a000204dc41f0001017e02f8000812b010c64e80430032150c64c80430002026c04a80310032150c2a5807b0a4a02a4059808f009902ce2a580190a4a01ec0188095013609e4054c0431a9a2f146bf821102520c5a04dc043012a326c0008043141200642a385370a9600fc06c8482812b010c00c85431932010c0188b7b0002010c2bf80190a4a152c2a18031012a025c50485470a6e107c04d86cd0a0247542d2865b04222a2476883b90b321f5a04dc04320ba31f204bc043177e35f47f38d46812b010c00c854300f600fc0018525012a00bc82386cd0a023bbc64c409580862dec018c0310001022e427886d00d6218203dc001002202d401f800316ee025c00080891362022c75486cd0a02019c28980b300260064292841f012a01ec2a58d00812f000404480670116144c05980130032149420f83c11f82039c29b867a812b16942be80d68117152c03d8c77011226c403d80830032149474080050d9a140463d80430002107c06480190a4a3d2c69b8165009902260218c6a80f7150c00c40078086001a03bc00100ba06dc6e9402b80860b0c6ae4019803209e401540739dfe0002015c00100860f4c22b801900563894047402b800200641e9845707ae005c4c580b901750066000804300320f4c22b845508b63c2c0098ed701b203541128faa803300041e9841f085e11ec2bd800100860f5c00b841f00f602c41e9845708b610bc553898b00d211ec00884550032378c7858e2500263b5c0b687c301b215c401581b903da00d40398077047a0b9a03dc00107a6107c217898b00d211ec2bd800100860f4c22b841f08b610bc553847b1e16389476b816d0f8615c4490802b193a466c655823d156a0932039c00100e602c477d80778caa043414585f880e70004052911e805b010c5bd402b87a611ec2bd804300020f4c22b8e25027204fc08c841f08b62a9c31885570a2611ec22a83d7005a378c78580131dae07043e1892b02da00ac64e8ccd1eb207fc1a98efb1f3a08fc13886fd0df61b1c3a1808b17e63fb45fa403f800200fc02980b721f6421423e807280cb010c68389b11739015e69183ed1a5901566d483ed1b39) (ReplayFast.packedGroup 6 0x252c44b915f05c500160bb815908d6141400c80ef00ae00141d3807b021a2a646d9400582ee34d468f8cfd1a6e14ac002405782aa05040ac845f005226c404386c50e82015c69f82df1a71015e4d880870d8a1d0436685010002196c8f3814f031a02ea01dc177003200047788570803f03bc03381b5036e05dc16b82cf0596006416a8001003e08941aa85e51de23bec3078dca803f05dc00082cf0596006416a8171234e3bc40858dca80370be4015806701dd000600080e30056034c00d82f902e6032c07780f300cd000601d800100e2007a01dc011016e025c0168057074e031c01d401f803e004405b8097005a015c1d380b30032041c49b401f802202dc04b802d00ae00ec00d81c100f6412436486c1014246b465d80a7002202dc04d80010036007c490808f059e0b040758066814f026c4c580d68143004405b801b0142015c04b802d038201ec00c8cb1003f006c2b783010c5a00ec00880b700ae41243668703012e00b4014814103820e9c009809b000216dc0ff823704de019c11f801e8143248404d80a680af00ec00880b7012e00b405980190136006c0e08b77136201f475486c50d921b040508d1d1e26015c49080a7814e09e406840a78136262c3284057803234742b7856d131634848ae857d02a616bc39180570afe3492050c097002202dc0598b77005a26c400d81c1248631c201dc177002202dc04b802d0166006400d81c100762ddc4d88d292486347a04bc09b0036017c04b8921188e19440a6808e812f15b40ad403b802202dc01683a7126e006400880b7005a006c0e080b3000e01ec01d8071000101ee10580a0800f05dc003404f82ee34a41f68d1e807705dc07e400785562f42000c1770002006c0e08011003202dc059813d024a231c3ca818100f62ddc04489b10ada490c1d0815b1a2900060b18001014e001a000c98b002202cc0008007924218dc003401f859e05ba003c1631316248423d8477110e006c2b6856f0c5a001c009809b1082101c0c38e068003026c720800101f20624345801f235600ea003c011016e026c00d800701f2012e16782c100cd001e00880b3003624842b78175020a001c3d3403b9c821a34348810f003e062200dc03b0162006c289803b0162248404d80c08077262c05c80d3007605ec010804a808f02fc08b852b012d00ee0778693005602c402381630fee092c01d806b009d03be05b8010817300440528075016202e405380ef008d037e2bd80af01be39aa086cc47199d041e5ea83ed17bd00a6094802881df02e405380b101de01ac3fb40ef814e064c17d804e814f004405384f3072d02e60c982fb016202e4077806b020e25543518952820f064c17d80ef00d62542077c899113a1a8c44d40b9816203bc0bb838903260bec0b98019020e02e4348845d0915041e24484f702c103ce0c2821d0295030606886508163058c00880b10aea026c31c851308ee035c0ac80f30056034c07a923d0ace0c1c72540b18022006404d856902b618e428980d701e600ac06980f5032648f418380730162392c0108aaf018102460c48091016103f66d383ed1b3503ee00880b7188e00b2079c011016e026c28984810ca203ca02ac177002202cc05b801901f61a1402a8ee917ad03ee0bb8bd31dd23662079c0fb01fa1a6c079895681fb22744aa806b11f903ee00880b701ef24dc44b806b11e5023e07c808f0d1d03d617e80ce81e305dc4d880f681df1a64407407780ee065403340ed82ee177c2f4867881d305dc08c816681c70b1c16980ce81bf11a40ac40dd803232d206cc55f02b5035e06881468183159c06085550ae903461cb8e410289033611f815481970afc16480ce81870f0c08540ad925a1e4c4a5403d9a86311c6984003807a02dc065800280eb026c02980b70159019e03380c2800701d4001407980f2000a065c1e5000502de05b8002807b00f4001405380a6000a064c12502b903068ba824a817b141c10b4085810a131205dc05f229902be17e810680c304a403040a9883625aa04fc80b0989007600e8e62812704b42e7407580a601d2047c41b01a1020606a8ef680e703348bd406d8166024a025c0730692062a024c38b05f2033a013c08920921b2c70986c50e821b342808129005a056423784691e1a056c2af856308be017c3d8800f018a1cac01382df021a3e841978169031e0302013c143244603d2007c02d00be003c3d880de801f00b404d842f02b213ac0168159013610bc02580b3018a1cac234802708ee0124047807d010205a406b800f1cd604ea024c02d02b2117c028809b085e16e403f804b016603141dd872b08d2009c23b81650ca2023c0b48049016a104c247868500da15f404f4049805a026c217815908ee11a4044812902760594016815b0abe031404d872b0a8204d47d6892100920524315408f8b72026c3288165095e022402580b300fe0c5409583a301a6023c1e18e5d027e230204ecaad014a1dc204ac19101f9023e490816480df01fc06e8143017614ac054400d82ca00340af865f02da1d7c79a811480971acc016c07f01960fb4016809b02ca377c85b80df01de16e4342808f10f500b604e802d00de02cc03f80cb01c604cc04480fd023a0fb4025819120921e348c28fb10d8a1b24365844b089a1cc43608e13012a0ccc07780e70a26))) (q (q (ReplayFast.packedGroup 6 0xa8c36686cb0e061bbc0b1857b0a0a07040be924304de05040668da4801305dc000800501360f0c33e860f1cba206c00f80091029007e0bb8007003a262c000800501360f0c33e860f1cba034c6238e630af62a640e08d370a66363200ec17713160014000809b076e0f0c7a98e5d0022034c05b807f005a042402f809f0042010c080401b82ee001c00880b7000200141db800f005e00640418ea9208e153c03240078012001c28281628013001404d84c50146035a003c177000a00440598b77030200040038e63003a144c0644007800e05dc002801100020edc05b80b3001205dc00780fe801305dc002800101360f0c7a98e5d002202cc5bb818101a600644a3893b079200a45eb4007800a00440598b770302034c49b4005800a08740bb8007000a000400d861b0011006e0bb8001000e00144db810b003e05fc00981a7003603b42f2881502b6056423781b9031d00860008e63029a1c8200fc177000e00140008617001326dc33c4007800a0004409898b02ee004405b80010cda19cc004802d000a151411b85b10b16414400980190c1a010432d80e10a0a2054316847b08ee3eac4438449246a25bc0e08007003e00bc869848f092623d40068ce4803f05dc09c923516ee0e9c463400782ee004402080050a8a08dc070860d0b62162c000866d0ce6002440a847b002618b47d58477110e04e491a80b7005a00640038b7723a62f42004c0c50011001e0bb8005046e03842a285b10b16004405b801300321834000867300822054316847b08ee3eac4439235027232b40bb802d20de230436283a70e6234dc69480f1023d001600381470009001e00280fb01aa05dc3178007002202cc009800501de04b40008021098a024402d805d0046417c160801f010a04e2011c589012619cc26280130aba0bb2010c177000e00440598019000a03bc0008ef10a5e0084024804b20be008c40884030b8a15c2011c17706ae055c09c402182ee0014000852f00323bc40038577004217141b08196804309ac1b583570101007e31782db00ce0e2c13540078002001c1aa801101660014096809901aa051c0128021012203a2003c01101660014040830902ee48d2002c011016e00140008539003e19b43398007001200b2003c005000e008c4c58539003e0004336867311fe00ac00880b300322ddc01a86851a0634947bd8026806b05dc00880b316ee00646998d21001a0024695402b80260e9c03988f3019e03d406f4027801234ba011c023002200140038539003e00043368673001200b40e580b30032262c5bb8d0319f633fc67c89b1044a1a141f68916804700140038539003e00043368673001200b40e5898b02c60e9c011806b004e09a401a8361005627843204035862a000448880f706ce12040564027805a0e9c0088505004e24944a780f7014a015423c88e907da355c49f4027802200ac057824b247a120444940238022000449b8361015e245491e8269124d007e002817700320004778817701360004061857a8013004c004401b82ee2574000400782ee00440008e630e420534059805f005a191c6a5827b003a0014003836b246a09aa003c0010e420b3c731814d0c5e0b4416482c10042052a002c001000a398c390814d059e0b040338052800b007c17f82f306020afc16381c101de006c00080050cda19cc004802d058e0afc000866d0ce6058c004850501de0c5400380230d3e009c1f68029006a26c4112891e806b0e9c82480ad1c3a4482014c011016600645bb83a713162a645e940278022058c28280b30032009c5bb83a713162a645ee4027804e153c754904900c9009e18a80010cb61b3436587031c2622bc01383a71362314c4c68270804f44840564023802202cc07780010cb6008c6978be1108600a4246848f028202a46d64023802202cc00c80ef00462ddc5eb83a707da24da011c01901de000432d800d1a4a210c014848d091e05040548d9e801b008c8d64007800e03ba004c0d923160562003c0010ce619b415f82c7062a1a7c003800901e2080c1d380ac8013004400c80090d9a1c0c13b8271074e08fc027815513161dc401a4007802202cc00c8b77000e0e9c06c81591dea015a004c177117642ac08c809d0a7900160bb80110166006400f82f30602070400d8315000a08fc0068027175e002413886fd0d8e1dfc01d8d9b21562f9a01dd21d000100260bb801101662ebc00c80010cb636e46af8be900123672013c011016603bc013803b008e2ddc7108d02808f004405980191e8a2f5c5da852b042500ee0778d3f17e2359c1d390490406237a013c01101660064000865b004e00ec1d382750dfa1bfc38086c70d821d1482485dd17662f545f68df71e1a2f7a01dc01101662ddc87e8d00804f004405980190002196c2bf802716ee26c41428e94804f000432d83a704ea1bf43bf8e99040a02b2006c177002202cc077807f005a01bc0ac845f063a141400680270246262c34f80bd016900360bb804700fd00160bb80010036004400f83010166026c17f82f305860704077865b00760c742828aa70bc6159c0ac815508d60504002808900de047404a857f001a009c9238211017d00360bb80b5001a03fa002c177003203bc0008011063a026c10a82c300762a9c2f18567134602cc18a800516ee0e9c02bc92d1276) (ReplayFast.packedGroup 5 0x1404011857f02224262002c00f0012008c000801d0002001437686c71d020082002c00d00020814104820b00c603640ac846908de03140028013007e02cc5548044801b008c000800d00420076059804515520542006cf0d0046000474081290d9a1c0c026823f02aa050402c85090035000600f803d00420004019800f1316006c206801d0a9e003436286c903821cc4394829f130a044a00ec027001e3dec0144001801e009c00080431e1a311c0b181590036015c282845f003a43f4014c8b300710076209800f047e05540a080691166123401c84e71d0a44a2000c047001e153c36287410d9a1c0c786801b005226c40288001082600740264029804e22cc0138129001e153c36586ef1e1a006c28480590282055411f8e13235e196c3668703005201c40024029988e04a4786801b02b2117c00780e5005200ea01ec041004d005600a808a8003000401e40138026063a02ec09b0305016e04d80da80b300540be4057800205dc6de40198032000469340558002334a027c01502f1013600a827280970004698404980022f8a023c001197d010e00081771b5500fe0008bb6807700046b4403982ee00046b040378002323201ac09b015500ae00c800117b100a60008015091e104c1dd807d0a12412436287410d0e13940b285bb1235009e0008cd0804b01842ce915c804300045c5401582ee000400a801f077600240b281811716331c059800b044602340208ccd191a3344098848f040a14ac66987c10099005600a80011316333200ac1770002007c0048165073e0e940c08015198e000426b803702ca020c03e83bb2116142424781f319a21b34362882d0416465437a8cd3004245746238cbe80430004668865d089e290c52381650b02167402c803902fe1c1c05b8c8d054e0f7200ac001003e00dc0b280090302166c00a80232116142424781f3148e1b14416844f007e0084669863d0b0601643d6812e804700040bb8cc68043000403e83bb0d0e334a00fc00101b9007611f818c80370004666401180023412007c00102c900260008c7a800f00046a14005995600060bb80010cb6001400380830012060400780190f2a02240b583a10d96345c70984391d89003e0028009030202244c587fe801305dc0038011016e000400283b70012003c4c5801d194a081c00d86cd0e06026c1e1867d0c1e3974745857a803b002400d86cb1c26001c00080050cb646bc3738c6c801305dc4c58001000a026c00880b70032001c32d801d0012347c6c38d9905461b343ae85dd01ae3672004c177003a262c000800501360f0c33e860f1cba004405b8007001232946998127040e)) (q (ReplayFast.packedGroup 3 0x80c0048005001a04a4726804e801b42ac00f400582820012005c23f0015001600280070069002e0008074800f000405b400580a6000600f8005008e001c0008005005a3a043648729005e006c7bd800d02260044009803a800f006c002802d0002001c01f802b1e660122003c007000a00b40118001016605441118aa9001601b400b805d058a016c0b980770029001e5bb80b30262006400d8005005a000402580110206001a00dc009000a007400f8047000a00b40008e810d921ca4017800d02260154009c01304f2006a00ec1950041004e002802d00023a04362820b00fa0094011400d800a00b40008e810d9a) (ReplayFast.packedGroup 1 0x5006e000400140058062008400380010046003c101800501ce01e40e0800b001e387c0064005801e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27709 : (runProg 6 (evenMask 217) (s27709,get4 s27709 0) p27709).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6275 := (m.poolC false [12, 46] [58] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h38 h56 h74 h80 h85 h102 h104 h108 h116 h120 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u116 (R u108 (R u104 Z1861 104) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s27709 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4407 u56 56) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1106,(R (R Z6178 u10 10) u74 74),Z1106,Z1106⟩,⟨(R u101 Z1896 101),(R (R Z7043 u10 10) u74 74),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R (R (R Z4899 u8 8) u56 56) u120 120),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1239,(R (R Z6346 u80 80) u128 128),Z1239,Z1239⟩,⟨(R u108 Z2268 108),(R (R Z7205 u10 10) u74 74),(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R Z3210 u128 128)⟩,⟨⟨Z640,Z5415,Z640,Z640⟩,⟨(R u91 Z1429 91),(R (R Z6750 u10 10) u74 74),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2433,(R Z7408 u80 80),Z2433,Z2433⟩,Z3548⟩,⟨⟨Z830,(R Z5970 u80 80),Z830,Z830⟩,⟨(R u27 Z1570 27),(R (R Z6908 u10 10) u74 74),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u37 Z2706 37),Z7679,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4548,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 Z1128 85),(R (R Z6198 u10 10) u74 74),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 Z1995 101),(R Z7073 u80 80),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2982 121)⟩,⟨⟨(R Z324 u8 8),Z5060,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6400 u128 128),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2311 101),(R (R Z7239 u10 10) u74 74),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3274⟩,⟨⟨Z679,(R (R Z5504 u56 56) u120 120),Z679,Z679⟩,⟨Z1506,(R Z6782 u80 80),Z1506,Z1506⟩,⟨(R u121 Z2525 121),(R Z7448 u80 80),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3614⟩,⟨⟨Z909,Z6024,Z909,Z909⟩,⟨Z1621,(R Z6940 u80 80),Z1621,Z1621⟩,⟨Z2771,(R Z7762 u128 128),Z2771,Z2771⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4708,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1154,(R (R Z6228 u10 10) u74 74),Z1154,Z1154⟩,⟨(R u121 Z2093 121),Z7132,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u104 Z398 104),Z5139,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R u91 Z1379 91),Z6682,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2355 u38 38),(R (R Z7278 u10 10) u74 74),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3353⟩,⟨⟨Z724,(R (R Z5734 u56 56) u120 120),Z724,Z724⟩,⟨Z1524,Z6824,Z1524,Z1524⟩,⟨(R u116 Z2578 116),(R (R Z7487 u80 80) u128 128),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3665⟩,⟨⟨Z989,Z6084,Z989,Z989⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6977,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2830 u56 56),(R Z7852 u128 128),(R Z2830 u56 56),(R Z2830 u56 56)⟩,(R Z3989 u8 8)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4788 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1190 85),(R Z6305 u80 80),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2181,(R (R Z7183 u10 10) u74 74),Z2181,Z2181⟩,Z3173⟩,⟨⟨(R u91 Z554 91),Z5221,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1396 27),Z6728,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2398,Z7340,Z2398,Z2398⟩,Z3432⟩,⟨⟨(R Z773 u80 80),(R (R Z5849 u56 56) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1541,Z6875,Z1541,Z1541⟩,⟨(R u116 Z2626 116),(R Z7556 u128 128),(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3754⟩,⟨⟨Z1029,Z6134,Z1029,Z1029⟩,⟨Z1788,Z7007,Z1788,Z1788⟩,(R u121 Z2931 121),Z4211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4456 u56 56) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1110,(R (R Z6186 u10 10) u74 74),Z1110,Z1110⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R Z7050 u10 10) u74 74),(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,(R u57 Z2954 57)⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4914,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1250 u120 120),Z6356,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u108 (R Z2274 u100 100) 108),(R (R Z7212 u10 10) u74 74),(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,Z3234⟩,⟨⟨Z650,Z5432,Z650,Z650⟩,⟨(R u85 Z1481 85),(R (R Z6755 u10 10) u74 74),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2439,(R Z7425 u80 80),Z2439,Z2439⟩,Z3564⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5975,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1585 91),(R (R Z6915 u10 10) u74 74),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u101 Z2729 101),(R Z7696 u128 128),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4608 u56 56) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1132,(R (R Z6211 u10 10) u74 74),Z1132,Z1132⟩,⟨(R u101 Z1999 101),(R (R Z7081 u80 80) u128 128),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z347 u69 69),Z5071,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R Z1331 u10 10),Z6469,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u101 Z2320 101),(R (R Z7246 u10 10) u74 74),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3283⟩,⟨⟨Z686,Z5587,Z686,Z686⟩,⟨Z1511,(R Z6790 u80 80),Z1511,Z1511⟩,⟨Z2558,(R Z7455 u80 80),Z2558,Z2558⟩,Z3635⟩,⟨⟨Z932,(R Z6028 u128 128),Z932,Z932⟩,⟨Z1631,(R (R Z6945 u80 80) u128 128),Z1631,Z1631⟩,⟨(R Z2778 u38 38),Z7785,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4720 u56 56) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1167,(R (R (R Z6232 u10 10) u74 74) u128 128),Z1167,Z1167⟩,⟨Z2112,Z7160,Z2112,Z2112⟩,(R u121 Z3136 121)⟩,⟨⟨(R Z429 u10 10),Z5146,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u91 Z1383 91),(R Z6706 u128 128),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2368,(R (R Z7284 u10 10) u74 74),Z2368,Z2368⟩,Z3375⟩,⟨⟨Z731,Z5742,Z731,Z731⟩,⟨Z1528,Z6837,Z1528,Z1528⟩,⟨(R u116 Z2582 116),Z7507,(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3708⟩,⟨⟨Z1000,Z6096,Z1000,Z1000⟩,⟨Z1726,Z6982,Z1726,Z1726⟩,Z2850,(R Z4028 u8 8)⟩⟩,⟨⟨⟨Z149,(R (R (R Z4809 u8 8) u56 56) u120 120),Z149,Z149⟩,⟨Z1202,(R Z6312 u80 80),Z1202,Z1202⟩,⟨(R u108 Z2198 108),(R (R (R Z7188 u10 10) u74 74) u80 80),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3181⟩,⟨⟨Z570,(R (R Z5264 u56 56) u120 120),Z570,Z570⟩,⟨(R u27 Z1400 27),Z6732,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2406,(R Z7361 u128 128),Z2406,Z2406⟩,Z3449⟩,⟨⟨Z780,(R (R Z5886 u10 10) u74 74),Z780,Z780⟩,⟨Z1545,(R Z6882 u128 128),Z1545,Z1545⟩,⟨(R u116 Z2675 116),(R Z7566 u128 128),(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3763⟩,⟨⟨(R u116 Z1033 116),Z6162,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R Z1814 u100 100),Z7025,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u121 Z2935 121),Z4280⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4508,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1114,(R (R Z6190 u10 10) u74 74),Z1114,Z1114⟩,⟨(R u37 Z1971 37),Z7056,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2974 121)⟩,⟨⟨(R (R Z295 u69 69) u102 102),(R (R Z4962 u56 56) u120 120),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z1254,Z6364,Z1254,Z1254⟩,⟨(R u37 Z2281 37),(R (R Z7228 u10 10) u74 74),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z666 u69 69),(R (R Z5460 u56 56) u120 120),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u85 Z1493 85),(R (R Z6762 u10 10) u74 74),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u104 Z2463 104),(R Z7432 u80 80),(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3574⟩,⟨⟨Z894,Z5994,Z894,Z894⟩,⟨(R u91 Z1592 91),Z6921,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u101 Z2738 101),Z7736,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4648,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1136,(R (R Z6216 u10 10) u74 74),Z1136,Z1136⟩,⟨(R u104 (R (R Z2059 u100 100) u102 102) 104),Z7089,(R u104 (R (R Z2059 u100 100) u102 102) 104),(R u104 (R (R Z2059 u100 100) u102 102) 104)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z352 u69 69),Z5091,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1354 u74 74),Z6562,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2335,(R (R Z7254 u10 10) u74 74),Z2335,Z2335⟩,Z3319⟩,⟨⟨Z706,(R (R (R Z5613 u56 56) u100 100) u120 120),Z706,Z706⟩,⟨Z1515,Z6797,Z1515,Z1515⟩,⟨(R Z2565 u52 52),(R (R Z7460 u80 80) u128 128),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3642⟩,⟨⟨(R u27 Z941 27),Z6038,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6954,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R (R Z2802 u102 102) u120 120),Z7794,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4751 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 Z1177 85),Z6274,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R Z2140 u10 10) u44 44),(R Z7171 u128 128),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z455 u74 74),(R (R Z5188 u56 56) u120 120),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1388 91),Z6715,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2379 u102 102),(R (R (R Z7291 u10 10) u74 74) u128 128),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3382⟩,⟨⟨Z739,(R (R (R Z5770 u56 56) u100 100) u120 120),Z739,Z739⟩,⟨Z1533,Z6851,Z1533,Z1533⟩,⟨Z2586,Z7525,Z2586,Z2586⟩,Z3722⟩,⟨⟨(R Z1011 u52 52),(R (R Z6102 u10 10) u74 74),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R Z1737 u38 38),Z6995,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R Z2856 u120 120),Z4116⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R Z4855 u8 8) u56 56) u120 120),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z6326 u80 80),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2222,(R (R (R Z7193 u10 10) u74 74) u80 80),Z2222,Z2222⟩,Z3201⟩,⟨⟨(R u108 Z600 108),(R Z5317 u100 100),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1421 91),Z6737,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2416,(R Z7396 u128 128),Z2416,Z2416⟩,Z3475⟩,⟨⟨Z787,Z5954,Z787,Z787⟩,⟨Z1549,Z6891,Z1549,Z1549⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u120 120),Z7646,(R (R u116 (R Z2694 u100 100) 116) u120 120),(R (R u116 (R Z2694 u100 100) 116) u120 120)⟩,Z3783⟩,⟨⟨(R u85 Z1077 85),(R (R Z6169 u10 10) u74 74),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u37 Z1878 37),Z7034,(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R u121 Z2941 121),Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4524,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 Z1124 85),(R (R Z6194 u10 10) u74 74),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u104 (R u101 Z1985 101) 104),(R Z7068 u80 80),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,(R u121 Z2978 121)⟩,⟨⟨Z300,(R (R Z5038 u56 56) u120 120),Z300,Z300⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6381,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2291 37),(R (R Z7235 u10 10) u74 74),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3267⟩,⟨⟨Z671,Z5487,Z671,Z671⟩,⟨Z1502,Z6777,Z1502,Z1502⟩,⟨(R u57 Z2493 57),(R Z7441 u80 80),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3596⟩,⟨⟨Z904,Z6008,Z904,Z904⟩,⟨Z1606,(R Z6934 u80 80),Z1606,Z1606⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7754,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3839⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4671,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1140,(R (R Z6224 u10 10) u74 74),Z1140,Z1140⟩,⟨Z2064,(R Z7094 u128 128),Z2064,Z2064⟩,(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨(R u104 Z389 104),Z5115,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R Z1358 u74 74),(R Z6598 u128 128),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2350 u38 38),(R (R Z7260 u10 10) u74 74),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3339⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R Z5716 u100 100),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨Z1519,(R Z6805 u128 128),Z1519,Z1519⟩,⟨(R u116 Z2571 116),(R Z7480 u80 80),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3653⟩,⟨⟨(R u91 Z971 91),Z6058,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1659,Z6971,Z1659,Z1659⟩,⟨Z2806,Z7840,Z2806,Z2806⟩,Z3888⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4770 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1186 85),(R Z6294 u80 80),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 Z2155 108),(R (R Z7177 u10 10) u74 74),(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3155⟩,⟨⟨(R u91 Z541 91),(R (R Z5204 u56 56) u120 120),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1392 91),Z6720,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2385,Z7314,Z2385,Z2385⟩,Z3388⟩,⟨⟨Z766,(R (R Z5813 u56 56) u120 120),Z766,Z766⟩,⟨Z1537,Z6869,Z1537,Z1537⟩,⟨(R Z2616 u52 52),(R Z7538 u128 128),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3747⟩,⟨⟨(R u116 Z1019 116),Z6114,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1762 u100 100),(R Z7000 u128 128),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u57 Z2925 57),Z4156⟩⟩,⟨⟨⟨(R Z192 u100 100),(R (R (R (R Z4864 u8 8) u56 56) u100 100) u120 120),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1230,(R Z6338 u80 80),Z1230,Z1230⟩,⟨(R u108 Z2256 108),(R (R (R Z7200 u10 10) u74 74) u80 80),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R Z3205 u128 128)⟩,⟨⟨Z621,Z5402,Z621,Z621⟩,⟨(R u91 Z1425 91),Z6746,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2429,(R Z7401 u80 80),Z2429,Z2429⟩,Z3512⟩,⟨⟨(R Z798 u8 8),(R (R Z5962 u10 10) u74 74),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1558 27),(R (R Z6903 u10 10) u74 74),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u120 120),Z7655,(R (R u116 (R Z2698 u100 100) 116) u120 120),(R (R u116 (R Z2698 u100 100) 116) u120 120)⟩,Z3789⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),(R (R (R Z6174 u10 10) u74 74) u80 80),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 Z1885 37),(R (R (R Z7038 u10 10) u74 74) u80 80),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2945 121),(R (R Z4356 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4408 u56 56) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1107,(R (R Z6179 u10 10) u74 74),Z1107,Z1107⟩,⟨(R u101 Z1898 101),(R (R Z7044 u10 10) u74 74),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z2951 57)⟩,⟨⟨Z247,(R (R (R Z4900 u8 8) u56 56) u120 120),Z247,Z247⟩,⟨Z1241,(R (R Z6347 u80 80) u128 128),Z1241,Z1241⟩,⟨(R u108 (R Z2270 u100 100) 108),(R (R Z7206 u10 10) u74 74),(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,Z3211⟩,⟨⟨Z642,Z5416,Z642,Z642⟩,⟨Z1447,(R (R Z6752 u10 10) u74 74),Z1447,Z1447⟩,⟨Z2434,(R Z7409 u80 80),Z2434,Z2434⟩,Z3550⟩,⟨⟨(R u1 Z833 1),(R Z5972 u80 80),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u27 Z1572 27),(R (R Z6911 u10 10) u74 74),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u37 Z2712 37),Z7680,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3814⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4552,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1129 85),(R (R Z6199 u10 10) u74 74),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1996 101),(R Z7076 u80 80),(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2998⟩,⟨⟨Z326,Z5062,Z326,Z326⟩,⟨Z1307,Z6449,Z1307,Z1307⟩,⟨(R u101 Z2313 101),(R (R Z7242 u10 10) u74 74),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3276⟩,⟨⟨Z680,(R (R Z5505 u56 56) u120 120),Z680,Z680⟩,⟨Z1507,(R Z6783 u80 80),Z1507,Z1507⟩,⟨Z2537,(R Z7450 u80 80),Z2537,Z2537⟩,Z3620⟩,⟨⟨Z924,(R Z6025 u128 128),Z924,Z924⟩,⟨Z1622,(R Z6941 u80 80),Z1622,Z1622⟩,⟨(R (R Z2774 u38 38) u56 56),Z7766,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4712 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1155,(R (R (R Z6229 u10 10) u74 74) u128 128),Z1155,Z1155⟩,⟨(R u121 Z2096 121),Z7134,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z3118 57)⟩,⟨⟨(R Z400 u80 80),Z5141,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u91 Z1380 91),Z6684,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2359,(R (R Z7280 u10 10) u74 74),Z2359,Z2359⟩,Z3359⟩,⟨⟨Z726,Z5736,Z726,Z726⟩,⟨Z1525,Z6826,Z1525,Z1525⟩,⟨(R u116 Z2579 116),(R (R Z7488 u80 80) u128 128),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3666⟩,⟨⟨Z990,Z6090,Z990,Z990⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6979,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R Z2831 u56 56),(R Z4008 u8 8)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4789 u8 8) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1194,(R Z6306 u80 80),Z1194,Z1194⟩,⟨(R Z2193 u44 44),(R (R Z7185 u10 10) u74 74),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3174⟩,⟨⟨(R u91 Z557 91),(R (R Z5231 u56 56) u120 120),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1397 27),Z6729,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2401,Z7347,Z2401,Z2401⟩,Z3441⟩,⟨⟨(R Z774 u80 80),(R (R Z5869 u56 56) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1542,Z6876,Z1542,Z1542⟩,⟨(R u116 Z2630 116),Z7559,(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3755⟩,⟨⟨(R u116 Z1030 116),Z6146,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1791,(R Z7008 u128 128),Z1791,Z1791⟩,(R u121 Z2932 121),Z4212⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4464,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1111,(R (R Z6187 u10 10) u74 74),Z1111,Z1111⟩,⟨Z1958,(R (R Z7051 u10 10) u74 74),Z1958,Z1958⟩,(R u57 Z2955 57)⟩,⟨⟨(R Z272 u38 38),Z4926,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1251 u120 120),Z6357,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u108 (R Z2275 u100 100) 108),(R (R Z7213 u10 10) u74 74),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,Z3252⟩,⟨⟨Z654,Z5441,Z654,Z654⟩,⟨(R u85 Z1482 85),(R (R Z6758 u10 10) u74 74),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2445,(R Z7428 u80 80),Z2445,Z2445⟩,Z3568⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5976,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1586 91),(R (R (R Z6916 u10 10) u74 74) u128 128),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u101 Z2732 101),Z7720,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3820⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4616,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1133,(R (R Z6212 u10 10) u74 74),Z1133,Z1133⟩,⟨(R u101 Z2000 101),Z7083,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z348 u69 69),(R (R Z5084 u56 56) u120 120),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1344,(R Z6489 u128 128),Z1344,Z1344⟩,⟨(R u101 Z2322 101),(R (R (R Z7247 u10 10) u74 74) u128 128),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R Z3288 u56 56)⟩,⟨⟨Z687,Z5596,Z687,Z687⟩,⟨Z1512,(R (R Z6792 u80 80) u128 128),Z1512,Z1512⟩,⟨Z2560,(R Z7456 u80 80),Z2560,Z2560⟩,Z3637⟩,⟨⟨Z933,Z6030,Z933,Z933⟩,⟨Z1634,Z6947,Z1634,Z1634⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z7786 u128 128),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4724,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1168,(R Z6233 u80 80),Z1168,Z1168⟩,⟨Z2117,Z7161,Z2117,Z2117⟩,(R u121 Z3137 121)⟩,⟨⟨(R u65 Z443 65),(R (R (R Z5153 u56 56) u100 100) u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1384 91),(R Z6710 u128 128),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2371,(R (R Z7285 u10 10) u74 74),Z2371,Z2371⟩,Z3376⟩,⟨⟨Z732,(R (R Z5747 u56 56) u120 120),Z732,Z732⟩,⟨Z1529,Z6843,Z1529,Z1529⟩,⟨(R u116 Z2583 116),Z7509,(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3713⟩,⟨⟨Z1001,(R Z6098 u128 128),Z1001,Z1001⟩,⟨(R Z1734 u38 38),Z6986,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R Z2853 u120 120),(R (R (R Z4035 u8 8) u56 56) u120 120)⟩⟩,⟨⟨⟨Z161,(R (R Z4828 u8 8) u100 100),Z161,Z161⟩,⟨Z1206,(R Z6313 u80 80),Z1206,Z1206⟩,⟨(R u108 Z2201 108),(R (R (R Z7190 u10 10) u74 74) u80 80),(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3192⟩,⟨⟨Z582,(R (R Z5294 u56 56) u120 120),Z582,Z582⟩,⟨(R u27 Z1402 27),(R Z6733 u80 80),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2409,Z7365,Z2409,Z2409⟩,Z3469⟩,⟨⟨Z781,Z5890,Z781,Z781⟩,⟨Z1546,(R Z6883 u128 128),Z1546,Z1546⟩,⟨(R u116 Z2677 116),Z7633,(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3775⟩,⟨⟨(R u116 Z1034 116),(R Z6166 u128 128),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R Z1815 u100 100),(R Z7026 u128 128),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u121 Z2938 121),Z4292⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4512,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1115,(R (R Z6191 u10 10) u74 74),Z1115,Z1115⟩,⟨(R u37 Z1972 37),Z7058,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2975 121)⟩,⟨⟨(R (R Z296 u69 69) u102 102),(R (R Z4975 u56 56) u120 120),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6377,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2285 37),(R (R Z7229 u10 10) u74 74),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R Z3262 u128 128)⟩,⟨⟨(R Z668 u69 69),Z5462,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1496,(R (R (R Z6763 u10 10) u74 74) u128 128),Z1496,Z1496⟩,⟨(R u108 (R u104 Z2466 104) 108),(R Z7434 u80 80),(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,Z3577⟩,⟨⟨Z896,Z5995,Z896,Z896⟩,⟨(R u91 Z1596 91),Z6926,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u101 Z2740 101),Z7738,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4660 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1137,(R (R Z6221 u10 10) u74 74),Z1137,Z1137⟩,⟨(R (R u104 (R (R Z2060 u100 100) u102 102) 104) u120 120),Z7090,(R (R u104 (R (R Z2060 u100 100) u102 102) 104) u120 120),(R (R u104 (R (R Z2060 u100 100) u102 102) 104) u120 120)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z380,Z5100,Z380,Z380⟩,⟨Z1355,(R Z6566 u128 128),Z1355,Z1355⟩,⟨Z2336,(R (R Z7255 u10 10) u74 74),Z2336,Z2336⟩,Z3321⟩,⟨⟨Z707,Z5661,Z707,Z707⟩,⟨Z1516,Z6800,Z1516,Z1516⟩,⟨(R Z2567 u52 52),(R Z7474 u80 80),(R Z2567 u52 52),(R Z2567 u52 52)⟩,Z3644⟩,⟨⟨(R u27 Z945 27),(R Z6042 u80 80),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1656 u80 80) u128 128),Z6956,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R (R Z2803 u102 102) u120 120),Z7834,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4764 u8 8) u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1178 85),Z6275,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u108 Z2144 108),(R (R (R Z7173 u10 10) u74 74) u80 80),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u27 Z518 27),(R (R Z5189 u56 56) u120 120),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1389 91),(R Z6716 u80 80),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2380 u102 102),(R (R (R Z7292 u10 10) u74 74) u128 128),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3384⟩,⟨⟨Z742,(R (R (R Z5783 u56 56) u100 100) u120 120),Z742,Z742⟩,⟨Z1534,Z6853,Z1534,Z1534⟩,⟨Z2587,Z7526,Z2587,Z2587⟩,Z3742⟩,⟨⟨(R Z1013 u52 52),(R (R Z6103 u10 10) u74 74),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6996,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,(R Z2857 u120 120),Z4120⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4857 u8 8),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z6328 u80 80),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2250 108),(R (R (R Z7196 u10 10) u74 74) u80 80),(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3202⟩,⟨⟨(R u108 Z611 108),(R (R Z5369 u56 56) u120 120),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1422 91),Z6742,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2418,(R Z7397 u128 128),Z2418,Z2418⟩,Z3491⟩,⟨⟨Z789,Z5956,Z789,Z789⟩,⟨Z1551,(R Z6900 u128 128),Z1551,Z1551⟩,⟨(R (R u116 Z2695 116) u120 120),Z7647,(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩,Z3784⟩,⟨⟨(R u85 Z1079 85),(R (R Z6170 u10 10) u74 74),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u37 Z1879 37),(R Z7035 u128 128),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2942 121),(R Z4332 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4528,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 Z1125 85),(R (R Z6195 u10 10) u74 74),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z7070 u80 80),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z321 u8 8),(R (R Z5051 u56 56) u120 120),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6382,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2304 101),(R (R Z7236 u10 10) u74 74),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3268⟩,⟨⟨Z673,(R (R Z5490 u56 56) u120 120),Z673,Z673⟩,⟨Z1503,(R Z6778 u128 128),Z1503,Z1503⟩,⟨(R u57 Z2497 57),(R Z7442 u80 80),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3602⟩,⟨⟨Z905,Z6010,Z905,Z905⟩,⟨Z1614,(R Z6935 u80 80),Z1614,Z1614⟩,⟨Z2753,Z7756,Z2753,Z2753⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4680 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1141,(R (R Z6225 u10 10) u74 74),Z1141,Z1141⟩,⟨(R u57 Z2067 57),Z7112,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z3106 57)⟩,⟨⟨Z391,Z5116,Z391,Z391⟩,⟨(R u27 Z1368 27),(R Z6670 u128 128),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R Z2351 u38 38),(R (R Z7262 u10 10) u74 74),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3341⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R (R Z5721 u56 56) u120 120),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1520,Z6819,Z1520,Z1520⟩,⟨Z2573,(R Z7481 u80 80),Z2573,Z2573⟩,Z3658⟩,⟨⟨(R u91 Z973 91),Z6066,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6972,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2821,(R Z7841 u128 128),Z2821,Z2821⟩,Z3890⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4773 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1187 85),(R Z6295 u80 80),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u108 Z2157 108),(R (R Z7178 u10 10) u74 74),(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3158⟩,⟨⟨(R u91 Z544 91),Z5211,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1393 91),Z6722,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2388,Z7315,Z2388,Z2388⟩,Z3390⟩,⟨⟨Z770,(R (R Z5819 u56 56) u120 120),Z770,Z770⟩,⟨Z1538,Z6871,Z1538,Z1538⟩,⟨(R Z2618 u52 52),Z7552,(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3749⟩,⟨⟨(R u116 Z1022 116),Z6116,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1765,Z7003,Z1765,Z1765⟩,(R u57 Z2927 57),Z4168⟩⟩,⟨⟨⟨(R Z193 u100 100),(R (R Z4867 u8 8) u100 100),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1232,(R Z6340 u80 80),Z1232,Z1232⟩,⟨(R u108 Z2261 108),(R (R (R (R Z7201 u10 10) u74 74) u80 80) u128 128),(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R Z3206 u128 128)⟩,⟨⟨Z622,(R (R Z5412 u56 56) u120 120),Z622,Z622⟩,⟨(R u91 Z1426 91),(R Z6747 u128 128),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2430,(R Z7402 u80 80),Z2430,Z2430⟩,Z3545⟩,⟨⟨(R Z799 u8 8),(R (R Z5964 u10 10) u74 74),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1560 27),(R (R Z6905 u10 10) u74 74),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u120 120),Z7673,(R (R u116 (R Z2699 u100 100) 116) u120 120),(R (R u116 (R Z2699 u100 100) 116) u120 120)⟩,Z3803⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),(R (R (R Z6175 u10 10) u74 74) u80 80),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z7039 u10 10) u74 74),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u57 Z2947 57),Z4364⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4436,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1108,(R (R Z6180 u10 10) u74 74),Z1108,Z1108⟩,⟨(R u101 Z1899 101),(R (R Z7047 u10 10) u74 74),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 Z2952 57)⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4904,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1244,(R (R Z6348 u80 80) u128 128),Z1244,Z1244⟩,⟨(R u108 (R Z2271 u100 100) 108),(R (R Z7209 u10 10) u74 74),(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,Z3219⟩,⟨⟨Z643,Z5417,Z643,Z643⟩,⟨(R Z1469 u21 21),(R (R Z6753 u10 10) u74 74),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2435,(R (R Z7410 u80 80) u128 128),Z2435,Z2435⟩,Z3551⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5973,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1580 91),(R (R Z6912 u10 10) u74 74),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u37 Z2714 37),Z7685,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4576 u56 56) u100 100) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 Z1130 85),(R (R Z6209 u10 10) u74 74),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1997 101),(R Z7077 u80 80),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z334,Z5066,Z334,Z334⟩,⟨Z1329,Z6454,Z1329,Z1329⟩,⟨(R u101 Z2316 101),(R (R Z7243 u10 10) u74 74),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3277⟩,⟨⟨Z681,(R (R Z5538 u56 56) u120 120),Z681,Z681⟩,⟨Z1508,(R Z6787 u80 80),Z1508,Z1508⟩,⟨Z2541,(R Z7451 u80 80),Z2541,Z2541⟩,Z3632⟩,⟨⟨Z930,(R Z6026 u128 128),Z930,Z930⟩,⟨Z1623,(R Z6943 u80 80),Z1623,Z1623⟩,⟨(R (R Z2776 u38 38) u56 56),Z7782,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4716 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1156,(R (R (R Z6230 u10 10) u74 74) u128 128),Z1156,Z1156⟩,⟨(R u121 Z2102 121),(R Z7136 u128 128),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z3123 57)⟩,⟨⟨Z406,Z5142,Z406,Z406⟩,⟨(R u91 Z1381 91),(R Z6686 u128 128),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2365,(R (R Z7281 u10 10) u74 74),Z2365,Z2365⟩,Z3372⟩,⟨⟨Z728,Z5737,Z728,Z728⟩,⟨Z1526,Z6827,Z1526,Z1526⟩,⟨(R u116 Z2580 116),Z7501,(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3668⟩,⟨⟨Z992,Z6092,Z992,Z992⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6980,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2843,(R (R Z4012 u8 8) u100 100)⟩⟩,⟨⟨⟨Z139,(R Z4802 u8 8),Z139,Z139⟩,⟨Z1199,(R Z6307 u80 80),Z1199,Z1199⟩,⟨(R Z2194 u44 44),(R (R Z7186 u10 10) u74 74),(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3178⟩,⟨⟨(R u91 Z558 91),(R Z5258 u100 100),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1398 27),(R Z6730 u128 128),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2403,Z7357,Z2403,Z2403⟩,Z3443⟩,⟨⟨(R Z775 u80 80),(R (R Z5870 u56 56) u120 120),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1543,(R Z6877 u128 128),Z1543,Z1543⟩,⟨Z2632,(R Z7560 u128 128),Z2632,Z2632⟩,Z3756⟩,⟨⟨(R u116 Z1031 116),Z6150,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z1812 u100 100),Z7022,(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u121 Z2933 121),(R (R Z4240 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4468,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1112,(R (R Z6188 u10 10) u74 74),Z1112,Z1112⟩,⟨(R u37 Z1969 37),(R (R (R Z7052 u10 10) u74 74) u128 128),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2956 57)⟩,⟨⟨Z284,Z4930,Z284,Z284⟩,⟨(R Z1252 u120 120),Z6358,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2276,(R (R (R Z7214 u10 10) u74 74) u128 128),Z2276,Z2276⟩,(R Z3258 u128 128)⟩,⟨⟨Z660,Z5443,Z660,Z660⟩,⟨Z1483,(R (R Z6759 u10 10) u74 74),Z1483,Z1483⟩,⟨Z2451,(R Z7429 u80 80),Z2451,Z2451⟩,Z3570⟩,⟨⟨Z883,Z5985,Z883,Z883⟩,⟨(R u91 Z1590 91),(R Z6917 u80 80),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u101 Z2734 101),Z7721,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3823⟩⟩,⟨⟨⟨Z35,Z4620,Z35,Z35⟩,⟨Z1134,(R (R Z6213 u10 10) u74 74),Z1134,Z1134⟩,⟨(R u104 Z2046 104),Z7084,(R u104 Z2046 104),(R u104 Z2046 104)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z349 u69 69),Z5089,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1348,Z6509,Z1348,Z1348⟩,⟨Z2325,(R (R Z7251 u10 10) u74 74),Z2325,Z2325⟩,(R Z3290 u56 56)⟩,⟨⟨Z691,(R (R Z5604 u56 56) u120 120),Z691,Z691⟩,⟨Z1513,Z6794,Z1513,Z1513⟩,⟨(R Z2563 u52 52),(R Z7458 u80 80),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3639⟩,⟨⟨Z934,(R (R Z6034 u10 10) u74 74),Z934,Z934⟩,⟨Z1643,Z6948,Z1643,Z1643⟩,⟨Z2797,Z7789,Z2797,Z2797⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4732,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1175 85),Z6237,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2122,(R Z7162 u128 128),Z2122,Z2122⟩,(R u121 Z3138 121)⟩,⟨⟨(R u65 Z447 65),(R (R Z5174 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1385 91),Z6713,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2376 u102 102),(R (R (R Z7286 u10 10) u74 74) u128 128),(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3378⟩,⟨⟨Z733,(R (R Z5748 u56 56) u120 120),Z733,Z733⟩,⟨Z1530,(R Z6847 u128 128),Z1530,Z1530⟩,⟨Z2584,Z7510,Z2584,Z2584⟩,Z3716⟩,⟨⟨Z1003,(R Z6100 u128 128),Z1003,Z1003⟩,⟨(R Z1735 u38 38),Z6989,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R Z2854 u120 120),(R (R (R Z4036 u8 8) u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4849 u8 8) u100 100),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1212,(R Z6314 u80 80),Z1212,Z1212⟩,⟨(R u108 Z2203 108),(R (R (R Z7191 u10 10) u74 74) u80 80),(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3193⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z5297,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u27 Z1403 27),Z6734,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2411,Z7390,Z2411,Z2411⟩,Z3470⟩,⟨⟨Z783,(R Z5894 u80 80),Z783,Z783⟩,⟨Z1547,(R (R Z6884 u10 10) u74 74),Z1547,Z1547⟩,⟨(R u116 Z2682 116),Z7640,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3776⟩,⟨⟨Z1036,(R Z6167 u128 128),Z1036,Z1036⟩,⟨Z1822,Z7028,Z1822,Z1822⟩,(R u121 Z2939 121),(R (R Z4300 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4516 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u85 Z1122 85),(R (R Z6192 u10 10) u74 74),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 Z1973 37),Z7065,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2976 121)⟩,⟨⟨(R (R Z297 u69 69) u102 102),Z5005,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6378,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2287 37),(R (R Z7232 u10 10) u74 74),(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3263⟩,⟨⟨(R Z669 u69 69),(R (R (R Z5469 u56 56) u100 100) u120 120),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1500,Z6773,Z1500,Z1500⟩,⟨(R u108 (R u104 Z2472 104) 108),(R Z7435 u80 80),(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩,Z3578⟩,⟨⟨Z898,Z6005,Z898,Z898⟩,⟨(R u91 Z1597 91),Z6927,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7739,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4667,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1138,(R (R Z6222 u10 10) u74 74),Z1138,Z1138⟩,⟨(R (R u104 (R Z2061 u102 102) 104) u120 120),Z7092,(R (R u104 (R Z2061 u102 102) 104) u120 120),(R (R u104 (R Z2061 u102 102) 104) u120 120)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u104 Z383 104),Z5101,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R Z1356 u74 74),Z6578,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2342,(R (R (R Z7256 u10 10) u74 74) u128 128),Z2342,Z2342⟩,Z3322⟩,⟨⟨Z717,(R Z5710 u100 100),Z717,Z717⟩,⟨Z1517,Z6801,Z1517,Z1517⟩,⟨(R u116 Z2568 116),(R Z7476 u80 80),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3645⟩,⟨⟨(R u91 Z964 91),(R Z6044 u80 80),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6957,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R Z2804 u102 102),Z7835,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4768 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1181,(R Z6292 u128 128),Z1181,Z1181⟩,⟨(R u108 Z2145 108),(R (R Z7174 u10 10) u74 74),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u27 Z522 27),Z5193,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1390 91),Z6717,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2381 u102 102),(R Z7296 u80 80),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3385⟩,⟨⟨Z763,(R (R (R Z5784 u56 56) u100 100) u120 120),Z763,Z763⟩,⟨Z1535,Z6854,Z1535,Z1535⟩,⟨Z2592,Z7528,Z2592,Z2592⟩,Z3743⟩,⟨⟨(R Z1014 u52 52),(R (R Z6104 u10 10) u74 74),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6998,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,Z2858,Z4148⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4861 u8 8) u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z6330 u80 80),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2253 108),(R (R (R Z7197 u10 10) u74 74) u80 80),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3203⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z5400,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u91 Z1423 91),Z6743,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2424,(R Z7399 u80 80),Z2424,Z2424⟩,Z3495⟩,⟨⟨Z790,Z5958,Z790,Z790⟩,⟨Z1552,(R (R Z6901 u10 10) u74 74),Z1552,Z1552⟩,⟨(R (R u116 (R Z2696 u100 100) 116) u120 120),Z7649,(R (R u116 (R Z2696 u100 100) 116) u120 120),(R (R u116 (R Z2696 u100 100) 116) u120 120)⟩,Z3786⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),(R (R Z6171 u10 10) u74 74),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1880 37),(R Z7036 u128 128),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2943 121),Z4336⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4532,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 Z1126 85),(R (R Z6196 u10 10) u74 74),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u104 (R u101 Z1987 101) 104),(R Z7071 u80 80),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,(R u121 Z2980 121)⟩,⟨⟨(R Z322 u8 8),(R (R Z5052 u56 56) u120 120),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6384,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2307 101),(R (R (R Z7237 u10 10) u74 74) u128 128),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3270⟩,⟨⟨Z674,Z5493,Z674,Z674⟩,⟨Z1504,(R Z6779 u80 80),Z1504,Z1504⟩,⟨(R u57 Z2499 57),(R Z7444 u80 80),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3603⟩,⟨⟨Z906,Z6012,Z906,Z906⟩,⟨Z1615,(R Z6936 u80 80),Z1615,Z1615⟩,⟨Z2758,Z7757,Z2758,Z2758⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4692,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1147,(R (R Z6226 u10 10) u74 74),Z1147,Z1147⟩,⟨(R u57 Z2070 57),Z7113,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u104 Z392 104),Z5127,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u27 Z1377 27),Z6678,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2353 u38 38),(R (R Z7263 u10 10) u74 74),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3351⟩,⟨⟨(R Z721 u80 80),Z5724,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1521,Z6820,Z1521,Z1521⟩,⟨Z2574,(R (R Z7482 u80 80) u128 128),Z2574,Z2574⟩,Z3661⟩,⟨⟨(R u91 Z979 91),Z6078,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6973,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2827 u56 56),(R Z7842 u128 128),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3891⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4777 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1188 85),(R Z6301 u80 80),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2168 u74 74),(R (R Z7179 u10 10) u74 74),(R Z2168 u74 74),(R Z2168 u74 74)⟩,Z3166⟩,⟨⟨(R u91 Z546 91),Z5214,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1394,Z6725,Z1394,Z1394⟩,⟨Z2389,(R Z7319 u128 128),Z2389,Z2389⟩,Z3403⟩,⟨⟨(R Z771 u80 80),(R (R Z5847 u56 56) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1539,Z6872,Z1539,Z1539⟩,⟨(R u116 Z2621 116),Z7554,(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3750⟩,⟨⟨Z1027,Z6126,Z1027,Z1027⟩,⟨Z1773,Z7004,Z1773,Z1773⟩,(R u57 Z2929 57),(R (R Z4176 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4888 u8 8),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1233,(R Z6342 u80 80),Z1233,Z1233⟩,⟨(R u108 Z2262 108),(R (R Z7203 u10 10) u74 74),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R Z3207 u128 128)⟩,⟨⟨Z630,(R (R Z5413 u56 56) u120 120),Z630,Z630⟩,⟨(R u91 Z1427 91),(R (R Z6748 u10 10) u74 74),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2431,(R Z7405 u80 80),Z2431,Z2431⟩,Z3546⟩,⟨⟨(R Z801 u8 8),Z5966,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1564 27),(R (R Z6906 u10 10) u74 74),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2700,Z7675,Z2700,Z2700⟩,Z3810⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),(R (R (R Z6176 u10 10) u74 74) u80 80),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1894 101),(R (R Z7041 u10 10) u74 74),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 Z2948 57),Z4388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4448,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1109,(R (R Z6185 u10 10) u74 74),Z1109,Z1109⟩,⟨(R u101 Z1901 101),(R (R Z7048 u10 10) u74 74),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2953 57)⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4910,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1249 u120 120),Z6353,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u108 Z2272 108),(R (R Z7210 u10 10) u74 74),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3233⟩,⟨⟨Z647,Z5431,Z647,Z647⟩,⟨(R u85 Z1475 85),(R (R Z6754 u10 10) u74 74),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2438,(R Z7424 u80 80),Z2438,Z2438⟩,Z3563⟩,⟨⟨(R u65 Z866 65),Z5974,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1584 91),(R (R Z6914 u10 10) u74 74),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2722 u21 21),Z7691,(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4588 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1131 85),(R (R Z6210 u10 10) u74 74),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1998 101),(R Z7079 u80 80),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z335,(R (R Z5069 u56 56) u120 120),Z335,Z335⟩,⟨(R Z1330 u10 10),Z6456,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u101 Z2317 101),(R (R Z7245 u10 10) u74 74),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3280⟩,⟨⟨Z685,(R (R (R Z5547 u56 56) u100 100) u120 120),Z685,Z685⟩,⟨Z1509,(R Z6788 u80 80),Z1509,Z1509⟩,⟨Z2547,(R (R Z7452 u80 80) u128 128),Z2547,Z2547⟩,Z3633⟩,⟨⟨Z931,(R Z6027 u128 128),Z931,Z931⟩,⟨Z1626,(R Z6944 u80 80),Z1626,Z1626⟩,⟨(R (R Z2777 u38 38) u56 56),Z7784,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3863⟩⟩,⟨⟨⟨Z88,(R (R Z4717 u56 56) u120 120),Z88,Z88⟩,⟨Z1158,(R (R (R Z6231 u10 10) u74 74) u128 128),Z1158,Z1158⟩,⟨(R u121 Z2106 121),(R Z7144 u128 128),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u1 Z424 1),(R (R Z5144 u56 56) u120 120),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1382 91),(R Z6688 u128 128),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2367,(R (R (R Z7282 u10 10) u74 74) u128 128),Z2367,Z2367⟩,Z3373⟩,⟨⟨Z729,(R (R Z5739 u56 56) u120 120),Z729,Z729⟩,⟨Z1527,Z6833,Z1527,Z1527⟩,⟨(R u116 Z2581 116),Z7506,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3670⟩,⟨⟨Z995,Z6094,Z995,Z995⟩,⟨Z1712,(R Z6981 u128 128),Z1712,Z1712⟩,Z2847,(R Z4016 u8 8)⟩⟩,⟨⟨⟨Z141,(R Z4807 u8 8),Z141,Z141⟩,⟨Z1201,(R Z6310 u80 80),Z1201,Z1201⟩,⟨(R u108 Z2197 108),(R (R (R Z7187 u10 10) u74 74) u128 128),(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3180⟩,⟨⟨Z565,Z5261,Z565,Z565⟩,⟨(R u27 Z1399 27),(R (R Z6731 u10 10) u74 74),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2404,Z7360,Z2404,Z2404⟩,Z3446⟩,⟨⟨Z778,(R (R Z5871 u56 56) u120 120),Z778,Z778⟩,⟨Z1544,Z6881,Z1544,Z1544⟩,⟨Z2646,Z7564,Z2646,Z2646⟩,Z3757⟩,⟨⟨Z1032,Z6158,Z1032,Z1032⟩,⟨(R Z1813 u100 100),Z7024,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u121 Z2934 121),Z4248⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4500 u56 56) u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1113,(R (R Z6189 u10 10) u74 74),Z1113,Z1113⟩,⟨(R u37 Z1970 37),Z7054,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2973 121)⟩,⟨⟨Z287,(R (R Z4933 u56 56) u120 120),Z287,Z287⟩,⟨(R Z1253 u120 120),Z6362,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u37 Z2278 37),(R (R Z7227 u10 10) u74 74),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R Z3259 u128 128)⟩,⟨⟨(R Z665 u69 69),Z5452,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u85 Z1487 85),(R (R Z6761 u10 10) u74 74),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u108 Z2462 108),(R Z7431 u80 80),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3572⟩,⟨⟨Z884,Z5993,Z884,Z884⟩,⟨(R u91 Z1591 91),Z6920,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7735,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4636 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1135,(R (R Z6214 u10 10) u74 74),Z1135,Z1135⟩,⟨(R (R u104 (R (R Z2058 u100 100) u102 102) 104) u120 120),Z7085,(R (R u104 (R (R Z2058 u100 100) u102 102) 104) u120 120),(R (R u104 (R (R Z2058 u100 100) u102 102) 104) u120 120)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z350 u69 69),Z5090,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1351,Z6513,Z1351,Z1351⟩,⟨Z2329,(R (R Z7252 u10 10) u74 74),Z2329,Z2329⟩,Z3317⟩,⟨⟨Z705,Z5606,Z705,Z705⟩,⟨Z1514,Z6795,Z1514,Z1514⟩,⟨(R Z2564 u52 52),(R Z7459 u80 80),(R Z2564 u52 52),(R Z2564 u52 52)⟩,Z3641⟩,⟨⟨Z935,(R (R Z6036 u10 10) u74 74),Z935,Z935⟩,⟨(R Z1654 u128 128),Z6953,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z7790 u128 128),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4740 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 Z1176 85),Z6249,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2134,(R Z7166 u128 128),Z2134,Z2134⟩,(R u121 Z3142 121)⟩,⟨⟨(R u65 Z450 65),(R (R Z5187 u56 56) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1387 91),(R (R Z6714 u10 10) u74 74),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2377 u102 102),(R (R Z7290 u10 10) u74 74),(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3380⟩,⟨⟨Z734,(R (R Z5749 u56 56) u120 120),Z734,Z734⟩,⟨Z1532,Z6850,Z1532,Z1532⟩,⟨Z2585,Z7519,Z2585,Z2585⟩,Z3718⟩,⟨⟨Z1006,(R (R Z6101 u10 10) u74 74),Z1006,Z1006⟩,⟨Z1736,Z6992,Z1736,Z1736⟩,(R Z2855 u120 120),(R (R Z4108 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4853 u8 8),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1222 u8 8),(R Z6325 u80 80),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2205 108),(R (R (R Z7192 u10 10) u74 74) u80 80),(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3194⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R (R Z5309 u56 56) u120 120),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u27 Z1404 27),Z6736,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2414,(R Z7391 u128 128),Z2414,Z2414⟩,Z3472⟩,⟨⟨Z784,Z5910,Z784,Z784⟩,⟨Z1548,(R Z6886 u80 80),Z1548,Z1548⟩,⟨(R u116 Z2688 116),Z7643,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3780⟩,⟨⟨(R u85 Z1070 85),(R Z6168 u128 128),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),(R Z7030 u128 128),(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,(R u121 Z2940 121),Z4312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4520,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 Z1123 85),(R (R Z6193 u10 10) u74 74),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u37 Z1974 37),(R Z7067 u128 128),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2977 121)⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z5008 u56 56) u120 120),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6380,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2290 37),(R (R Z7233 u10 10) u74 74),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3265⟩,⟨⟨(R Z670 u69 69),(R Z5472 u100 100),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1501,Z6774,Z1501,Z1501⟩,⟨(R u57 Z2490 57),(R Z7438 u80 80),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3589⟩,⟨⟨Z901,Z6006,Z901,Z901⟩,⟨(R u91 Z1598 91),(R Z6931 u128 128),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7740 u128 128),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4668,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1139,(R (R Z6223 u10 10) u74 74),Z1139,Z1139⟩,⟨(R (R u104 (R (R Z2063 u100 100) u102 102) 104) u120 120),Z7093,(R (R u104 (R (R Z2063 u100 100) u102 102) 104) u120 120),(R (R u104 (R (R Z2063 u100 100) u102 102) 104) u120 120)⟩,(R u116 (R u108 Z3092 108) 116)⟩,⟨⟨(R u104 Z386 104),(R (R Z5111 u56 56) u120 120),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1357 u74 74),Z6582,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2348,(R (R Z7259 u10 10) u74 74),Z2348,Z2348⟩,Z3327⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R (R (R Z5713 u56 56) u100 100) u120 120),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨Z1518,Z6804,Z1518,Z1518⟩,⟨(R u116 Z2570 116),(R Z7477 u80 80),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3651⟩,⟨⟨(R u91 Z967 91),Z6046,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z6958 u128 128),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R (R Z2805 u102 102) u120 120),(R Z7836 u128 128),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4769 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1183,(R Z6293 u80 80),Z1183,Z1183⟩,⟨(R u108 Z2154 108),(R (R Z7176 u10 10) u74 74),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u27 Z531 27),Z5197,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1391 91),Z6719,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2382,(R Z7301 u80 80),Z2382,Z2382⟩,Z3386⟩,⟨⟨Z765,(R (R (R Z5785 u56 56) u100 100) u120 120),Z765,Z765⟩,⟨Z1536,(R Z6855 u128 128),Z1536,Z1536⟩,⟨Z2594,Z7534,Z2594,Z2594⟩,Z3746⟩,⟨⟨Z1018,(R Z6110 u80 80),Z1018,Z1018⟩,⟨(R (R Z1761 u100 100) u102 102),Z6999,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u57 Z2916 57),(R Z4152 u100 100)⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R Z4862 u8 8) u100 100),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z6332 u80 80),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2255 108),(R (R (R Z7199 u10 10) u74 74) u80 80),(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3204⟩,⟨⟨Z618,Z5401,Z618,Z618⟩,⟨(R u91 Z1424 91),Z6745,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2427,(R Z7400 u80 80),Z2427,Z2427⟩,Z3508⟩,⟨⟨Z796,(R (R Z5961 u10 10) u74 74),Z796,Z796⟩,⟨(R u27 Z1554 27),(R (R (R Z6902 u10 10) u74 74) u80 80),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 (R Z2697 u100 100) 116),Z7654,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,Z3787⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),(R (R (R Z6173 u10 10) u74 74) u80 80),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 Z1881 37),(R (R Z7037 u10 10) u74 74),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u121 Z2944 121),Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4540 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1127 85),(R (R Z6197 u10 10) u74 74),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u104 (R u101 Z1988 101) 104),(R Z7072 u80 80),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z323 u8 8),(R (R Z5053 u56 56) u120 120),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6398 u128 128),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2310 101),(R (R Z7238 u10 10) u74 74),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3271⟩,⟨⟨Z675,(R (R Z5503 u56 56) u120 120),Z675,Z675⟩,⟨Z1505,(R Z6781 u80 80),Z1505,Z1505⟩,⟨(R u121 Z2516 121),(R Z7447 u80 80),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3613⟩,⟨⟨Z908,Z6022,Z908,Z908⟩,⟨Z1620,(R Z6937 u80 80),Z1620,Z1620⟩,⟨Z2760,Z7761,Z2760,Z2760⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4696 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1148,(R (R Z6227 u10 10) u74 74),Z1148,Z1148⟩,⟨(R u57 Z2074 57),Z7122,(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u104 Z395 104),(R Z5138 u100 100),(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R u91 Z1378 91),Z6680,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2354 u38 38),(R (R (R Z7264 u10 10) u74 74) u128 128),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3352⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R (R Z5728 u56 56) u120 120),(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1523,Z6823,Z1523,Z1523⟩,⟨Z2577,(R Z7486 u80 80),Z2577,Z2577⟩,Z3663⟩,⟨⟨(R u91 Z980 91),Z6082,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6976,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2829 u56 56),Z7846,(R Z2829 u56 56),(R Z2829 u56 56)⟩,(R Z3980 u8 8)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4780 u8 8) u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1189 85),(R Z6304 u80 80),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2170,(R (R Z7182 u10 10) u74 74),Z2170,Z2170⟩,Z3172⟩,⟨⟨(R u91 Z550 91),(R (R Z5218 u56 56) u120 120),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1395 27),Z6726,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2392,Z7338,Z2392,Z2392⟩,Z3408⟩,⟨⟨(R Z772 u80 80),(R (R Z5848 u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1540,(R Z6873 u128 128),Z1540,Z1540⟩,⟨(R u116 Z2623 116),Z7555,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3752⟩,⟨⟨(R u116 Z1028 116),Z6130,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1787,Z7006,Z1787,Z1787⟩,(R u121 Z2930 121),Z4184⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R (R Z4890 u8 8) u56 56) u120 120),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1235,(R (R Z6345 u80 80) u128 128),Z1235,Z1235⟩,⟨(R u108 Z2265 108),(R (R Z7204 u10 10) u74 74),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R Z3208 u128 128)⟩,⟨⟨Z639,(R (R Z5414 u56 56) u120 120),Z639,Z639⟩,⟨(R u91 Z1428 91),(R (R (R Z6749 u10 10) u74 74) u80 80),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2432,(R Z7406 u80 80),Z2432,Z2432⟩,Z3547⟩,⟨⟨(R Z803 u8 8),(R Z5969 u80 80),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1566 27),(R (R Z6907 u10 10) u74 74),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u37 Z2703 37),Z7676,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3811⟩,⟨⟨Z1095,(R (R Z6177 u10 10) u74 74),Z1095,Z1095⟩,⟨(R u101 Z1895 101),(R (R Z7042 u10 10) u74 74),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 Z2949 57),Z4400⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27709 ok27709)
