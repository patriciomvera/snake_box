import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s33228 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424633) (lf 57349) (lf 57349)) (node (lf 1433647) (lf 16107724896) (lf 1433647) (lf 1433647)) (node (lf 121510330785989) (lf 13153894451) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712114361) (lf 936830091722571796) (lf 16712114361) (lf 16712114361))) (node (node (lf 9740205152083657170948) (lf 116561319460894) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1564823) (lf 954857690277511208) (lf 1564823) (lf 1564823)) (node (lf 52232909938719) (lf 8707502788712033533960) (lf 52232909938719) (lf 52232909938719)) (node (lf 141304358756543) (lf 103365099356196) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 2080563207) (lf 878300895061114926) (lf 2080563207) (lf 2080563207)) (node (lf 139650796044462) (lf 98962489475124) (lf 139650796044462) (lf 139650796044462)) (node (lf 7315742819) (lf 639588115719241740) (lf 7315742819) (lf 7315742819)) (node (lf 3473689) (lf 1153029265336877124) (lf 3473689) (lf 3473689))) (node (node (lf 10773348927599102173188) (lf 9328918592) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1925315) (lf 806234502648332300) (lf 1925315) (lf 1925315)) (node (lf 141303419363537) (lf 140746884644876) (lf 141303419363537) (lf 141303419363537)) (lf 3227975))) (node (node (node (lf 1138823) (lf 3539327) (lf 1138823) (lf 1138823)) (node (lf 167130062766120) (lf 1117019164512288870) (lf 167130062766120) (lf 167130062766120)) (node (lf 14967038103) (lf 2023494) (lf 14967038103) (lf 14967038103)) (node (lf 17114816699) (lf 1153002877057810452) (lf 17114816699) (lf 17114816699))) (node (node (lf 147335430619140) (lf 783718703467708456) (lf 147335430619140) (lf 147335430619140)) (node (lf 12416622761) (lf 1035920280117837864) (lf 12416622761) (lf 12416622761)) (node (lf 1585320401457348688) (lf 7231817306008113594376) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 70926889590881) (lf 120957285662756) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 10404368998033136959498) (lf 1135014320159031342) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11953940559313576148996) (lf 1117002666804314176) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 68726792478821) (lf 7674539165976971395084) (lf 68726792478821) (lf 68726792478821)) (node (lf 3227941) (lf 13959299142) (lf 3227941) (lf 3227941))) (node (node (lf 8412490009117514285188) (lf 954873085252239432) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5436465223) (lf 936847138313863182) (lf 5436465223) (lf 5436465223)) (node (lf 2023669) (lf 738668408912248846) (lf 2023669) (lf 2023669)) (lf 3391829))) (node (node (node (lf 1409392645) (lf 9328656408) (lf 1409392645) (lf 1409392645)) (node (lf 93091568025198314593337380) (lf 94569274605592) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6376087579) (lf 1153035862407045200) (lf 6376087579) (lf 6376087579)) (node (lf 141304224768189) (lf 90170288537626) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 1712271) (lf 107213658783784) (lf 1712271) (lf 1712271)) (node (lf 1126004372998078618) (lf 102266124632122) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 59930162274341) (lf 1062924286098227208) (lf 59930162274341) (lf 59930162274341)) (node (lf 3195139) (lf 140746078863402) (lf 3195139) (lf 3195139))) (node (node (lf 1810573) (lf 131953476067380) (lf 1810573) (lf 1810573)) (node (lf 98531217821732469624815622) (lf 9372062992111659581512) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307497500845) (lf 999876089398771724) (lf 130307497500845) (lf 130307497500845)) (node (lf 3375413) (lf 1071986461069115462) (lf 3375413) (lf 3375413))) (node (node (lf 15503581351) (lf 116557561462868) (lf 15503581351) (lf 15503581351)) (node (lf 1071978771065200782) (lf 98416626024474) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 8121131093) (lf 936826793187917838) (lf 8121131093) (lf 8121131093)) (lf 3514795))) (node (node (node (lf 4764803079) (lf 136352529055768) (lf 4764803079) (lf 4764803079)) (node (lf 466967) (lf 92365419511838) (lf 466967) (lf 466967)) (node (lf 68725718605909) (lf 6936606350433440595976) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445872513900345000124) (lf 8117504225823265783834) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 29138736029715) (lf 11543863360) (lf 29138736029715) (lf 29138736029715)) (node (lf 16980091061) (lf 16107536480) (lf 16980091061) (lf 16980091061)) (node (lf 9003074083391570215076) (lf 1152996279988043784) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260685) (lf 107764756545596) (lf 3260685) (lf 3260685))) (node (node (lf 2885984291) (lf 1026927929907249210) (lf 2885984291) (lf 2885984291)) (node (lf 876623) (lf 98415417835528) (lf 876623) (lf 876623)) (node (lf 140203907735783) (lf 1062926485121712140) (lf 140203907735783) (lf 140203907735783)) (node (lf 3277117) (lf 9445804936808404729936) (lf 3277117) (lf 3277117))) (node (node (lf 101166412497032) (lf 1035945571368353878) (lf 101166412497032) (lf 101166412497032)) (node (lf 14698602707) (lf 12013060138) (lf 14698602707) (lf 14698602707)) (node (lf 16443547829) (lf 129751902421006) (lf 16443547829) (lf 16443547829)) (lf 3260781)))) (node (node (node (node (lf 155655) (lf 3539321) (lf 155655) (lf 155655)) (node (lf 4228243471) (lf 138551552344160) (lf 4228243471) (lf 4228243471)) (node (lf 16443416773) (lf 114354578571315) (lf 16443416773) (lf 16443416773)) (node (lf 8523849851) (lf 1071938082556952596) (lf 8523849851) (lf 8523849851))) (node (node (lf 900812293645844612) (lf 125353654517790) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 9076653869361316282518) (lf 1144008874627416104) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105785658228184424664121374) (lf 6051198663690790535176) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 140203773386943) (lf 8191237164420267802660) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 117657878806662) (lf 954870335063883822) (lf 117657878806662) (lf 117657878806662)) (node (lf 8657575993) (lf 9298059832039456702516) (lf 8657575993) (lf 8657575993)) (node (lf 8255299691) (lf 9445372553860781031436) (lf 8255299691) (lf 8255299691)) (node (lf 3195163) (lf 8707800059272789360708) (lf 3195163) (lf 3195163))) (node (node (lf 99517413499043) (lf 126453166161984) (lf 99517413499043) (lf 99517413499043)) (node (lf 8634058124478226382986) (lf 76970511982604) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1153054011731837136) (lf 8117234003248553295886) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3162443))) (node (node (node (lf 1204363) (lf 13086752779) (lf 1204363) (lf 1204363)) (node (lf 434227) (lf 1144040762276560998) (lf 434227) (lf 434227)) (node (lf 16711868629) (lf 990906279244038224) (lf 16711868629) (lf 16711868629)) (node (lf 70926889492573) (lf 8707800032884510294036) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 43433863667727) (lf 878300894658461736) (lf 43433863667727) (lf 43433863667727)) (node (lf 1531963) (lf 1117024660258488360) (lf 1531963) (lf 1531963)) (node (lf 1859683) (lf 84671522357256) (lf 1859683) (lf 1859683)) (node (lf 14167680482238421270592) (lf 103358791122986) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 981886983751221386) (lf 98965375156276) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8412670172896167502018) (lf 136347495694400) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 200119438647396) (lf 738667309400621068) (lf 200119438647396) (lf 200119438647396)) (node (lf 3506473) (lf 999920069864292422) (lf 3506473) (lf 3506473))) (node (node (lf 1368103) (lf 1035937874786959432) (lf 1368103) (lf 1368103)) (node (lf 6375989319) (lf 16577052686) (lf 6375989319) (lf 6375989319)) (node (lf 2007219) (lf 846754799298101262) (lf 2007219) (lf 2007219)) (lf 3473751))) (node (node (node (lf 4630683653) (lf 116561319460888) (lf 4630683653) (lf 4630683653)) (node (lf 101716973625493) (lf 16107536408) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832853203) (lf 1071977664975962163) (lf 14832853203) (lf 14832853203)) (node (lf 141304224719085) (lf 1153006175592464410) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 114358739894408) (lf 131954482937896) (lf 114358739894408) (lf 114358739894408)) (node (lf 68723570860085) (lf 11543511104) (lf 68723570860085) (lf 68723570860085)) (node (lf 13134604253569890156580) (lf 846751501434454024) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3318163) (lf 1062963868517138474) (lf 3318163) (lf 3318163))) (node (node (lf 14832607373) (lf 1135014320561684532) (lf 14832607373) (lf 14832607373)) (node (lf 40136939708425) (lf 139654083887200) (lf 40136939708425) (lf 40136939708425)) (node (lf 8855504637150434525356) (lf 1152998479011069964) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3506485) (lf 120960238452816) (lf 3506485) (lf 3506485))) (node (node (lf 2751782921) (lf 1035944475614822484) (lf 2751782921) (lf 2751782921)) (node (lf 184723389923400) (lf 12013748250) (lf 184723389923400) (lf 184723389923400)) (node (lf 8389566517) (lf 1062927584633339918) (lf 8389566517) (lf 8389566517)) (lf 3457381))) (node (node (node (lf 9597689991) (lf 139651063988248) (lf 9597689991) (lf 9597689991)) (node (lf 516119) (lf 11543511070) (lf 516119) (lf 516119)) (node (lf 1567320846489067610) (lf 8190984947447971807240) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2089087) (lf 9445669799132769419290) (lf 2089087) (lf 2089087))) (node (node (lf 10182981059645083369476) (lf 11543863392) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4362592315) (lf 136355549380728) (lf 4362592315) (lf 4362592315)) (node (lf 61029808136231) (lf 8707800026287440527368) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211535) (lf 1071960072789737532) (lf 3211535) (lf 3211535))) (node (node (lf 11208532131) (lf 131954483085370) (lf 11208532131) (lf 11208532131)) (node (lf 876635) (lf 882780301741817864) (lf 876635) (lf 876635)) (node (lf 140203773485231) (lf 8191291194421656813580) (lf 140203773485231) (lf 140203773485231)) (node (lf 3408193) (lf 129757271130206) (lf 3408193) (lf 3408193))) (node (node (lf 10994736881380318601226) (lf 1117010364661170262) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 1744981) (lf 1466410) (lf 1744981) (lf 1744981)) (node (lf 1040503) (lf 9445795893325266255886) (lf 1040503) (lf 1040503)) (lf 3211631)))) (node (node (node (node (lf 548883) (lf 3391869) (lf 548883) (lf 548883)) (node (lf 131404458745999) (lf 131956697292900) (lf 131404458745999) (lf 131404458745999)) (node (lf 121510330671253) (lf 120952453644339) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523833435) (lf 882786895523250196) (lf 8523833435) (lf 8523833435))) (node (node (lf 352267) (lf 16107724830) (lf 352267) (lf 352267)) (node (lf 3825639449) (lf 1080962877890134056) (lf 3825639449) (lf 3825639449)) (node (lf 139652943790294) (lf 666607516339306504) (lf 139652943790294) (lf 139652943790294)) (node (lf 9408965512754617893054) (lf 11006427172) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1261021641035644936) (lf 107214061436974) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 581699) (lf 102261024358458) (lf 581699) (lf 581699)) (node (lf 109412288176133265261609002) (lf 666609715362562060) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3326235) (lf 8707854102468317904964) (lf 3326235) (lf 3326235))) (node (node (lf 95119098552453) (lf 16107724864) (lf 95119098552453) (lf 95119098552453)) (node (lf 14832738501) (lf 936825693676134412) (lf 14832738501) (lf 14832738501)) (node (lf 958563) (lf 693632412638461966) (lf 958563) (lf 958563)) (lf 3293515))) (node (node (node (lf 1597587) (lf 107213658325016) (lf 1597587) (lf 1597587)) (node (lf 1482931) (lf 139654084452478) (lf 1482931) (lf 1482931)) (node (lf 14363033800) (lf 16577593424) (lf 14363033800) (lf 14363033800)) (node (lf 68726792364093) (lf 8781641052375011262484) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 81605370723245044522893318) (lf 107213658521640) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 67623924883483) (lf 95669055127598) (lf 67623924883483) (lf 67623924883483)) (node (lf 15504023779) (lf 90169080578056) (lf 15504023779) (lf 15504023779)) (node (lf 141304358969585) (lf 13153894442) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 1810587) (lf 954862086377865268) (lf 1810587) (lf 1810587)) (node (lf 8412670172895966150788) (lf 138554572243008) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139104396091621) (lf 90169349013516) (lf 139104396091621) (lf 139104396091621)) (node (lf 3244331) (lf 1153042459476590662) (lf 3244331) (lf 3244331))) (node (node (lf 3154436131) (lf 1135017066589290568) (lf 3154436131) (lf 3154436131)) (node (lf 6375989263) (lf 936830091722645524) (lf 6375989263) (lf 6375989263)) (node (lf 2056403) (lf 1062927584633110542) (lf 2056403) (lf 2056403)) (lf 3277149))) (node (node (node (lf 13221568645) (lf 13087014936) (lf 13221568645) (lf 13221568645)) (node (lf 134702322458773) (lf 1116991671687872536) (lf 134702322458773) (lf 134702322458773)) (node (lf 16846151899) (lf 15838666860) (lf 16846151899) (lf 16846151899)) (node (lf 141304224653501) (lf 107762474844186) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10134659219) (lf 1135014319756378152) (lf 10134659219) (lf 10134659219)) (node (lf 1423205656064114740) (lf 139649520484416) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 134706081079493) (lf 8707745983091911983112) (lf 134706081079493) (lf 134706081079493)) (node (lf 3383707) (lf 1062970465587003434) (lf 3383707) (lf 3383707))) (node (node (lf 52228882915343) (lf 107214866481210) (lf 52228882915343) (lf 52228882915343)) (node (lf 1477224663142137864) (lf 1135039062794535012) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1957999) (lf 882782497476739084) (lf 1957999) (lf 1957999)) (node (lf 3424567) (lf 122059750096976) (lf 3424567) (lf 3424567))) (node (node (lf 3825541129) (lf 1135023663659057236) (lf 3825541129) (lf 3825541129)) (node (lf 16174948557) (lf 98417297113124) (lf 16174948557) (lf 16174948557)) (node (lf 16980582645) (lf 114358739402766) (lf 16980582645) (lf 16980582645)) (lf 3424615))) (node (node (node (lf 11208351879) (lf 13087637534) (lf 11208351879) (lf 11208351879)) (node (lf 1564857) (lf 900818886352863262) (lf 1564857) (lf 1564857)) (node (lf 16980353237) (lf 9445363544462503018504) (lf 16980353237) (lf 16980353237)) (node (lf 115457138711704186634616894) (lf 130852219371546) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 14295670933) (lf 16107536451) (lf 14295670933) (lf 14295670933)) (node (lf 4228341807) (lf 1144050656337707128) (lf 4228341807) (lf 4228341807)) (node (lf 131407143526567) (lf 120955406614536) (lf 131407143526567) (lf 131407143526567)) (node (lf 3326223) (lf 129754989428796) (lf 3326223) (lf 3326223))) (node (node (lf 29139809902627) (lf 1144016569262653498) (lf 29139809902627) (lf 29139809902627)) (node (lf 1794253) (lf 936847137911209992) (lf 1794253) (lf 1794253)) (node (lf 9372026984762366017742) (lf 9445669791436188024844) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3178821) (lf 140753461313646) (lf 3178821) (lf 3178821))) (node (node (lf 130303739076749) (lf 1144031962425442390) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132995510293) (lf 103358791122995) (lf 51132995510293) (lf 51132995510293)) (node (lf 2089207) (lf 8707556838504631844884) (lf 2089207) (lf 2089207)) (lf 3359091)))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 1138821) (lf 1138821)) (node (lf 130854635823246) (lf 1135032463510175844) (lf 130854635823246) (lf 130854635823246)) (node (lf 52232641372183) (lf 122057803939910) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980599003) (lf 999880487445512212) (lf 16980599003) (lf 16980599003))) (node (node (lf 1155085) (lf 139651063988254) (lf 1155085) (lf 1155085)) (node (lf 8120705081) (lf 1134999473396121640) (lf 8120705081) (lf 8120705081)) (node (lf 53332690051153) (lf 81372987424776) (lf 53332690051153) (lf 53332690051153)) (node (lf 70927023841345) (lf 114360215797796) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1261038683667202056) (lf 131953072824366) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1613893) (lf 1135009369001033786) (lf 1613893) (lf 1613893)) (node (lf 16040943843) (lf 8707529812508821061644) (lf 16040943843) (lf 16040943843)) (node (lf 3457315) (lf 130855037943876) (lf 3457315) (lf 3457315))) (node (node (lf 125906229502117) (lf 138551552344128) (lf 125906229502117) (lf 125906229502117)) (node (lf 14832738445) (lf 12013633548) (lf 14832738445) (lf 14832738445)) (node (lf 1007699) (lf 8707556835206096961550) (lf 1007699) (lf 1007699)) (lf 3244369))) (node (node (node (lf 872488965) (lf 98965375057944) (lf 872488965) (lf 872488965)) (node (lf 1482805) (lf 1144050657881211000) (lf 1482805) (lf 1482805)) (node (lf 16644735176) (lf 1071971068510322768) (lf 16644735176) (lf 16644735176)) (node (lf 114852675792889672121417788) (lf 130851816718356) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1171597) (lf 954870334661230632) (lf 1171597) (lf 1171597)) (node (lf 855787295844221082) (lf 954862088592457780) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8634112179769926238370) (lf 74771488653320) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304291885296) (lf 122052099489834) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 1220749) (lf 107214464090164) (lf 1220749) (lf 1220749)) (node (lf 56630687948871) (lf 1135017065582428232) (lf 56630687948871) (lf 56630687948871)) (node (lf 139104396091565) (lf 882782497342308364) (lf 139104396091565) (lf 139104396091565)) (node (lf 3211569) (lf 1153043558988234822) (lf 3211569) (lf 3211569))) (node (node (lf 15503532199) (lf 1144024264971190339) (lf 15503532199) (lf 15503532199)) (node (lf 14027448463) (lf 9933086740) (lf 14027448463) (lf 14027448463)) (node (lf 9224480056518695862450) (lf 8781496933888400261134) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3318163))) (node (node (node (lf 13221666949) (lf 126456924258328) (lf 13221666949) (lf 13221666949)) (node (lf 9002839869819446395028) (lf 138554572242968) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224371956933029675162) (lf 5239505895649074839560) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664395965) (lf 10335338522) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14161207443) (lf 107214062059566) (lf 14161207443) (lf 14161207443)) (node (lf 12685107373) (lf 1144024268058640456) (lf 12685107373) (lf 12685107373)) (node (lf 1099008066820260036) (lf 999873890375745544) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3326217) (lf 15838576682) (lf 3326217) (lf 3326217))) (node (node (lf 10551960982613777399830) (lf 963872584167505978) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 14027399305) (lf 806221308240166920) (lf 14027399305) (lf 14027399305)) (node (lf 13503516619794991923246) (lf 936825693676290060) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3359035) (lf 130855843250256) (lf 3359035) (lf 3359035))) (node (node (lf 828755251310133384) (lf 117657073090646) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 6107603027) (lf 1112511164757819428) (lf 6107603027) (lf 6107603027)) (node (lf 16980549861) (lf 120955809267726) (lf 16980549861) (lf 16980549861)) (lf 3441003))) (node (node (node (lf 9740061028098481635332) (lf 13086752798) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1564851) (lf 810742502201393192) (lf 1564851) (lf 1564851)) (node (lf 69825498701911) (lf 7231763262812585050120) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304358985951) (lf 936838887815594020) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 2080579607) (lf 138550008963196) (lf 2080579607) (lf 2080579607)) (node (lf 8523341855) (lf 9371846805035894243374) (lf 8523341855) (lf 8523341855)) (node (lf 135255904018598) (lf 140746616209416) (lf 135255904018598) (lf 135255904018598)) (node (lf 3277077) (lf 990899676335620164) (lf 3277077) (lf 3277077))) (node (node (lf 10773132748219717271556) (lf 116557561364544) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1794255) (lf 16577003528) (lf 1794255) (lf 1794255)) (node (lf 9372026984762097385646) (lf 122055186694156) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3293509)) (node (node (lf 129753983254668) (lf 126453166162016) (lf 129753983254668) (lf 129753983254668)) (node (lf 12544308434414017740820) (lf 107760126050372) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 13872528070710259515448) (lf 7674584206371291693076) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 3539315))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 155653) (lf 155653)) (node (lf 3154468879) (lf 136348770959456) (lf 3154468879) (lf 3154468879)) (node (lf 14832804037) (lf 13154803780) (lf 14832804037) (lf 14832804037)) (node (lf 17249018041) (lf 990873288056324116) (lf 17249018041) (lf 17249018041))) (node (node (lf 11342520455) (lf 117660831105054) (lf 11342520455) (lf 11342520455)) (node (lf 2023615) (lf 94569275064360) (lf 2023615) (lf 2023615)) (node (lf 69825364451359) (lf 8781289765007005958152) (lf 69825364451359) (lf 69825364451359)) (node (lf 140204578824415) (lf 882795691616272420) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 5838725143) (lf 107214061174830) (lf 5838725143) (lf 5838725143)) (node (lf 4362592317) (lf 131953475452980) (lf 4362592317) (lf 4362592317)) (node (lf 8255283307) (lf 639588117598289932) (lf 8255283307) (lf 8255283307)) (node (lf 3490073) (lf 8117504248913009967172) (lf 3490073) (lf 3490073))) (node (node (lf 95119098552483) (lf 13087014976) (lf 95119098552483) (lf 95119098552483)) (node (lf 1925339) (lf 98415686270988) (lf 1925339) (lf 1925339)) (node (lf 141303419347153) (lf 9445795892225754628108) (lf 141303419347153) (lf 141303419347153)) (lf 3293511))) (node (node (node (lf 1204359) (lf 3309953) (lf 1204359) (lf 1204359)) (node (lf 20401471528) (lf 1135033559263707238) (lf 20401471528) (lf 20401471528)) (node (lf 122609976631447) (lf 130849266253875) (lf 122609976631447) (lf 122609976631447)) (node (lf 16846119099) (lf 8117504222524730900500) (lf 16846119099) (lf 16846119099))) (node (node (lf 1417357) (lf 783718698635870248) (lf 1417357) (lf 1417357)) (node (lf 16711622837) (lf 131952670408744) (lf 16711622837) (lf 16711622837)) (node (lf 1585337444088922204) (lf 693629114103578632) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 70926889590849) (lf 8707854084876131860516) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 10404369013426501148682) (lf 1144021519413788718) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 11953940565910645915652) (lf 1135017065582231616) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 200118431989860) (lf 84671790792716) (lf 200118431989860) (lf 200118431989860)) (node (lf 3309861) (lf 1062963868517138502) (lf 3309861) (lf 3309861))) (node (node (lf 8412526037914533249156) (lf 109960491696200) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6376005711) (lf 9529876494) (lf 6376005711) (lf 6376005711)) (node (lf 2056437) (lf 7674584203072756809742) (lf 2056437) (lf 2056437)) (lf 3490133))) (node (node (node (lf 2483134469) (lf 13086752792) (lf 2483134469) (lf 2483134469)) (node (lf 93091568025198314593337364) (lf 900812289282998296) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6107586587) (lf 14764703795) (lf 6107586587) (lf 6107586587)) (node (lf 139105067180253) (lf 936833390257455130) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1155209) (lf 1026927928699289640) (lf 1155209) (lf 1155209)) (node (lf 1548349) (lf 131953878990906) (lf 1548349) (lf 1548349)) (node (lf 64328208785445) (lf 1071931485487185928) (lf 64328208785445) (lf 64328208785445)) (node (lf 3227907) (lf 990906273405468714) (lf 3227907) (lf 3227907))) (node (node (lf 1810621) (lf 131954483036212) (lf 1810621) (lf 1810621)) (node (lf 98531217821735768159698950) (lf 9372081006510169096264) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104127393965) (lf 9395585036) (lf 139104127393965) (lf 139104127393965)) (node (lf 3391797) (lf 1153051255569743942) (lf 3391797) (lf 3391797))) (node (node (lf 15503515783) (lf 116561319559252) (lf 15503515783) (lf 15503515783)) (node (lf 1712209) (lf 84670381867034) (lf 1712209) (lf 1712209)) (node (lf 8121131061) (lf 990869989521670158) (lf 8121131061) (lf 8121131061)) (lf 3539297))) (node (node (node (lf 1543626759) (lf 138547794247704) (lf 1543626759) (lf 1543626759)) (node (lf 516147) (lf 131952669949982) (lf 516147) (lf 516147)) (node (lf 68725987057749) (lf 630578719320277000) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872513899808129212) (lf 8191291202118238208026) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 46730922074131) (lf 13087637568) (lf 46730922074131) (lf 46730922074131)) (node (lf 16980091053) (lf 136350985551968) (lf 16980091053) (lf 16980091053)) (node (lf 1099008066820014244) (lf 8117504215927661133832) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3293453) (lf 990895278289109052) (lf 3293453) (lf 3293453))) (node (node (lf 2886000675) (lf 1035930178205564986) (lf 2886000675) (lf 2886000675)) (node (lf 647179) (lf 846775145363636232) (lf 647179) (lf 647179)) (node (lf 132507192058031) (lf 1071933684510670860) (lf 132507192058031) (lf 132507192058031)) (node (lf 3309885) (lf 122060555403356) (lf 3309885) (lf 3309885))) (node (node (lf 58827831861283) (lf 1035945575126450262) (lf 58827831861283) (lf 58827831861283)) (node (lf 14430134419) (lf 114361222430762) (lf 14430134419) (lf 14430134419)) (node (lf 16443416757) (lf 130851414065166) (lf 16443416757) (lf 16443416757)) (lf 3309933)))) (node (node (node (node (lf 286727) (lf 3187075) (lf 286727) (lf 286727)) (node (lf 7449468943) (lf 139647305891936) (lf 7449468943) (lf 7449468943)) (node (lf 14295802005) (lf 114361222430790) (lf 14295802005) (lf 14295802005)) (node (lf 8389615723) (lf 846758098504220692) (lf 8389615723) (lf 8389615723))) (node (node (lf 106507) (lf 125357412614174) (lf 106507) (lf 106507)) (node (lf 1515577) (lf 6641611585233067819048) (lf 1515577) (lf 1515577)) (node (lf 140202699612375) (lf 666607514460258312) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445881521099734106334) (lf 936838887815823396) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 13745439023113) (lf 963865987097739310) (lf 13745439023113) (lf 13745439023113)) (node (lf 11806492703664705601592) (lf 9371846808334429126708) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449960491) (lf 5682263784414951669772) (lf 7449960491) (lf 7449960491)) (node (lf 3244315) (lf 8781587035567761784900) (lf 3244315) (lf 3244315))) (node (node (lf 125905692565667) (lf 126456924258368) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027432133) (lf 98415686500364) (lf 14027432133) (lf 14027432133)) (node (lf 140753663541456) (lf 81373390077966) (lf 140753663541456) (lf 140753663541456)) (lf 3195211))) (node (node (node (lf 1335435) (lf 13087014923) (lf 1335435) (lf 1335435)) (node (lf 483379) (lf 136355549110392) (lf 483379) (lf 483379)) (node (lf 16711868617) (lf 13959299123) (lf 16711868617) (lf 16711868617)) (node (lf 70926889492541) (lf 8781587009179482718228) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 9961593097067773902854) (lf 837761898996252712) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 33539064422427) (lf 1135039058768003112) (lf 33539064422427) (lf 33539064422427)) (node (lf 6913040483) (lf 738665108498317320) (lf 6913040483) (lf 6913040483)) (node (lf 14167680482238152835136) (lf 12616957994) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 1269909) (lf 107214463828020) (lf 1269909) (lf 1269909)) (node (lf 7822338331541218279556) (lf 138546787385408) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 132507057873125) (lf 7674584201973245181964) (lf 132507057873125) (lf 132507057873125)) (node (lf 3522857) (lf 14764703814) (lf 3522857) (lf 3522857))) (node (node (lf 2751782947) (lf 131954818244680) (lf 2751782947) (lf 2751782947)) (node (lf 7449731143) (lf 81367283351572) (lf 7449731143) (lf 7449731143)) (node (lf 2056439) (lf 78070023536654) (lf 2056439) (lf 2056439)) (lf 3490135))) (node (node (node (lf 4630814725) (lf 117657073008664) (lf 4630814725) (lf 4630814725)) (node (lf 134702591025317) (lf 138550008840216) (lf 134702591025317) (lf 134702591025317)) (node (lf 16846135515) (lf 14899142750) (lf 16846135515) (lf 16846135515)) (node (lf 141304224719069) (lf 846761397039104026) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1812111379) (lf 1116985075893731368) (lf 1812111379) (lf 1812111379)) (node (lf 68723839311925) (lf 16107536448) (lf 68723839311925) (lf 68723839311925)) (node (lf 130307497681093) (lf 103363220307976) (lf 130307497681093) (lf 130307497681093)) (node (lf 3326211) (lf 1071971067906097194) (lf 3326211) (lf 3326211))) (node (node (lf 990895282450497676) (lf 1144013270727770164) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 44535120453641) (lf 1135043453861691488) (lf 44535120453641) (lf 44535120453641)) (node (lf 9298240007368015970476) (lf 846753700457709580) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3522869) (lf 8707854109065387671632) (lf 3522869) (lf 3522869))) (node (node (lf 3825541157) (lf 131955623551060) (lf 3825541157) (lf 3825541157)) (node (lf 184724396580942) (lf 1071941381091909658) (lf 184724396580942) (lf 184724396580942)) (node (lf 7852564565) (lf 1071934784022298638) (lf 7852564565) (lf 7852564565)) (lf 3539301))) (node (node (node (lf 10134560903) (lf 92368305192990) (lf 10134560903) (lf 10134560903)) (node (lf 319511) (lf 16107536414) (lf 319511) (lf 319511)) (node (lf 1567320846287716436) (lf 76974940848136) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 70927023726687) (lf 120956614574106) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 12147925139) (lf 13087637600) (lf 12147925139) (lf 12147925139)) (node (lf 4362592303) (lf 138554572636284) (lf 4362592303) (lf 4362592303)) (node (lf 13208400242012121219110) (lf 8781587002582412951560) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3244303) (lf 114361826410556) (lf 3244303) (lf 3244303))) (node (node (lf 15235063971) (lf 1116999922454822970) (lf 15235063971) (lf 15235063971)) (node (lf 12175328519692063621130) (lf 98415418064904) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 140203773452495) (lf 114358605185036) (lf 140203773452495) (lf 140203773452495)) (node (lf 3440961) (lf 130856782774366) (lf 3440961) (lf 3440961))) (node (node (lf 10994736881380117200906) (lf 1117010368419266646) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 51132995625029) (lf 140746078707754) (lf 51132995625029) (lf 51132995625029)) (node (lf 974951) (lf 9445804900524521013262) (lf 974951) (lf 974951)) (lf 3285391)))) (node (node (node (node (lf 548899) (lf 3416479) (lf 548899) (lf 548899)) (node (lf 104465350049934) (lf 131956697751652) (lf 104465350049934) (lf 104465350049934)) (node (lf 9003002017000365523092) (lf 120958292295750) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523833403) (lf 7674728321559367811092) (lf 8523833403) (lf 8523833403))) (node (node (lf 1155211) (lf 136352529055774) (lf 1155211) (lf 1155211)) (node (lf 8120639541) (lf 7379535391378320605224) (lf 8120639541) (lf 8120639541)) (node (lf 139652943790286) (lf 7674512142180183867400) (lf 139652943790286) (lf 139652943790286)) (node (lf 2105473) (lf 1062939679261245476) (lf 2105473) (lf 2105473))) (node (node (lf 1261038683667218452) (lf 1026927929101942830) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1614019) (lf 131953878106170) (lf 1614019) (lf 1614019)) (node (lf 16040960235) (lf 7674512144379207122956) (lf 16040960235) (lf 16040960235)) (node (lf 3359007) (lf 122058944790596) (lf 3359007) (lf 3359007))) (node (node (lf 125905692598437) (lf 136348770959424) (lf 125905692598437) (lf 125905692598437)) (node (lf 15906480325) (lf 936847138179645452) (lf 15906480325) (lf 15906480325)) (node (lf 958547) (lf 7674539167076483022862) (lf 958547) (lf 958547)) (lf 3342667))) (node (node (node (lf 1597603) (lf 11543863320) (lf 1597603) (lf 1597603)) (node (lf 1532083) (lf 1135043454868357240) (lf 1532083) (lf 1532083)) (node (lf 16644751572) (lf 1062963873282097232) (lf 16644751572) (lf 16644751572)) (node (lf 114852675792889672658419804) (lf 9445723839029763080212) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 11745222791) (lf 900812293779554344) (lf 11745222791) (lf 11745222791)) (node (lf 94905178124558541550665770) (lf 131953073684526) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15772459235) (lf 9445471630853560107016) (lf 15772459235) (lf 15772459235)) (node (lf 141304224751857) (lf 1062957271447273514) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 14832328853) (lf 954870335466537012) (lf 14832328853) (lf 14832328853)) (node (lf 56630151028807) (lf 139654083887168) (lf 56630151028807) (lf 56630151028807)) (node (lf 132507057823949) (lf 8707601870102859120652) (lf 132507057823949) (lf 132507057823949)) (node (lf 3309867) (lf 14898937926) (lf 3309867) (lf 3309867))) (node (node (lf 6912532515) (lf 1135017070347386952) (lf 6912532515) (lf 6912532515)) (node (lf 7449731087) (lf 936847138716516372) (lf 7449731087) (lf 7449731087)) (node (lf 2056371) (lf 1152999578522697742) (lf 2056371) (lf 2056371)) (lf 3293533))) (node (node (node (lf 11074117765) (lf 125353654517784) (lf 11074117765) (lf 11074117765)) (node (lf 6936804533563976614036) (lf 109955995140120) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14967070875) (lf 15973376110) (lf 14967070875) (lf 14967070875)) (node (lf 141304224522429) (lf 936833390257684506) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10403094675) (lf 1144006673658003496) (lf 10403094675) (lf 10403094675)) (node (lf 1423205656265465908) (lf 109962706288712) (lf 1423205656265465908) (lf 1423205656265465908)) (node (lf 134706081079461) (lf 8781532959386884407304) (lf 134706081079461) (lf 134706081079461)) (node (lf 3178761) (lf 1153042459476590634) (lf 3178761) (lf 3178761))) (node (node (lf 52228882882575) (lf 900822189384204346) (lf 52228882882575) (lf 52228882882575)) (node (lf 14027399365) (lf 1135043461646352504) (lf 14027399365) (lf 14027399365)) (node (lf 69826438291503) (lf 7674728317161321299980) (lf 69826438291503) (lf 69826438291503)) (node (lf 3473719) (lf 8707863116264642429008) (lf 3473719) (lf 3473719))) (node (node (lf 10920724715757726105608) (lf 1135023667417153620) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 16174948553) (lf 936847139790258212) (lf 16174948553) (lf 16174948553)) (node (lf 16712114405) (lf 8707800029585975410702) (lf 16712114405) (lf 16712114405)) (lf 3457383))) (node (node (node (lf 1122313) (lf 107214061027358) (lf 1122313) (lf 1122313)) (node (lf 1515687) (lf 109955995140126) (lf 1515687) (lf 1515687)) (node (lf 1135028616763703500) (lf 5460875831733246869512) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 115457138711701987074490430) (lf 140747824168986) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 954862087049461892) (lf 16107724972) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4228341791) (lf 1144052855360962684) (lf 4228341791) (lf 4228341791)) (node (lf 135255904018658) (lf 122054918258696) (lf 135255904018658) (lf 135255904018658)) (node (lf 3490067) (lf 130854501072956) (lf 3490067) (lf 3490067))) (node (node (lf 55528088969251) (lf 1144021520219095098) (lf 55528088969251) (lf 55528088969251)) (node (lf 1925325) (lf 936823497270362120) (lf 1925325) (lf 1925325)) (node (lf 9372026984762366017710) (lf 120955675049996) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3195205)) (node (node (lf 130304812884109) (lf 1144031966183538774) (lf 130304812884109) (lf 130304812884109)) (node (lf 64327135043605) (lf 103366106071100) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023655) (lf 738671705568083988) (lf 2023655) (lf 2023655)) (lf 3391859)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 1071961176664227982) (lf 1144039662764933220) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12618104422856248672278) (lf 573491) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980598971) (lf 9932685332) (lf 16980598971) (lf 16980598971))) (node (node (lf 147335430619140) (lf 94569275416616) (lf 147335430619140) (lf 147335430619140)) (node (lf 3825541145) (lf 7822320299542938452008) (lf 3825541145) (lf 3825541145)) (node (lf 70925010329693) (lf 8707529810309797806088) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023808609) (lf 8707800041680603316260) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 1269787) (lf 131954482987054) (lf 1269787) (lf 1269787)) (node (lf 55531042054213) (lf 954873077803057216) (lf 55531042054213) (lf 55531042054213)) (node (lf 16846282987) (lf 8781316788803793485836) (lf 16846282987) (lf 16846282987)) (node (lf 3522851) (lf 140750642741316) (lf 3522851) (lf 3522851))) (node (node (lf 125906229436549) (lf 139647305891904) (lf 125906229436549) (lf 125906229436549)) (node (lf 15906480269) (lf 9396215820) (lf 15906480269) (lf 15906480269)) (node (lf 1007667) (lf 8781343811501069385742) (lf 1007667) (lf 1007667)) (lf 3260753))) (node (node (node (lf 1409359877) (lf 107214463729688) (lf 1409359877) (lf 1409359877)) (node (lf 33538930286613) (lf 1144052853146370172) (lf 33538930286613) (lf 33538930286613)) (node (lf 1794139) (lf 1112519963803762768) (lf 1794139) (lf 1794139)) (node (lf 114852675792886373586534460) (lf 140747421515796) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14026924173) (lf 963862688562855976) (lf 14026924173) (lf 14026924173)) (node (lf 1126004373065261234) (lf 98967590010932) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1876069) (lf 936823494652805128) (lf 1876069) (lf 1876069)) (node (lf 141304291852528) (lf 573482) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 1548437) (lf 1026927929504596020) (lf 1548437) (lf 1548437)) (node (lf 98531217821735768226848834) (lf 1144024264971386952) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 132507057627309) (lf 76970511908876) (lf 132507057627309) (lf 132507057627309)) (node (lf 3244337) (lf 15838576710) (lf 3244337) (lf 3244337))) (node (node (lf 11745419427) (lf 1144024269602144328) (lf 11745419427) (lf 11745419427)) (node (lf 16040845519) (lf 16577101844) (lf 16040845519) (lf 16040845519)) (node (lf 2007157) (lf 882783596988366862) (lf 2007157) (lf 2007157)) (lf 3375457))) (node (node (node (lf 13221798021) (lf 16107266072) (lf 13221798021) (lf 13221798021)) (node (lf 9002857884217955877012) (lf 94569274605598) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810525) (lf 5460866824533992112136) (lf 1810525) (lf 1810525)) (node (lf 139104127525053) (lf 1062934181703106586) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14161240211) (lf 107214464712756) (lf 14161240211) (lf 14161240211)) (node (lf 139100906021037) (lf 1135023665873649748) (lf 139100906021037) (lf 139100906021037)) (node (lf 1099008066820260004) (lf 9127378952) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3178765) (lf 15972810794) (lf 3178765) (lf 3178765))) (node (node (lf 10551960982613777399822) (lf 963877535123947578) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 114362699776136) (lf 806225706286743560) (lf 114362699776136) (lf 114362699776136)) (node (lf 13503584176538449985582) (lf 990868890010042380) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3391803) (lf 140751448047696) (lf 3391803) (lf 3391803))) (node (node (lf 101166412513444) (lf 117660831187030) (lf 101166412513444) (lf 101166412513444)) (node (lf 14430150867) (lf 12013830180) (lf 14430150867) (lf 14430150867)) (node (lf 16980549845) (lf 8707854072781503954958) (lf 16980549845) (lf 16980549845)) (lf 3178861))) (node (node (node (lf 9740205143286557491204) (lf 109960491499550) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1466535) (lf 837764099965665320) (lf 1466535) (lf 1466535)) (node (lf 53332690001951) (lf 639585918575034376) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304358985919) (lf 990882084149346340) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 5838675991) (lf 138551552737404) (lf 5838675991) (lf 5838675991)) (node (lf 12819325103) (lf 131953073061934) (lf 12819325103) (lf 12819325103)) (node (lf 1108016365720846502) (lf 9445795890026731372552) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3375385) (lf 13153910852) (lf 3375385) (lf 3375385))) (node (node (lf 10773348927599102173218) (lf 116561319460928) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1925327) (lf 1153019920025387016) (lf 1925327) (lf 1925327)) (node (lf 9372022478413690945710) (lf 8781650055176219508748) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3342661)) (node (node (lf 129754989961356) (lf 126456924258400) (lf 129754989961356) (lf 129754989961356)) (node (lf 14832804051) (lf 135802839941188) (lf 14832804051) (lf 14832804051)) (node (lf 1693419988264583224) (lf 8117306064141126238228) (lf 1693419988264583224) (lf 1693419988264583224)) (lf 3252619))))) (node (node (node (node (node (lf 286725) (lf 3473785) (lf 286725) (lf 286725)) (node (lf 7449468971) (lf 136352529055840) (lf 7449468971) (lf 7449468971)) (node (lf 16443482325) (lf 16577495108) (lf 16443482325) (lf 16443482325)) (node (lf 1153058410315284664) (lf 999880487445282836) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 13490004103) (lf 9328918558) (lf 13490004103) (lf 13490004103)) (node (lf 1368215) (lf 131952939434024) (lf 1368215) (lf 1368215)) (node (lf 69825364418591) (lf 9445372551661757775880) (lf 69825364418591) (lf 69825364418591)) (node (lf 140204578824383) (lf 7674728330355460833316) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 14429642899) (lf 900815592314437678) (lf 14429642899) (lf 14429642899)) (node (lf 4362575929) (lf 7822320306140008218676) (lf 4362575929) (lf 4362575929)) (node (lf 7315742763) (lf 7674485122781442850828) (lf 7315742763) (lf 7315742763)) (node (lf 3522841) (lf 8191291225207982391364) (lf 3522841) (lf 3522841))) (node (node (lf 99517145063587) (lf 125353654517824) (lf 99517145063587) (lf 99517145063587)) (node (lf 1794187) (lf 135799081615372) (lf 1794187) (lf 1794187)) (node (lf 140753663541484) (lf 666610814874189838) (lf 140753663541484) (lf 140753663541484)) (lf 3490121))) (node (node (node (lf 1335431) (lf 13087637515) (lf 1335431) (lf 1335431)) (node (lf 20401618990) (lf 1135033563021803622) (lf 20401618990) (lf 20401618990)) (node (lf 1108007568553951382) (lf 130849870561350) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9372081034554964132026) (lf 8191291198819703324692) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1171471) (lf 878297596123529256) (lf 1171471) (lf 1171471)) (node (lf 16711622825) (lf 1116985074618466344) (lf 16711622825) (lf 16711622825)) (node (lf 1585337444088922192) (lf 7674539163777948139528) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 70926889394241) (lf 8781641061171104284708) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 10404369013426299748362) (lf 837768496066019380) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 125908377215173) (lf 1144024264971190336) (lf 125908377215173) (lf 125908377215173)) (node (lf 200119438647402) (lf 8781343810401557757964) (lf 200119438647402) (lf 200119438647402)) (node (lf 3375401) (lf 1071971067906097222) (lf 3375401) (lf 3375401))) (node (node (lf 8412526040113556504708) (lf 109964249792584) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7449747535) (lf 12013649934) (lf 7449747535) (lf 7449747535)) (node (lf 2007267) (lf 8117306060842591354894) (lf 2007267) (lf 2007267)) (lf 3359063))) (node (node (node (lf 4630618117) (lf 109964249595928) (lf 4630618117) (lf 4630618117)) (node (lf 93091568007182266614972436) (lf 92365419511832) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8255135771) (lf 14765416540) (lf 8255135771) (lf 8255135771)) (node (lf 139105067180221) (lf 990876586591207450) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1712269) (lf 1035920282600914984) (lf 1712269) (lf 1712269)) (node (lf 35738222026805) (lf 1135009372222488634) (lf 35738222026805) (lf 35738222026805)) (node (lf 13134604257418382426180) (lf 1152996279987814408) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3252619) (lf 999913472794427434) (lf 3252619) (lf 3252619))) (node (node (lf 12684796045) (lf 1116999922052169780) (lf 12684796045) (lf 12684796045)) (node (lf 1646665) (lf 136355548954720) (lf 1646665) (lf 1646665)) (node (lf 9298240007368016167116) (lf 1062926485121482764) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3424565) (lf 1153052355081388102) (lf 3424565) (lf 3424565))) (node (node (lf 8486285992611741450374) (lf 1026937272601968724) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1513262256791076936) (lf 936847139119169562) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8389566565) (lf 999877188910628878) (lf 8389566565) (lf 8389566565)) (lf 3375461))) (node (node (node (lf 2617368583) (lf 138551552344088) (lf 2617368583) (lf 2617368583)) (node (lf 417815) (lf 1116985074618007582) (lf 417815) (lf 417815)) (node (lf 12839492374438441861204) (lf 7674476113383164837896) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9335178535360133824700) (lf 114359544709146) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 46732801155093) (lf 116561320181844) (lf 46732801155093) (lf 46732801155093)) (node (lf 1135011022429913260) (lf 138550008840288) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1892455) (lf 8191291192222633558024) (lf 1892455) (lf 1892455)) (node (lf 3326221) (lf 12617039932) (lf 3326221) (lf 3326221))) (node (node (lf 6644129827) (lf 1035935129162006586) (lf 6644129827) (lf 6644129827)) (node (lf 745539) (lf 882780298319126536) (lf 745539) (lf 745539)) (node (lf 140203907735759) (lf 1152998479011299340) (lf 140203907735759) (lf 140203907735759)) (node (lf 3350935) (lf 129757136912476) (lf 3350935) (lf 3350935))) (node (node (lf 10994520702000933650442) (lf 131955757768790) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14698569875) (lf 120952453488682) (lf 14698569875) (lf 14698569875)) (node (lf 9298276040562678857908) (lf 140747018862606) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 3342701)))) (node (node (node (node (lf 548871) (lf 3219847) (lf 548871) (lf 548871)) (node (lf 61026049810447) (lf 139651063988320) (lf 61026049810447) (lf 61026049810447)) (node (lf 16443416725) (lf 114357195898950) (lf 16443416725) (lf 16443416725)) (node (lf 8389615707) (lf 8117414150532183326740) (lf 8389615707) (lf 8389615707))) (node (node (lf 122891) (lf 126453166161950) (lf 122891) (lf 122891)) (node (lf 4362543157) (lf 6862972514117985091624) (lf 4362543157) (lf 4362543157)) (node (lf 1144036915530088654) (lf 6936642379230459625480) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 9445881521099734106302) (lf 990882084149575716) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 31337759285257) (lf 963877534318641198) (lf 31337759285257) (lf 31337759285257)) (node (lf 1597507) (lf 1135006070466150452) (lf 1597507) (lf 1597507)) (node (lf 7181459499) (lf 6051198665889813790732) (lf 7181459499) (lf 7181459499)) (node (lf 3277083) (lf 9445669822222513602628) (lf 3277083) (lf 3277083))) (node (node (lf 125906229436579) (lf 16107266112) (lf 125906229436579) (lf 125906229436579)) (node (lf 14832771277) (lf 76973800472588) (lf 14832771277) (lf 14832771277)) (node (lf 140753663525072) (lf 8707529813608332689422) (lf 140753663525072) (lf 140753663525072)) (lf 3244363))) (node (node (node (lf 1597579) (lf 125357412614155) (lf 1597579) (lf 1597579)) (node (lf 417827) (lf 136355549569144) (lf 417827) (lf 417827)) (node (lf 16711852233) (lf 13960110160) (lf 16711852233) (lf 16711852233)) (node (lf 70926889361469) (lf 8191345242015231868948) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 9961593105863866925062) (lf 878304193193394216) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 67624059232283) (lf 1144046258022760488) (lf 67624059232283) (lf 67624059232283)) (node (lf 7181492323) (lf 7231862342004387381256) (lf 7181492323) (lf 7181492323)) (node (lf 141304359002361) (lf 107756837699626) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1269901) (lf 900818890849321012) (lf 1269901) (lf 1269901)) (node (lf 8412634141899923931268) (lf 139646433230912) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132507057873069) (lf 8117306059743079727116) (lf 132507057873069) (lf 132507057873069)) (node (lf 3162411) (lf 1062970465587003462) (lf 3162411) (lf 3162411))) (node (node (lf 3154452519) (lf 131954818703432) (lf 3154452519) (lf 3154452519)) (node (lf 5302181903) (lf 98416223371284) (lf 5302181903) (lf 5302181903)) (node (lf 2023651) (lf 936826793187688462) (lf 2023651) (lf 2023651)) (lf 3539287))) (node (node (node (lf 10000343173) (lf 117660831105048) (lf 10000343173) (lf 10000343173)) (node (lf 103915996881045) (lf 139649520484376) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832853147) (lf 15838576691) (lf 14832853147) (lf 14832853147)) (node (lf 141304224719037) (lf 7674728324857902694426) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1812127763) (lf 1116999921246863400) (lf 1812127763) (lf 1812127763)) (node (lf 1423172670715281460) (lf 136350985551936) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 130307497681061) (lf 8191237149027105013768) (lf 130307497681061) (lf 130307497681061)) (node (lf 3514795) (lf 1153035862406725674) (lf 3514795) (lf 3514795))) (node (node (lf 17044242358287) (lf 1144021519816441908) (lf 17044242358287) (lf 17044242358287)) (node (lf 44535120437257) (lf 1144050653250650208) (lf 44535120437257) (lf 44535120437257)) (node (lf 9298226494919463764140) (lf 103363488743436) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3359031) (lf 8781641085360360095824) (lf 3359031) (lf 3359031))) (node (node (lf 2751766537) (lf 131955624009812) (lf 2751766537) (lf 2751766537)) (node (lf 184724396580936) (lf 135800692228132) (lf 184724396580936) (lf 184724396580936)) (node (lf 7852564533) (lf 1152999578522927118) (lf 7852564533) (lf 7852564533)) (lf 3359079))) (node (node (node (lf 11208302727) (lf 107213658325022) (lf 11208302727) (lf 11208302727)) (node (lf 93696104730989123072213014) (lf 138550008840222) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1567320846489067604) (lf 8707493781512778776584) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 115457138711704186634747998) (lf 122056126218266) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 14295408787) (lf 125357413204068) (lf 14295408787) (lf 14295408787)) (node (lf 4362592287) (lf 139654084264062) (lf 4362592287) (lf 4362592287)) (node (lf 13208400238163494748198) (lf 9445669789237164769288) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3260687) (lf 120958896275516) (lf 3260687) (lf 3260687))) (node (node (lf 1017911383462019235) (lf 1135009370007896122) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1695949) (lf 135798813409288) (lf 1695949) (lf 1695949)) (node (lf 140203773452463) (lf 8707800028486463782924) (lf 140203773452463) (lf 140203773452463)) (node (lf 3522881) (lf 130857722298476) (lf 3522881) (lf 3522881))) (node (node (lf 103915460010125) (lf 1135024763170685014) (lf 103915460010125) (lf 103915460010125)) (node (lf 46734814781461) (lf 882808893070671932) (lf 46734814781461) (lf 46734814781461)) (node (lf 974935) (lf 7674539170375017906196) (lf 974935) (lf 974935)) (lf 3309935)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441021) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130854635823270) (lf 1117018065000661092) (lf 130854635823270) (lf 130854635823270)) (node (lf 1761367) (lf 120954265763910) (lf 1761367) (lf 1761367)) (node (lf 17114833147) (lf 107762072190996) (lf 17114833147) (lf 17114833147))) (node (node (lf 1171595) (lf 138547794247710) (lf 1171595) (lf 1171595)) (node (lf 4362543145) (lf 1080966176425066536) (lf 4362543145) (lf 4362543145)) (node (lf 139652943757518) (lf 8117233999950018412552) (lf 139652943757518) (lf 139652943757518)) (node (lf 70927023841401) (lf 1071946878650204196) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 10330428896601853558792) (lf 1035923581135798318) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1728707) (lf 1080973874214535226) (lf 1728707) (lf 1728707)) (node (lf 15906726115) (lf 8191020978444014092300) (lf 15906726115) (lf 15906726115)) (node (lf 3440927) (lf 8707863109667572662340) (lf 3440927) (lf 3440927))) (node (node (lf 125906229469349) (lf 136352529055808) (lf 125906229469349) (lf 125906229469349)) (node (lf 13758931085) (lf 936825696293617676) (lf 13758931085) (lf 13758931085)) (node (lf 958515) (lf 8117261024846317568014) (lf 958515) (lf 958515)) (lf 3178833))) (node (node (node (lf 7158066364012550996100) (lf 13087637528) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466531) (lf 1135043458626453624) (lf 1466531) (lf 1466531)) (node (lf 136353804878024) (lf 1071971067906097203) (lf 136353804878024) (lf 136353804878024)) (node (lf 114852675792889672658419772) (lf 122055723565076) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 927837190347636870) (lf 900827139132686376) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 94905178124558541550665754) (lf 837768498280611892) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15369789603) (lf 846751500763217928) (lf 15369789603) (lf 15369789603)) (node (lf 1157564759124410608) (lf 114354578571306) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 14832328845) (lf 963869285632622644) (lf 14832328845) (lf 14832328845)) (node (lf 56630687899719) (lf 9371900862525073948744) (lf 56630687899719) (lf 56630687899719)) (node (lf 132507057823917) (lf 8781388846397831544844) (lf 132507057823917) (lf 132507057823917)) (node (lf 3326251) (lf 1062971565098647622) (lf 3326251) (lf 3326251))) (node (node (lf 6912598055) (lf 1144024264971190283) (lf 6912598055) (lf 6912598055)) (node (lf 14966989007) (lf 9932529684) (lf 14966989007) (lf 14966989007)) (node (lf 1859795) (lf 846754799969337358) (lf 1859795) (lf 1859795)) (lf 3342685))) (node (node (node (lf 13221601413) (lf 125357412614168) (lf 13221601413) (lf 13221601413)) (node (lf 9002857885867424759972) (lf 138546787123224) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698569883) (lf 16577839214) (lf 14698569883) (lf 14698569883)) (node (lf 139104664527069) (lf 990876586591436826) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14161191059) (lf 1144021519011135528) (lf 14161191059) (lf 14161191059)) (node (lf 103916399665325) (lf 131954818515016) (lf 103916399665325) (lf 103916399665325)) (node (lf 130307497435301) (lf 936823494653034504) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211529) (lf 14898937898) (lf 3211529) (lf 3211529))) (node (node (lf 10551816850382935736334) (lf 900827140340645946) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 114912455598217) (lf 1144050660901109880) (lf 114912455598217) (lf 114912455598217)) (node (lf 61029808201775) (lf 8191237151226128269324) (lf 61029808201775) (lf 61029808201775)) (node (lf 3506487) (lf 8781650092559614853200) (lf 3506487) (lf 3506487))) (node (node (lf 92919941079177) (lf 1144030862913814612) (lf 92919941079177) (lf 92919941079177)) (node (lf 1080978823360118984) (lf 1112503468176310308) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16712114389) (lf 8781587005880947834894) (lf 16712114389) (lf 16712114389)) (lf 3506535))) (node (node (node (lf 22541666164743) (lf 98965375057950) (lf 22541666164743) (lf 22541666164743)) (node (lf 1515671) (lf 1144024264971190302) (lf 1515671) (lf 1515671)) (node (lf 1826911) (lf 5682236760618164142088) (lf 1826911) (lf 1826911)) (node (lf 115457101795695841518534718) (lf 846766893926006820) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1237015) (lf 136350985707640) (lf 1237015) (lf 1237015)) (node (lf 8523341883) (lf 95663954591790) (lf 8523341883) (lf 8523341883)) (node (lf 1108016365720846502) (lf 129751499767816) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3195157) (lf 140750105870396) (lf 3195157) (lf 3195157))) (node (node (lf 55528894275619) (lf 109960491499584) (lf 55528894275619) (lf 55528894275619)) (node (lf 1679499) (lf 990890333439754248) (lf 1679499) (lf 1679499)) (node (lf 8855513644349823500462) (lf 8707854071681992327180) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3227973)) (node (node (lf 103365704188044) (lf 125353654517856) (lf 103365704188044) (lf 103365704188044)) (node (lf 12544308438262509879364) (lf 12617932860) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023639) (lf 7231862348601457147924) (lf 2023639) (lf 2023639)) (lf 3473779)))) (node (node (node (node (lf 1335429) (lf 3441023) (lf 1335429) (lf 1335429)) (node (lf 1071961176664227982) (lf 131956831510630) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12618104422856248573974) (lf 1466438) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17114816747) (lf 1062930883168223252) (lf 17114816747) (lf 17114816747))) (node (node (lf 147335430619140) (lf 94569274826792) (lf 147335430619140) (lf 147335430619140)) (node (lf 8120639529) (lf 900812290893873192) (lf 8120639529) (lf 8120639529)) (node (lf 70925010329681) (lf 8781316786604770230280) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023808577) (lf 8781587017975575740452) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 50031738740763) (lf 1116988374428614702) (lf 50031738740763) (lf 50031738740763)) (node (lf 55530236715013) (lf 109957605818432) (lf 55530236715013) (lf 55530236715013)) (node (lf 1126030764565946594) (lf 693631311247785996) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3178789) (lf 990906273405468742) (lf 3178789) (lf 3178789))) (node (node (lf 6641602578041397330052) (lf 139651063988288) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8707854109071898083468) (lf 16577036300) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811091) (lf 9445426598155821203470) (lf 811091) (lf 811091)) (lf 3293521))) (node (node (node (lf 2483101701) (lf 102263909990424) (lf 2483101701) (lf 2483101701)) (node (lf 33538661720085) (lf 1144052856904466556) (lf 33538661720085) (lf 33538661720085)) (node (lf 6376104027) (lf 1153035862406725683) (lf 6376104027) (lf 6376104027)) (node (lf 141304224768237) (lf 738675005982015514) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1171593) (lf 963877533915988008) (lf 1171593) (lf 1171593)) (node (lf 9224227824150620029082) (lf 1135006073687605300) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 59930162520133) (lf 990866690986557448) (lf 59930162520133) (lf 59930162520133)) (node (lf 141304157634800) (lf 129749620408362) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 1810581) (lf 1035926879670681652) (lf 1810581) (lf 1810581)) (node (lf 98530627489893313900199942) (lf 1135039060915486792) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 139104127590605) (lf 936825693676060684) (lf 139104127590605) (lf 139104127590605)) (node (lf 3309873) (lf 15972810822) (lf 3309873) (lf 3309873))) (node (node (lf 15503515811) (lf 963886877818667092) (lf 15503515811) (lf 15503515811)) (node (lf 14966972559) (lf 1071938082557026324) (lf 14966972559) (lf 14966972559)) (node (lf 8389599349) (lf 7674728318260832927758) (lf 8389599349) (lf 8389599349)) (lf 3440993))) (node (node (node (lf 1105927) (lf 16106676248) (lf 1105927) (lf 1105927)) (node (lf 516153) (lf 92363272028190) (lf 516153) (lf 516153)) (node (lf 53332555817045) (lf 5682227753418909384712) (lf 53332555817045) (lf 53332555817045)) (node (lf 9445872513900345131228) (lf 1071941381092065306) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 7748434236364146507923) (lf 102266125246522) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980091067) (lf 117659287683158) (lf 16980091067) (lf 16980091067)) (node (lf 1062975421309026468) (lf 1062924286098456584) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3195149) (lf 17180917802) (lf 3195149) (lf 3195149))) (node (node (lf 10551960982613777367054) (lf 102263910301754) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 647235) (lf 666607519627640840) (lf 647235) (lf 647235)) (node (lf 13503584176538181550126) (lf 999876089399001100) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3440955) (lf 8781713142954398154832) (lf 3440955) (lf 3440955))) (node (node (lf 92919873962120) (lf 1026938372113596502) (lf 92919873962120) (lf 92919873962120)) (node (lf 14698586323) (lf 1112518861339328548) (lf 14698586323) (lf 14698586323)) (node (lf 16980549813) (lf 9445723835731228196878) (lf 16980549813) (lf 16980549813)) (lf 3195245))) (node (node (node (lf 9740205152082650513412) (lf 109964249595934) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1466519) (lf 94569274802216) (lf 1466519) (lf 1466519)) (node (lf 69825498701855) (lf 8117206978352254140424) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304358887647) (lf 11006197796) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 2080563219) (lf 139651064365182) (lf 2080563219) (lf 2080563219)) (node (lf 17114325179) (lf 1135039059170656302) (lf 17114325179) (lf 17114325179)) (node (lf 1925227) (lf 5460875833932270125068) (lf 1925227) (lf 1925227)) (node (lf 3408153) (lf 1062957271447289924) (lf 3408153) (lf 3408153))) (node (node (lf 10773348921001831055364) (lf 117657073008704) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1695883) (lf 806225706555179020) (lf 1695883) (lf 1695883)) (node (lf 141303419363565) (lf 129751768203276) (lf 141303419363565) (lf 141303419363565)) (lf 3162439)) (node (node (lf 1062952877763625100) (lf 16107266144) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14295916741) (lf 936856486645727300) (lf 14295916741) (lf 14295916741)) (node (lf 1693423836756623416) (lf 90169885884436) (lf 1693423836756623416) (lf 1693423836756623416)) (lf 3375481))))) (node (node (node (node (node (lf 90119) (lf 3506553) (lf 90119) (lf 90119)) (node (lf 3154436111) (lf 138547794247776) (lf 3154436111) (lf 3154436111)) (node (lf 14832803989) (lf 1062957276212330564) (lf 14832803989) (lf 14832803989)) (node (lf 2056315) (lf 9932455956) (lf 2056315) (lf 2056315))) (node (node (lf 13490266249) (lf 13087014942) (lf 13490266249) (lf 13490266249)) (node (lf 2023591) (lf 1135001675372658728) (lf 2023591) (lf 2023591)) (node (lf 105785658228184424664186958) (lf 5682263782215928414216) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 140204578693311) (lf 8117450188125295378468) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 14429642887) (lf 954858787842981934) (lf 14429642887) (lf 14429642887)) (node (lf 8657575997) (lf 900818887963639860) (lf 8657575997) (lf 8657575997)) (node (lf 7449960547) (lf 78074720927756) (lf 7449960547) (lf 7449960547)) (node (lf 3162395) (lf 114362363281476) (lf 3162395) (lf 3162395))) (node (node (lf 125905424130211) (lf 125357412614208) (lf 125905424130211) (lf 125905424130211)) (node (lf 1925259) (lf 846775145632071692) (lf 1925259) (lf 1925259)) (node (lf 132507124990160) (lf 7674512145478718750734) (lf 132507124990160) (lf 132507124990160)) (lf 3539273))) (node (node (node (lf 1597575) (lf 107214866432011) (lf 1597575) (lf 1597575)) (node (lf 20401618984) (lf 1144040758518464614) (lf 20401618984) (lf 20401618984)) (node (lf 14430150857) (lf 140754065293382) (lf 14430150857) (lf 14430150857)) (node (lf 2072701) (lf 114359142055956) (lf 2072701) (lf 2072701))) (node (node (lf 25840603750407) (lf 810740301231980584) (lf 25840603750407) (lf 25840603750407)) (node (lf 136351858458792) (lf 1134999473396383784) (lf 136351858458792) (lf 136351858458792)) (node (lf 1585337444088905808) (lf 8117261021547782684680) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 70926620958785) (lf 882808885621522474) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 85232590957989897410068490) (lf 878304193998700596) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125908377247941) (lf 16106913856) (lf 125908377247941) (lf 125908377247941)) (node (lf 1639378441399517284) (lf 6936714439023520940044) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3457321) (lf 1153035862406725702) (lf 3457321) (lf 3457321))) (node (node (lf 8412526040113757855876) (lf 1026930675532202056) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5436465167) (lf 9530433550) (lf 5436465167) (lf 5436465167)) (node (lf 2007251) (lf 90169483231246) (lf 2007251) (lf 2007251)) (lf 3408215))) (node (node (node (lf 2483200005) (lf 116557561364504) (lf 2483200005) (lf 2483200005)) (node (lf 103916265447589) (lf 1116985074618007576) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967087323) (lf 14764925020) (lf 14967087323) (lf 14967087323)) (node (lf 139105067049149) (lf 10335109146) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1712265) (lf 131952670761000) (lf 1712265) (lf 1712265)) (node (lf 68723839311931) (lf 109962706092096) (lf 68723839311931) (lf 68723839311931)) (node (lf 13134604257418382426148) (lf 7231970428395444469768) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3293443) (lf 13959299114) (lf 3293443) (lf 3293443))) (node (node (lf 14832607381) (lf 1135006071473012788) (lf 14832607381) (lf 14832607381)) (node (lf 44535120453701) (lf 138554572243040) (lf 44535120453701) (lf 44535120453701)) (node (lf 9298240007368016167084) (lf 1071933684510441484) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3473717) (lf 8191345275000580702288) (lf 3473717) (lf 3473717))) (node (node (lf 1384489) (lf 1026937276360065108) (lf 1384489) (lf 1384489)) (node (lf 1513262256791076936) (lf 10335182874) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8389566549) (lf 9530032142) (lf 8389566549) (lf 8389566549)) (lf 3391845))) (node (node (node (lf 4764852231) (lf 139647305891864) (lf 4764852231) (lf 4764852231)) (node (lf 516135) (lf 117659287601182) (lf 516135) (lf 516135)) (node (lf 1567305453124927572) (lf 8117197971152999383048) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 9445872510601273245884) (lf 8781587012478017601562) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10182981044251920580612) (lf 117660831809622) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1564735) (lf 139649520484448) (lf 1564735) (lf 1564735)) (node (lf 61029808365639) (lf 114358336749576) (lf 61029808365639) (lf 61029808365639)) (node (lf 3162383) (lf 1062952873400778812) (lf 3162383) (lf 3162383))) (node (node (lf 87650737709102135901454371) (lf 131953878720570) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 876611) (lf 882803942382665736) (lf 876611) (lf 876611)) (node (lf 140203907735727) (lf 8117504218126684389388) (lf 140203907735727) (lf 140203907735727)) (node (lf 3375425) (lf 130856648556636) (lf 3375425) (lf 3375425))) (node (node (lf 10994736874783047434250) (lf 131955758227542) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8043744303020015894674) (lf 417834) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 991351) (lf 8781713106670514438158) (lf 991351) (lf 991351)) (lf 3162479)))) (node (node (node (node (lf 286739) (lf 3375485) (lf 286739) (lf 286739)) (node (lf 131403384938639) (lf 1035953271707844708) (lf 131403384938639) (lf 131403384938639)) (node (lf 134705007206597) (lf 135803645329478) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389615675) (lf 103364025614356) (lf 8389615675) (lf 8389615675))) (node (node (lf 221195) (lf 126456924258334) (lf 221195) (lf 221195)) (node (lf 3825639465) (lf 7379508369780556333096) (lf 3825639465) (lf 3825639465)) (node (lf 122610177982670) (lf 7231790284410349322248) (lf 122610177982670) (lf 122610177982670)) (node (lf 9445881521099733975230) (lf 999889283538534436) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10330428896601853558792) (lf 95666840535086) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 565315) (lf 1135039059573309492) (lf 565315) (lf 565315)) (node (lf 8255266859) (lf 666609713483513868) (lf 8255266859) (lf 8255266859)) (node (lf 3293467) (lf 120959433146436) (lf 3293467) (lf 3293467))) (node (node (lf 99517413531813) (lf 16106676288) (lf 99517413531813) (lf 99517413531813)) (node (lf 15906513101) (lf 135799081844748) (lf 15906513101) (lf 15906513101)) (node (lf 1007733) (lf 9445399576558056931342) (lf 1007733) (lf 1007733)) (lf 3260747))) (node (node (node (lf 1335443) (lf 92368305192984) (lf 1335443) (lf 1335443)) (node (lf 417811) (lf 138554572824700) (lf 417811) (lf 417811)) (node (lf 136353804878024) (lf 13959618640) (lf 136353804878024) (lf 136353804878024)) (node (lf 68727329366109) (lf 120956211920916) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 9961593105864873598986) (lf 92368305389608) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 34638576050203) (lf 9372080988917983051816) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913024035) (lf 7674584199774221926408) (lf 6913024035) (lf 6913024035)) (node (lf 141304359002353) (lf 936856480001851434) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1548443) (lf 900827139937992756) (lf 1548443) (lf 1548443)) (node (lf 8412670170696942895236) (lf 136355548954688) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 139104127639781) (lf 8191093036038052151308) (lf 139104127639781) (lf 139104127639781)) (node (lf 3195179) (lf 1071977664975962182) (lf 3195179) (lf 3195179))) (node (node (lf 6912548903) (lf 1117002671837872200) (lf 6912548903) (lf 6912548903)) (node (lf 7449862223) (lf 81371846983700) (lf 7449862223) (lf 7449862223)) (node (lf 2056419) (lf 9529802766) (lf 2056419) (lf 2056419)) (lf 3195229))) (node (node (node (lf 11074084997) (lf 9328918552) (lf 11074084997) (lf 11074084997)) (node (lf 134702859460773) (lf 131953072652312) (lf 134702859460773) (lf 134702859460773)) (node (lf 14967070931) (lf 15839158380) (lf 14967070931) (lf 14967070931)) (node (lf 141304224653533) (lf 8117450182627737239578) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 82814444134824463330082835) (lf 1134999474403246120) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1423205656265465914) (lf 138550008840256) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 125909316706469) (lf 107761266884616) (lf 125909316706469) (lf 125909316706469)) (node (lf 3547567) (lf 14764703786) (lf 3547567) (lf 3547567))) (node (node (lf 34636696870927) (lf 102263910039610) (lf 34636696870927) (lf 34636696870927)) (node (lf 1477220814650114056) (lf 1144052852273938528) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 9298240007367613317292) (lf 8781496932788888633356) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3408183) (lf 9445723872015111913552) (lf 3408183) (lf 3408183))) (node (node (lf 31338833158153) (lf 1117009268907638868) (lf 31338833158153) (lf 31338833158153)) (node (lf 14027448521) (lf 882803944261713956) (lf 14027448521) (lf 14027448521)) (node (lf 7852433461) (lf 8117504219226196017166) (lf 7852433461) (lf 7852433461)) (lf 3408231))) (node (node (node (lf 10134610055) (lf 11543863326) (lf 10134610055) (lf 10134610055)) (node (lf 1515699) (lf 139649520484382) (lf 1515699) (lf 1515699)) (node (lf 139103053766869) (lf 8781280757807751200776) (lf 139103053766869) (lf 139103053766869)) (node (lf 115457138711704186634747966) (lf 129752707727386) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 117110136283283) (lf 126456924831846) (lf 117110136283283) (lf 117110136283283)) (node (lf 8523358271) (lf 1135043457082949752) (lf 8523358271) (lf 8523358271)) (node (lf 13208400242012120989734) (lf 8191345235418162102280) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3293455) (lf 122058407919676) (lf 3293455) (lf 3293455))) (node (node (lf 1351717) (lf 1135014320964337722) (lf 1351717) (lf 1351717)) (node (lf 1679555) (lf 936823494652878856) (lf 1679555) (lf 1679555)) (node (lf 140203773255855) (lf 8781587004781436207116) (lf 140203773255855) (lf 140203773255855)) (node (lf 3547567) (lf 140753327095916) (lf 3547567) (lf 3547567))) (node (node (lf 130304812884133) (lf 1135024766928781398) (lf 130304812884133) (lf 130304812884133)) (node (lf 64327672045637) (lf 1112496872717058108) (lf 64327672045637) (lf 64327672045637)) (node (lf 2040055) (lf 84672327663636) (lf 2040055) (lf 2040055)) (lf 3482023)))) (node (node (node (node (lf 1106053) (lf 3539325) (lf 1106053) (lf 1106053)) (node (lf 130853629116558) (lf 1135032459752079460) (lf 130853629116558) (lf 130853629116558)) (node (lf 52232641470535) (lf 135804450734150) (lf 52232641470535) (lf 52232641470535)) (node (lf 16980599019) (lf 936830091722801172) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269899) (lf 138551552344094) (lf 1269899) (lf 1269899)) (node (lf 4362543129) (lf 131952670146600) (lf 4362543129) (lf 4362543129)) (node (lf 1144036915530088654) (lf 8191020976244990836744) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 70927023841377) (lf 1153011673150832676) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1261038683667218440) (lf 131953073414190) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1859779) (lf 9371846811632964010042) (lf 1859779) (lf 1859779)) (node (lf 16846266603) (lf 81373255860236) (lf 16846266603) (lf 16846266603)) (node (lf 3522847) (lf 129755526299716) (lf 3522847) (lf 3522847))) (node (node (lf 99517413499013) (lf 138547794247744) (lf 99517413499013) (lf 99517413499013)) (node (lf 15906611405) (lf 9395658764) (lf 15906611405) (lf 15906611405)) (node (lf 1007715) (lf 84671925010446) (lf 1007715) (lf 1007715)) (lf 3211601))) (node (node (node (lf 1089541) (lf 95666840125464) (lf 1089541) (lf 1089541)) (node (lf 1466515) (lf 1144050654123114616) (lf 1466515) (lf 1466515)) (node (lf 16644751560) (lf 1071971072536854608) (lf 16644751560) (lf 16644751560)) (node (lf 114852675792889672658288700) (lf 129752305074196) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 9597722761) (lf 954855489308098600) (lf 9597722761) (lf 9597722761)) (node (lf 138001528627387) (lf 98967589748788) (lf 138001528627387) (lf 138001528627387)) (node (lf 15504007331) (lf 882780298319052808) (lf 15504007331) (lf 15504007331)) (node (lf 141304291885304) (lf 120952453644330) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 14832607387) (lf 98965375418420) (lf 14832607387) (lf 14832607387)) (node (lf 56629748359175) (lf 1117002666804510792) (lf 56629748359175) (lf 56629748359175)) (node (lf 139104396091597) (lf 846753699786473484) (lf 139104396091597) (lf 139104396091597)) (node (lf 3178801) (lf 1071978764487606342) (lf 3178801) (lf 3178801))) (node (node (lf 11745435815) (lf 1144024265844047944) (lf 11745435815) (lf 11745435815)) (node (lf 16040730831) (lf 12013699092) (lf 16040730831) (lf 16040730831)) (node (lf 1859763) (lf 103363622961166) (lf 1859763) (lf 1859763)) (lf 3162463))) (node (node (node (lf 11074183301) (lf 126453166161944) (lf 11074183301) (lf 11074183301)) (node (lf 9002857885867424759956) (lf 1144024264971190296) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16846119067) (lf 17181335680) (lf 16846119067) (lf 16846119067)) (node (lf 139104664527037) (lf 999883785980395546) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10403111059) (lf 95669055479854) (lf 10403111059) (lf 10403111059)) (node (lf 12685107381) (lf 1117002670294368328) (lf 12685107381) (lf 12685107381)) (node (lf 134705543946405) (lf 990866690986786824) (lf 134705543946405) (lf 134705543946405)) (node (lf 3227913) (lf 1153043558988234794) (lf 3227913) (lf 3227913))) (node (node (lf 10551960965571011592206) (lf 954870335869190202) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 13490495625) (lf 1144052859924365436) (lf 13490495625) (lf 13490495625)) (node (lf 13503584176538450182222) (lf 107761535320076) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3522871) (lf 129756331606096) (lf 3522871) (lf 3522871))) (node (node (lf 101716168319113) (lf 1144030866671910996) (lf 101716168319113) (lf 101716168319113)) (node (lf 5839167571) (lf 1112510065246175268) (lf 5839167571) (lf 5839167571)) (node (lf 16712114357) (lf 9445669792535699652622) (lf 16712114357) (lf 16712114357)) (lf 3539303))) (node (node (node (lf 40134926082057) (lf 107214463729694) (lf 40134926082057) (lf 40134926082057)) (node (lf 2023609) (lf 783720904437121064) (lf 2023609) (lf 2023609)) (node (lf 53332690034719) (lf 639585916695986184) (lf 53332690034719) (lf 53332690034719)) (node (lf 141304358985967) (lf 882795691481841700) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1677910035) (lf 136352529481848) (lf 1677910035) (lf 1677910035)) (node (lf 4228243487) (lf 131953072799790) (lf 4228243487) (lf 4228243487)) (node (lf 135255434215590) (lf 130851011411976) (lf 135255434215590) (lf 135255434215590)) (node (lf 3227925) (lf 936856480001867844) (lf 3227925) (lf 3227925))) (node (node (lf 55528894308389) (lf 109964249595968) (lf 55528894308389) (lf 55528894308389)) (node (lf 1695939) (lf 12013600776) (lf 1695939) (lf 1695939)) (node (lf 9372026984762365821102) (lf 8781641047976964751372) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3260741)) (node (node (lf 129754989961380) (lf 125357412614240) (lf 129754989961380) (lf 129754989961380)) (node (lf 12544308438262509879316) (lf 107756837699635) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1693423836756623476) (lf 738671707447132180) (lf 1693423836756623476) (lf 1693423836756623476)) (lf 3506547)))) (node (node (node (node (lf 1597573) (lf 3506559) (lf 1597573) (lf 1597573)) (node (lf 4362461225) (lf 131956831969382) (lf 4362461225) (lf 4362461225)) (node (lf 14967038163) (lf 974918) (lf 14967038163) (lf 14967038163)) (node (lf 17114816731) (lf 1071938082557181972) (lf 17114816731) (lf 17114816731))) (node (node (lf 17985282058) (lf 107213927809064) (lf 17985282058) (lf 17985282058)) (node (lf 8120639513) (lf 9371846801737359360040) (lf 8120639513) (lf 8120639513)) (node (lf 70925010313297) (lf 9445399573259522048008) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023611969) (lf 9445669804630327558180) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 10404224882845061103626) (lf 1116999921649516590) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 11953868501719538221060) (lf 131954817695808) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1941613) (lf 693631313126834188) (lf 1941613) (lf 1941613)) (node (lf 3195173) (lf 999913472794427462) (lf 3195173) (lf 3195173))) (node (node (lf 8412526040113757855906) (lf 954873081494143048) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1695823) (lf 98415820718094) (lf 1695823) (lf 1695823)) (node (lf 111830139851395718072385586) (lf 6936714440123032567822) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3342673))) (node (node (node (lf 4630585349) (lf 107214866432024) (lf 4630585349) (lf 4630585349)) (node (lf 64325524299797) (lf 92361661333528) (lf 64325524299797) (lf 64325524299797)) (node (lf 6241869851) (lf 1153035865829670992) (lf 6241869851) (lf 6241869851)) (node (lf 141304224768221) (lf 7674584209669826576410) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 14026924169) (lf 92368305651752) (lf 14026924169) (lf 14026924169)) (node (lf 1126003273486450842) (lf 1144013272942362676) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 64328745918533) (lf 9127149576) (lf 64328745918533) (lf 64328745918533)) (node (lf 3162371) (lf 130849266253866) (lf 3162371) (lf 3162371))) (node (node (lf 1548429) (lf 1035935128759353396) (lf 1548429) (lf 1548429)) (node (lf 98531217785703672605851654) (lf 1144046260170244168) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139104127590573) (lf 990868890009813004) (lf 139104127590573) (lf 139104127590573)) (node (lf 3326257) (lf 17180917830) (lf 3326257) (lf 3326257))) (node (node (lf 11745419399) (lf 963886881576763476) (lf 11745419399) (lf 11745419399)) (node (lf 16040714383) (lf 84665818234906) (lf 16040714383) (lf 16040714383)) (node (lf 8121131109) (lf 107761669537806) (lf 8121131109) (lf 8121131109)) (lf 3490145))) (node (node (node (lf 1006706695) (lf 16107724824) (lf 1006706695) (lf 1006706695)) (node (lf 466983) (lf 900812289282998302) (lf 466983) (lf 466983)) (node (lf 68725987057755) (lf 630578717441228808) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872513900345131196) (lf 1153006175592693786) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1220629) (lf 107214867365946) (lf 1220629) (lf 1220629)) (node (lf 12685058221) (lf 1144031964640034902) (lf 12685058221) (lf 12685058221)) (node (lf 1099004218327990436) (lf 1071931485487415304) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3244301) (lf 882808885755805756) (lf 3244301) (lf 3244301))) (node (node (lf 1335331) (lf 107214866743354) (lf 1335331) (lf 1335331)) (node (lf 745551) (lf 806229004821676040) (lf 745551) (lf 745551)) (node (lf 140203907735787) (lf 9395814412) (lf 140203907735787) (lf 140203907735787)) (node (lf 3178813) (lf 9445795929609149972560) (lf 3178813) (lf 3178813))) (node (node (lf 101166412513416) (lf 1026938375871692886) (lf 101166412513416) (lf 101166412513416)) (node (lf 14295916691) (lf 103358119960618) (lf 14295916691) (lf 14295916691)) (node (lf 16443547861) (lf 122055320911886) (lf 16443547861) (lf 16443547861)) (lf 3244397))) (node (node (node (lf 9740205152083657170950) (lf 116557561364510) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1564839) (lf 900814494748966952) (lf 1564839) (lf 1564839)) (node (lf 69825364451415) (lf 78074452492296) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304358887615) (lf 7231970443788607258660) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 5838659603) (lf 810743599766863918) (lf 5838659603) (lf 5838659603)) (node (lf 17114325167) (lf 837768493180338228) (lf 17114325167) (lf 17114325167)) (node (lf 7449976939) (lf 5682236762817187397644) (lf 7449976939) (lf 7449976939)) (node (lf 3424537) (lf 1071964470836248644) (lf 3424537) (lf 3424537))) (node (node (lf 10773348927598900822020) (lf 117660831105088) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1794243) (lf 806229005090111500) (lf 1794243) (lf 1794243)) (node (lf 132507192107217) (lf 130851279847436) (lf 132507192107217) (lf 132507192107217)) (lf 3211591)) (node (node (lf 1062952877763625100) (lf 16106913859) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14295916693) (lf 999906881429028932) (lf 14295916693) (lf 14295916693)) (node (lf 17249018101) (lf 81368558419988) (lf 17249018101) (lf 17249018101)) (lf 3408249))))))
set_option maxRecDepth 524288 in
private def p33228 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x212c4fc86a5022e288c37d86150da20b04346874d12c6159c1748915035a09b2425c56109f120de19a8cda905f25d44d186a50d3e26c44d589b70c2a1a342b3821f12091d0e4208fe7109e1a7c41b470390261d0a271c6210d1d0876368874d04d908662f782190c0a09c420e821d0856138a10ec5ef0432181410e8271083a008400c80890e0617bc30282a300520064079884b126e2704427882f1345212e2f786050546212c429883901f221d2429c019005217bc30282a301e6214c4bc884112ea20be072882e90a7006401485ef0c0a0a8c079885701f2214c43f48578d3e09c42f7883790b6219c30a868d0ace087c41b47cd90361f32429c0f901ca20bc43d484b80520064079838506ea3f9c23980f9107a211c07288950d4a118c42b8974908f27443528978907b251c3528928843310741c28375004200642e885d50bae08644988935128e10ac044892d126e11cc41c807708c633c210cc02b0bae00642e981a30baa174420e838506ea00a4010884b0856022423980f3043220f442389c5133e05dc03b8cb0907b20f40bb8853142e269c072846310af01dc64a483d90ae20f4431485781ca37ec644846300ee26c2425c02b0bae00642e981a30baa174420e838506ea26f44ee89ed02ee2764239883d88c63a8210ec5ef083a09c410e87038852138e4be89d90d4a1a7c4f289ed13e218543468567043e242a10ec41d09c609c42f7821d12f22704352869f139627444ea86150d1a159c10f890689c70a8c145827104de17bc04b8839125224d4215892d126e01dc352869f1282251c4a581170c2a1bec160868d0da224942b385610e9a08ac17488ff127a06b42f5826c843b00a400c82a301e608742f5885701ca2ee210ec27304e2107404a888d0e0625f445584e3035a242c10e856313c91c0e20e883d10ae03940148019054603cc010842b0112212c20e888d04e617bc38188af8b5e13da453c6a50d3e1b3430d8a3a911b20f40148019054603cc453888c8e0709c413780970582107441e885701ca173c1458273012a22bc366895d09c627f40d6890f0ac60872366c2290d3e25c408982c50e06090c3668748915f09c41378097058217bc20e868d0ac215b44b38917035a138a42bc2710bde210442b886b909e3f9c34f885b10ce18542b0868c907b00a400c82a301e609c41378097035e21ac271883d115709c4137809712b20b04310861b13e21a644f6488d8042006442b89e1111a03942158089135201dc7f948a78052006415180f30042229c42b89e101ca10ac044882f1351229e0148019054603cc138826f012e06bc43584e3115620f6453883d1fce186c16048a781ca229a455c27104de0e141be809712b20b04310848c914f09c41378097004200642158089105e268c4a9869f058218844db486b804200644be884108560394044884b92ea20be03b8c9889c7173c114860105160dd4016801905d20b14136874d0da21d04121824101ca05bc0bb884b1066214c215832b1fce14fc271441d812e232c2f788c7117e22bc467869f0ba2234c302861504de09c414582a30d1e1a34160882f114e11d42b38561115608a445088c505d217ac0da841d117610a445b886b01ca03e4459c1130eab09b47d086fa883b17ac07d826d0eaa1b343d58f85083a22dc19a842d11653fee1eb87a78f4e3e127fcc1c10ac613e27fbc6ff10061daa7fac5d10c093fce04b809518e6325c0a88c8684330dd400c802d065a213c4e089f5126e268c18d817704313fc61a38b6a9fdf1b343814fed94060e141be8993146e1a942f88fec9f0308cc7c04fed94661854247868a9fd708cc2f886210b710956118825484b308c412c4fe98852123a467c8cf115e1a9445f4fe7909e218c35288409fcb183c159c22b05653e063108f809fc71a945194fe18f9a206c37d4fdf8a0a14927eec81b0f4932b630a868c843301dc6564217842e09fc10c46f98fd61be2129c23104a5199e33385a30cc53f6e119861b057d3f662d784da857308cc15c4fd78bb619927eac5f3037a12dc27a44dd89ba16942714fd3965e2d4c34c8b549fa3177c26c47df8fbe1dd63fd87749f9f17b420e4f7b80aa3dea7e6c8030ea128de51b8a030d3e264a0f0c1b909f107760ee827303c13f2e021809d1f93088c7e3c6dd101a1ce20f3c09103cd3f16405872c8d8b027436f86c50eea0c827e1c6e11f831fac3d84fbf861e130402583208d931b243994fbd8a260e22391c7b90e453eee1f8846a9f73113c2dc4fb78afe144c2a4472f901a1cba7dac20b01591c767cb871c9f6702b47c8cf910e5d3ec622983889f17010c7c5809d811602727d7c04b039a0d247d6c06100f93eae285820503cd02b604680ac9f53106c3d3c59f0f4e3e9e40987f28efb202c3be4fa58a0a148a7d1c26d0e823e8640d874c9f1f00cc00e8f8e9f3f1cb440586da9f3b019c0564f9b812202b41b081e69f331b6c7cbc80b0dcd3e5640587069f271c247c8c80d0dd13e3e1c5832c9f1b1f8c3dc86e29f1705f47c4c6df0e431fec390426984c209a41854f8788c6171c31b47bf8f821efa7c2c3d708353e0e2f981b905113e0617e82c09eff0bf431082bc9efb0efc05a4f7b872a0cb227dc1c109f53de625584c69eef028c0ff4f75895613aa7b9c183032200d22fbc5e70bed2946146829714a1) (ReplayFast.packedGroup 6 0x27061b0899a937b0dc41b689b78bea17c424649b1807201f243dc62b13451c364c48d6282471fac38640fd8246049407e887b02b9193602880888c83190432685b89357084c2bd499b933602724d4c3a31e65269e31889a38a4a3e3404f47b392c61eca4cfc237046a00d24cdcf8d0a49265e3f587b108d5264e35e85670d6d262633e8492930b180c219497d8f721cf247fc04511fd25e602c839108220caa4bac1af1ee925c602080a112db3e3429149638f721f8a24ac05b065d124624a8379092125761bd8383091d25662b2855f0711138e2f882fd09c51a3e2f8868e92a701441ab832e923b0a940ef46e78dce202c3694847923a211c7f18a028f271e4c1b5494b8ee61e5a4a3c045128302741e3893d8dca1d943cf46d78ff61b5a49bc525126b1ba4498c80d0fb916ae34985aa925b10dc21886b11253175445b42b584560ad2492c81b103124764238992922f11040a88120922b032c090490f91ea0272485c6e90ee720343b94907824224167ca86da91ff026c18f88f58dca1d943bd48d38f021fec375476d8eda1dbc40b474590061d12467c0e504851d6640d87588bfb179c2fe48cb836e084c13881da918f06e427b48c581ca385242dc84f0485214e2f78ff4905f08a42e188528b5720bc42d85aa917f0fec2dc482f83fa222441785aa91771764298865c90a7179c14988528b5707f42d588898bde0a947fa474b85fe15d22d5c5ab0c0b27f451586a7131916ae0fe85ab0e961814433c27f04e2077a41ec09310cd181630286150be21a340fe85ab0e9610e441e88888e97021c21c46058e9628da2d5c5db08e2198433385ab0c2a18143a588ba8c0b18140fe48bb945614e447a48b78bde18161528604915f17bc302488d82b221ee1368fcd0e291d2e446887a8cc70bf433146cf8d9e1d2a121c22904851a2e2f886150d1522ae40987a090eb17cc43a488580ee20da393c7ef0e4d198e04b82198466188416041fd843207f4442884711d222ac30a89fd0a72216c33148ab911a282a442c2190d4e1a6c0fe884711c226344cd85390c2a0b8c331487b93361a9c505486b8ed6200640188009083025444241fd843221ec1ba838508e6216c04981fd10d623a20fec09300560064353884111c217742ec8655034607f242dc2e310b5229e08b88959fde201a12dc23104b521ee10c8405028621ea446c69b0d3a2602444c3d30b1922162b3821690ff185432f487b81262104474884710d7219c4fe48638e4e1fbc402484190c62102433c53903f5218e34d86a7133623844c686150a72197a42dc8e10d4e23a2429c5fb0482213e38187fe908f210450386a31301210635086a7132d20f61ba802d003214c42bf833106b520be17188f48fe3177433046ff8d9e1db220ecff7022d0df640186fe8433086420e8a03145620bc4f48993146e1a9451986150fe20bfc1be47f18bea1fc4346482f843228ac10c882f083920e606f8112905f10544c98a371fda1fc62b3837d843e247210cc41d004200642f7821906fa12a43f8842d0baa24b441c80890c0a24dc03b8273106e24a449e869f09f225042b0894a8fe312a41be8219126e1fc42e98929107a1a7c4a0894b0a62185443147f1895224dc20a802d00520e141f385ef070e00ac3f8860504de09c4494883d0d3e25044a586150b721a342b084b88fe3174441e47d38f521e963f787d28e9b118c78747438bde174c43a82730c0912a62f785d7054618121bec02b047200642f7837d0c0a174c0d185d50ba216ec20e8219003208e401484a9138227d40bb80f31fce03946fe44a989520a3c3528847142e05dc7f3822901f60394122884b022513d640986fc89530dd41c28473003208e40148979130226144cb817708c603cc7f380e51bf50df620e828f047208642f685ef0052006413886010e8610b407984a912f2260442080e501f60df44cd84f50c2a1a3c23a8f850da31e9436886fb022513d64bc8981070a0dd4239899708c638ba1bec415070a0df43348479091a38d2254c415005a00a41c283e7003208e4079827104de17b442780fb09ea27041eb85cf01ca12a42d7874d12ba186c7f58a070d32282a3a6c5cf051e08a42f68097012a0b141218d8b1bde1d0436887a51f0a054444244a9851e08a404b82c10b72257425482c50486381c6f7874105621b3636887f10b3d13d607d827304e209bc14785ed082a025c34f874d115e0b0436689cb13aa158427a46cd81f617b42e780e502261b3437d868f0da211d43d28f848e9b1a7c0168029070a0f9c147882f0b5e214c2e780e50e9a3fac4534853908e18544ea474d8d4a0a3c11485cf01ca044c36686fb0c2a1b44511896d0e9a06bc429482f86fa1a7c1c2828f012e0b04247868f105d213e0168029070a0f9c1c3802b1fce213c435869f10b6219c30a85b9097214c4431c65d10af050c32f485385d209b2425c7030df920be4ea85cf01ca1b3227ac27304e21a342d784f48e8709cc1388239043217b420a85ef083a00ac010801901121d0c07d882f00ee20dc425898910ea068c4298984909701dc1be8273070a215c425848d10c621d44fc869f144d21d625884f690c708e401580190346025c04a8c7f195233cc658815102ee222242bc2390056006450e84f70962068c508885382ee32c2425c27304e209bc1478229012e)) (q (ReplayFast.packedGroup 6 0xd8c1ae844713c226dc4ee8c331ada00e404f86e30dca1ee43b2873d0ec61dec11282270402071c0e680b51d36005c01289d50c4e1bd47848349064212ec69449dd874202541cf8361184a1d864ec85250fba1f8440687eb0e721d8411282270402071c0e680b513ba34aa612c061074202541cf836306ba189c3158d71187e00e404f86f50dc61b7478687b9101a0d2439e86d50d8a01f41128faf0976071c1008e9f184a02d207ec0bd01520e8474a809506c60d8407e8c3d18ca338c4d38ce8987b02a404a8e95074202f407e83051eae02a41d089d91ad50c161d083050c623d5a182c3a11e9103f618383a907420e7c07e8ce513c233b207ec3a907420d8c07e8d691ea6276404f82c70db6202c38383050262398a182c3a107520d8c1af8125019604f471240fd80c20c0c1828307075a0ea41d0839f06c60d7c22389e1136e3d7c6b88c41187a30fc4ec8039013e189c16386db0dba1bd4405880d1e1a1c1c36a834900fa072407e81311cd13a561b083a107563d746b7839f017a33ac01c809d0dc61ee43f1852309761b6c40587070e7a27641b189a71e9a025474a8225044e08040e381cd016a309474e4fa187b616e274ac3ab07420d8c1af82c71d2a0494065813d1c553a560988e668fe71fcc2cf4e5b994a0aac65d4c239cc20aac76149f9804a06824f2c46713471ebc3cb470d8fba20343cb40a981523b9237ac3910e19020640686f480ff0204000807e81533cec4d189f90152308c79983b11b8d1c361898473081e10044f240a98282308c4d186270e1a0e34223847307d23e846e48d6106c6027c36d880b0e0e1b8c3dc873d027a04c470e8e5b0082032c48a8e9501513e86223862b1e7e0e7c4c48f3d0766371a74ac2c705963a54773c0e91d7b1fec37b4e9586c60d7c36f870b013e347c06581249caf1c1c40587709c3306dc10a4c2381821c3215dc23305751c364d1870d1e7627e63188f2a8e1b050438649e5871226a628d85190b711c364d1836306c21c344d48f2b134e3cea4d4cd610c62356a386c9a313521c347908363074635744f2844d1cae027c36d880b0e0e27e409e8e1893f30d8c1af80cb13f204924f2c62706c60d7c239813d02620fa404f8e1913ca395a386c62706c60d7c2238473027a04c41f4870d1ab2385c74a8e528e1b111c1cf83a7074a1c346e48dcb0c56308a386c3a506c60d7c386862b1ac2387472d8e95813e279602080cb0db61b7c40587fb0e0e1bdc515470d873e02f4223847506c60d7c38689e5013e00e436d86df10161fec38386f71d7a27847108e951cbd3af61b1835f1c3e397474ac0cb1457049416480e8935326a479083a5074e0e441ba839f06ba28ac6e48d611e823bf405e804513c2337404e8f43069a1b8c37283070f721d9439e877b044a089c1908201038e073425d80b51d26309600b80251a5128ae1d283a706e2268c1cf862b1456372c611c9891b9928ae4d1862b074a0dc41cf80bd14561c363868d6494570e7c1d28475134618ac4f2837506c60d8404f86e30f721f8c39e85230976308c11282270402071c0e680b5002e00946948a2b13c23a5a611c363013e1b7440686d50db6202c383839f134618ac23a8375060a0b1c1818c25016a017461189e11e7d34a60fd81a0984700e41d283911dfe308c1a681c900f930961b1809f0db6202c38386e30f721ccc39e8475073e0d84100822303d2072461189e11d81308e1d283a706c60d7c6118c2501fa04c472e4b23862601441ab832c9477068c1248288935326a47904a1d8f423c941d78f1e8f430e941d18f3689eb13d43d049a393463b924e8c44713c221fc24949a3934603144e84a0b99b6073474849d193a23c82054c0a90449281e344849293e30f4c03b8b22939719f42bb49a393a2268c06389ca93db160433e89e11a521ae24e5c9d11416268c51d83b1140e0ecc4f689cb101a1ce41cf81fb143a089418389f10b0219f44f08aeb1a53124c35d8619199317443324a3b9b92340c4ec8c7a946f186c15d4a33862e16e2515ccdf039a3a52513cdc704063aea511cdc104063ad250ec36306c2287429287e30f721b8c04f8d03040634ea50ecdc904063af250bc49b08d1284612480f2941702e4505491586c60d7c48a4a0b93a2030405e8f231ab2276466a49f193e23382503cf351aba276466c49ed93da337a4d1c36306c23c8c4d18d5894071fac3b049fd8eca1b924fcc2ab1d7127d639c82248e5b1cb440587368f5f20343d749d1874e371c4e88ee7017a33244ec80b91a9527461d289d107460e7c1b18361017a27d466e89e519ae269c05c8c6293eb02e479d89d91abd27c67a189d91ac927b67a089d91ac527a6223849293cb336466f8ce113c3111c4c449d1874e27444f08db5060e0e9c34981411b86199c24f8b2a93c302e44e8c36113a214943f187b90dc60e9c1b189e1013e340a4f0c36113a214943f187b90dc60d8c4f080bd013e318a4f0c09506c2274429287e10fd61d843ee880d0e720e7c4ec8d4b060e089c11281c7039a080469480b513bb005c01289d493b300e44e049d1874e3724773830701720254773839f1ac227444068739044a089c10081c7016a005c012806919ba00e40e6809d1d261b8c3dc876313ab0b4c11c81fb0339274605e89cb8dba1f741b0852519ba35844e2c0390139) (ReplayFast.packedGroup 6 0x3d4a806c6290a5125d625e8974a017177c27050098a4211aa803ce57188140160b081e69f630eec7d8500386ae0caa800c6290a493ffe1018fff0dd202b27ffc72f011a141410187510026079a7d9c50502c21b2c3c94f7f9efe0c824c4c2031f6626227fec349063d3fe60f387350f253fde02f8fb49feb1f1c3e74ff3841a079a7f6c6db013d3f9e2bd849109ca3f8e20a83429f9b010404e4fab80b20cc27c2c4cf09ae16e27bac4530ff134ae0a9875698830fc4191459f8dfe167a61ec43f146f032c0924411872201642088330940f110405049ed80be02aa4f0c05f0159274604e800101592626282820303d125d60b3826c92e3188417e82ba922f082c7ce400982a21fcc00480aa91ff13fc105855a9047017c36d8f970159206e056800b03cd06c60b38788835706c40d5822290270eec4e84811811623fa406c08b12e11b1602286c481430104050480b87423102401c3a118791fee1878d2a8e7b0efc39e47f9877626223fbc3bf13111fd61dd8a068fe7023c48b47ef8bd625d20f2c09103c907ae04881ea8fcf17ac7ba44ed8bd613b2277c5eb09dd13ae2f584ea863f0c3c18f41e9812207a23ecc0911f550c8e187832286430c3c190441b8bda106a3e0c5ed1f0917e62f385f88bf7179c2fd46718bd219c2339c5e90ce519b62f4866c8ceb17a433a466f8bd219ba1a1c3110685049e0478126823f023c08f4125811e049219dc31106750d061888340867f0c4419f4121811e0482057c08d015d09061148240848b08a412240b1811a02c2055c08d01550cf6188833c813f022c04f47a1846628da3b7c9ed07421e823b2c3bb13c11b063b786c08e571dbc39547178ede1c5a382c76f0e091c6640187188d971d9436547358eca1cd2388c7650e211bc63b286f08ea320343a84015901a005238fc80d0e3d033e3e080ce8f571f043d547a38f821e8a3c2c7c10f09059e3f781668f931fbc3e447c790261fca3dcc81310211ede40987c68eb7204c3ad471390361c4a3c8c7b910451d8e3dc87628d871fec36147818ff61e0238dc80b0e351afe40586be8f1f202c3f3478d90161eda2cfc7f90b3d1e2e3fb859e8f131fd42cf45118fb214421b5c78f06d51d4e3c6836a8ea31e2c1b5474f8f220daa38dc78906d509b63a9826c8e331d4413646f38e9e09b20b3c71902cd1b0638d8166819f1bcc06740158d820052365c6cb00291b1e36380148d871b0c00a46bf8d7e00527cec3ad011a3e727e3c0510659254e1898952918f17cc4634cad8be232b224ac31309293e9e2f98ff883c317cc0f04129812e04a27bec0951ef902d604a80b494a30a6452842c184660b0215fc233057d1a462f886908d1b17c434643e7862a0f9a195c3130655037611b80dc84af08c412b44f78be613da27dc5f309f513ce2f984f289f317cc27c44b9862e12e2194c31306510cc61898330865f0c4c197432d86260cb20b6c23502d910962fa8424881f0c4c2074979862625e27bdc6b3111107f634981fc920f0c4c7bd40a18116032c48380a09eff1dcc36a440f80b60e4420784d7066127c622589f08fdb1ee43f64f5587223d4e189840306613a6e045850512e133261de8cc89d2b01441c8831308060d5c1954ddd80ae0682695c04509821b12694c06b1a5131060458c409a5301b41444d0989fe156a680c4bb0a5133fe1dd8cc9888e123a62cc7df0a45026e1a3804501360f22620c03918811b663b286d89883026c61e4c3f882a10c204dc7970dba026a61ec34b07913096777849d1dd5308e2ec865e94ab0c4c1c8840300b60caa515c63108d1287603089b0834f09b42cf8fa70e9d067e0d3801d033d27c622485b893db28741d483ab1ea92776364870e8eaf09b43b7875691b31ae466486ba8e13203438447eb805e03ca1b1c31307160caa054c8d906c602a41d68db68fc71b5436ec80d0db91f760c981dc8f630c541c447078626016c1964363815223641b183a9075a377a37bc2331efd1bd64c1899d0d3626521b1c0fd018a0d8a372c7b10fd61dda1b1c0a9075a23646f080fd01520eb41d588d91bc60eb44ee80c706c60d8437286670dea14943ee87e3101a1ee439c86e3013e342462c830714aa2cc44f882268dcb0d8c1b0835f071a111c09e81310dee342467f8cfd0c56032c29287db10161c1c37281248def0d8c1b0835f013e1b8c36d86df0f72202c3fd87e30e0e1bdc29286270c5611cc6ce8d8f07d2032c0208a2a93bb0e7c4f648199032206c3dd84a493b3187c34749d58c62149246cc0c101f921ee71b83f11e2d1f467e382248ec3199c39fc1fb15d51cf633f82110aed1cce44f88e3043e236215ec23305791bd631586311bb91b961558d0081fb02a41d08eeb015203f41d083ad1ba103f605c80fc86bb200c3e843058eca1cfa07ec0bd01520e8474a83a906c60d8407e8c6519ca33a418289a719c50c161cf80bd06c60d844f0887b19d903f607e80a907420ea41ae83051e8e35a47a9863113b10c1605480fd06ba0e8404a839f06c61b946b6809f0dc61ee439e8763044a089c10081c7039a02d474d8017004a0c144ea46e5815203f41ae83a11d2a02541cf83610ec20e841cf836306c20d7c31586311ace3d3c04f89890dc61b6c22987b91016398461187330e0e0494761800f03d50d761d083a91ea20e8474a8095073e))) (q (q (ReplayFast.packedGroup 6 0x2ade55b8adb0b922ae255bc5cf0b8e2af255acab5159e2af41628ac4956b2ad456082c9156d2ad616382cb1569476e6188347184147666e381511cb1475e1a6803f00f547561d380aca3a72ddc1a68c02a3a31e541e440099f2a3e5c1d88008a39f1b748e6c7970791472e2be9134a03742448cc86e90006406a8e4c05f00ce318a8e3c1050069471609186e10139470e1c18379238317cc2f8857aa35f348c8d780cb1a2d46fe49287ba8163019c1d680b0a37b0e9c1e451bb92960f228dcc049063d46de1e4804922c146d61c183710afa151286ac5c321a946ce3678816a36339446df8d571e26425470a51af9a46341c8cc8d78a35b01148d5c90f063d46a61d083c8a34f0e0c1bc91a58be617c42b851a3807a468602f807ca33f1ce48cec6dd1f991b1618786c4a337032c8ccd091232f3e4c3f951959a5202228c9c3b70b020f528c7c3e9231d464627f83a50e35463e1e68523068a12ec197518d8dba457a8c5cfcd23133f0c23351878ee6414a8c2c631230710fc2345181868e3a428bfc43d07461d4286ec09121b945f687d83caa2f70e84748517980ce0cfa8bbc067067945d6229848ea2e730f407482c908d545c6318846aa02310fc808516f8dca11aa8b6c93d079545ae39781e4a2d314140f55167808a43ea8b2d04d0f2d458e030833ca2c3252c18f515f808a02728aec30f008a0fc404e86db0dbe1b8438d87751f824024191515b848a212c08a5159835e074a8abc4a90339153e2df85f68a8f151c1b9854e89f7158c27d5155822e129438287c28b2703ec14881130df61bf47ee87030836164c12141bb806a267c0dd8288a2a703e408b46178c2e18641c45151802e00940d2514f840a07a28a6c347078d452e1898391071145262e185fa856b184c15a51478c1219ba8a2c5c7052e0b2c46751438d320bbc185514185da0c2a89fc0f9227b0394089513b85da21ae35182990bf221ac185513986c21e641e45137874e0f2488580aca26b144c2a551338c2a1a3a898c38f07a9285e21e8a16a1e302340a8844121e202aa897c447225b0eec1c4512b80860272894c3c906c2148a893c499078944968808802a2471c6c890c7db0a49447e0b181b503cd44767fa87eea2371c9c3a3511982263f843f751178706152288ac3fb080a422a80ac3bb2029404e80986d2a22710fc23351119f821192825c08b02c2412a200c4010b71443e0b08014a21b404c3ca510b8de21e7a7d9c0cb087e3eca884c6d90f3d441e33e8490a20b193c2395103a05615220bec16102f944063c08798a1ff0ef424750fd8072148c7c6809ca1f724f404e50f9887e1d4287bcf970e6d43d600590d6a1e70eb44c450f18de21e4a485c90b0641437e2f090dea1df075c0ea8f7301a20a22818d03102493dfe1a4803f1efd43b610080b4857b186c15e50eb8976241a83dc3ab20f5408e81183209f5f008c0794f7f9f5e13047bf50e9896216e2873c451089e432a872c04b09820c8a871c5050e35438603383ad0155437e0cc8254a1bb14143a850db841602ba86cc20321af14140f34fb587663ed286ac2930bf1434e1428214a1a3188417e868ca0a7012482950cf8f7218d2866c45708aa432e26584d10b71432617b81b509ce069a863c5590fda1bba862c4ff0a4542ee028831307263f1c19584cb205642ec81450c38bb2136a860c3af0e3542fe1f385b8a17b0c6c4c350bb88ae0e2285cc21f150542de2238472a16b063401a50b380de01c414450b1888611141fb90af8f461e2a856d08b071142ae1c99002a15301641c9840b0655429e7c28fc6a14b00940d150a3809a022248ac9150155428620f83e6a11b42340554fb18a26025c7d8509f80be01ea84ec1b705f6086a84dc49b08c93e6e10181611f35426615782b1034d425e0b0817901c21b0a47ac8f5188142560a880a0a12742347ce509187620544057508f91ea0c82846d01b0dd1422e28b85150b7142262a583890c4e10ec235425b8bc2096a843c0cb0fe542160ce81a109a6095a841c33f040213942ba4ff38a1605847f9508181aa16e283fc08b0a1627144fe8792a0fb27c42dc8517071141ee2858750a0f30c4c1c98388a0eb0e4c83a50618762418283bc02f034141d626a8706a0e707348338a1c9bbb377412b48d3867e234c7ce5071839a41be4e287e3136141b622a85b88f63195432189f10f6216e2835c2fb0f4141a67d790678fc62712408c3f11021419637490638dba2712830c1510155417e7cb903ca0bb016c26a8f54a0b70fc407350598c9e151240dc6e30db61b247cb881aa0af010c0b0809d20ab3e7c3ec505387e20c7a828d03d209f1ba4826c6dd013d412e35f9046a093189c2a250478db60272822c05b09aa0cc2821c3450659410635e86bb0c2a1a4281fc2fd0c421a423c4c4c70f921e2281ec2031f3940ee4f0836103cd40e61b6837b0a9140de3d2826ca06b102c19850338c4e11aa7fbc3b31fed40c6091836aa05f0c3c03083490d961dec18f502d877a124a815c5170a2a40a61fe84090b71409e21f8124a04b27f404e50238efa1dc2810c77d067d407e1c984d10a9a176c198500380a2102c801501d8efe406e36e809ca033176c33050178a9a11c41985007a00e404280ac67d0919404e7cb80aaa023032c090500f81ca01e27a9c0b11f22079a1ccc0550732) (ReplayFast.packedGroup 6 0x1afc5de81e500ba4bf61008f7c9f3f08ac11680451f3e027297dc3710706153297cc79724811e7e39a879ea5ef007c019819ca5eb0db41bd854ca5e7178412a42c1825e0b02978c5a30b5e137a5decc491dce2ef296dc045068e4b6c8d452efa5761e52976c32125d7252c89352e997ce2e8a94cc6992531456e148915aa097010c82550f1876243c2817c03f205d401e024900693a30e9c4e8529d8d464a7284ac441212944fe148913ea27716f489d50f380ce43ca83dc09120f5269e04589a6a2ef0eb48bb484f8526213a928c43f24a100460098010a5cf012404e52e58b7e17ea408c30f1021033e11780ce8d8308b43604167845a059a620c0491881492e026924aa52f0a4c94b524d809e4932949c2ef252545e61d69178a50b0bd494251498526452215ac2f50569428622790a098b3316419052e3877a0bfc05a521b80aa486a903c395240d4b862e988b6a5a70dec2a54be7a5a62f9a96fd2db07914b7635f86d300f937766ee819ea5b3142c96c4f9f9f3e07aa96dc94b0641494e371850b24a54b66115822d03d54b4e02292d31f3e0272813c5e109b124168af8905045e08ac813474b8e9615c296bc22f045201040744ee7808a08bc1148fcd07e23b9a47ac04511ea3f3296ac49f07954b4e115822d04060792773cee70dbd4b461d3830f011a08bc116805f069a00fc1e486cb0f3d4b3e2c1854aa59b08b4114804302f1475e03091d6a5970e841a59224a59310f48c552c7876a489a7f1c4e51fc6123a1e2c797078946661059198a58b1e547cb87970e5e080c87ad0f5248d1cc6390873080ff1f8c03f51278746449a366c6cd101e18da519c31514654b0e0f8854ca5830d7c1e3522fa45e200a95fc03d039a3f2295ec71d02f94aee188843d07521c6a95cc4bb065140d602c90348f37119c1d18fc10f3541161c99044a56f073402f803d256b3e6c03e52b3a0a6044a8bbc34922ed4ac602a840324353e6e3698f970daa1cbc7cd506b887a4302807d00f03010b6e16d906a8af30eec27945738af20dec2b9484fa52e213c86a5031811e0aac28590308adf10842474327864e13641cb84128ad315a42b78388a533182494c9142a55f183c31b52ad88f60462955c5bf25530a742fc51e1853e4782953c76b100217f2952c2990bf94a8e2038256883b03e414b841d22814a862e482410e061da4185529f8e461b1a94ec2990b7a0b1c307929b86164a663b68634a52f170c12052958bba0952949c69925231824338528f85f60b02946c2fb0aed3ece0238fb2a5173f147ca81e903ca0da40078124a4af17e431b87b90ffd3e261d9925682ff3e240bf52898c864912435c5bd10d54a1e32086b6a50b184c33850678072017c833807ca5070a842f0819504b14a068b291a8a4ef49dc090527f80c6019438c503b8db63e5c37186c9207549f61518256a4f70a8c2eb8254a1070eb48415279855602741688a0394061b8293bc35f015549d63868524a4e71b5c03c47f38d02124a058c1510fe63e4c05849dd887e0aac92889dd229d49c69148794a4df0c1c31686a8a4db013c12381d7033949ae1118295044949a60b087d88cb319642dc5267888e0ed42495265839a089a066c0cd01f20482931cff7041643da8e8d2471f2e47428f3c3b123cd4986101924721ef43dc111525f8b7226a418b912ea4bb080c111525b870215ea167c307059d453e285914e9f9301841a58fc91005425e0489096a4af495c05649a3934611a2904c9e1035a017c055803900f603e417b9208a4b30e0401a5013a02601ea590c69f164127e600b89f8a4af1bbc3f6855aa4ab0eac91244b1896213ca8cec3a700be0f247e4d10900f91c3e10583679f92027a167c62d059d0d968ce86e880230d94008836724a20aac38792538d9207aa928c2ab0249493e1508252a49b07540b4819ca497034407952499f86027a923c2030159491626984cd0b71490e8b68fcca48312641d183caa22f0dc488b523f80a20cba91ec631247713fc4cd523984560bcc3ab5237835e13b2339c2f90ce513b625584eca46b0e941e55229875a48a2383c38b0e0d142627f85090f1148ce2898397225e27641c45231903a19c2841c0671f2e1df484180aca2d306840cf816b049e16e21b5c08f0a0a0aac1b5874f02461b24092800f22d148be3868522a45b00fc1a6831ea457011418f4ff58956140c7fa87e6a4531df48bb8415091d447e88f87e6a44f0e341ea522580c20cfa911c31f0dca1192812c4690f6b40943da52218ca2151a8c4d189013d487e2239105872e441289ec2912279046608187c0822304641308110a43b1824336521b872a0caa90cc041242f027449ec93d2351485614281dea427002436d5211876a1092560c2ab1581483e7ab920d868e3cea905c34d00be0e9c36d86df1f2e1b5c05680ab00fa475c07c82f7035a482614d88b2a40f0154198520580c20d2403d5203805e007407947eb80ae1fac0d25201868a1b128ffc0a303f547f61eb83f6a3f7446c122479b8f360f1a8fcc34d078d47de00b90a4a3eb0e941e451f387220cc2880d101079147c602b80f323df00bc0d151ed882a47ae1d69176a3d30e9c1e351e782a227b28f2c3910651478e32d865909b147862e085f8a3bf05a41bf8385009e01b401a51dd9f0a471602d83309573032c02091c50249)) (q (ReplayFast.packedGroup 6 0x17ac2ab459f871a42da284c3a5237501fe0e6807f225507a6155928a836306dc48e40f787e210f48b840e385d2069a067ce931e424d7428480452696027436f86d70db63a4c0f4808b061e0d247bf8061185e1b148d6807b03a2072425f84bd019e037c07183ab01ee3a72071c77d244a458c1eb80fb02261bec37e87cd1fba22ac27587c126560fda067d34b0a124d741a486c5097a12fc022809d0dbe1b5c61781c903a246b47bf86db1d2607a418780e3013a1b7c36b806100f61b6c3be86e30d921fb44be8963011613fc1d593290a4a4954319846107b218342f580fb0b3e06c498886bf176242c4067878a836308b40d840e38a120d248d6804500c201ec617877d1f2a3a4c715881107da038c0858f4d186a30e476581311cce426488e8124a23306cc0b341e983d214249a580bd1d264d4a0f4d35d03d215447498f2101ef1424022809d0dbe1b5c36d877d00ae037c04c808b061e0d240308c2f0d8a46b403d81c703a212ec1f491f125d209340af80a90d7e0cfc07b9118a6b718a44cd41e9817a3a4c0f48ce71c4e1424022809d0dbe017401280170dae02f474980991cc61b144d888110976071c9ad8f48985f0d2450e41e9817a3a4c7318e931c4e3df41008509269646b436284bd097e01149ae8e9310220fb404e86df0dae1b8c3648f21185e30ac7638f4900c2287428281e900f607440e4810b213204c47325311a62201ea503ce271ea2281c732535d817a3a4c673535b83424d660a181faa6a7398c9a986c49423015c5085357862e05ac01a5355846203ca9a9c4c11d314d462828ec6a69f070427c534d889a04a29a5ce931ead4d262ec84e0a68f19c48df84a29d273a4c1a68347017a336a99ec3a526794c661a3834d19b53a4e2848e93008a027436e8797079a46b41e489c108c646a40548f4182863caa749c509017a4c647a080450aa233d404e86db0dbe1df436b877524560c842e593471d254c6628493191e833d045e353198a1202f467a855102de011404e91ad0db61b7c3be86d70eea0c842e593191e754d1e8348f3a8a1302e42845007887e401a9a2c3af0b354d0e22387f4a6830aac8a7533f877a02d2284c5091ad54cf627f85588f671ecc29446e58932414c372843f07e2119a1e2d0dd0789142605c8508a67717d42f88490a67318c42945335840a142c0b08ff88a1314241a69334a1c70244871476d8eda0c2a284c5090742357a99bc13b1a95142699a8509266e35f27f0c7ef1fc24aca99bd33707921e5c1878d73087a43746a1533787924ce499b8d7f0f2e1dcc3ca830f1ab6414c8fe8d110256347a99bc3c90f2e1dcc91687990dae1e543be803f1f92458c8eb933703a203ec3d68705256635ca99cc03f07921e5c3b98321245a1e6436b87950efa0c3c2a893211262356c69d90dd08c23f7a990c0612641142699a85091af94c8601f932100f9142628481430151142628483c90f2a0c3c6a185050b3604c46915337a2c6475c07d87c08a130f243ca877d0a1235e2990d163067e475c07d93208a13332420a91631abd141e2838508a66b02f46355333a0a635ca998c5ef086d4cbe0248d16a65b0c843ef8526a23b0d7c222911d067d4cae27f906a8e2f1c5c3e1532989fe0eac38d532789fe0eac3a8532387de0fac7d4507d8c6241f292fc07d038e47c21ffc3ff2645192e31f864b24bd4c9623984290d69167e96c859ea647035485053218f821f4c3f74e93a6323a4a98fc16b097116560488594a63b071c0d1531b883e405298cc3a100c2489403e930983923de28fec08f261142be1eb90af23f94c5e318931589fe1492989cccb0c6233c2988c0e30d7d4aae95587a58f4a20122cfc4ff012208148a7871b0a4a0894935855b0c1e0b1c1ec859f22854c3e0e381a0a61b172c7bccf790fce1f343e2530b85be068a984c43f2321434e14090d2a60f1f6c00290d79f8a435a818c44120614c16165884e81af035c01a486390c6074a981c231046a068a7a0c3a507423d02980c67d0d754bfe11882350b5216dc26c81a2a5fb075c0ea8288a5d306840d1824d03f540863ca800120414b4e2829004a2733efc02584c10eea44e462c5253887e0daa891c9631f4943ee18d846aa1830d1c6af50b5840a156a83ec4ff224541de00780e89f3f08447be459b811e166a773c4c10a45398e790834919cd31260cd90b497cf006c83b4be5846208d40d24bdf808a0aac929809c978f01145dfd0fb07912ef61cb907c920b0e5c2a2838308e5203e1b692d28c670eac8b1459b88821c6a2cac43d0a164302166c43f087a398a131c26325d109961a383c884c74bfc022809d0db63e54482822f0456098c7cf8369026204945e34263808a027411786db1f2a1b8c3b1890508b62f9c132859b04c6165411582290a3e2f7c16882cd060e18cc407871302622ef45df4bcb868e46a25dec125023e11040ae4905808a0c3c045822d045e027436d86bf00ba1b8c364822b17ca24145de93010fb2079497e8bca977b3b9c624812b177931260958baa97cb0114187808b045a08bc04e86db0d7e017437186c904562f943ec81e525fa3122501c09d14060b32836c45720d94c065df890517c9243e4878322a5ff050c97f494b92960f3297fc13b177a2f947738baa977b08bc115822d008a0c3c045809d1f3e1b8c36d850b0d92) (q (ReplayFast.packedGroup 6 0x159c17f868ca21f476479950f79fa643dc5abc69d16ad43de34a8b3096af1a8c5ab50e98d2a1a6c59547858f0a201a487c045121d3a8687b80ac9d270d4c7494e9982a240447c990e09d27102c1b14e918976481a740c03b262139f6201890509a2132c4f891049bfb01447e3832b0bbe369e25984da9a630eec2bd85750cfa1632658c2031d252fce06780c897c32f846d38e7d17e61b6c7cb903d1d212f8605e80c119623a645f986dd0f2e2f825f9cbf3013e34c25f9cbf3018604e4658803b1bf92fce5f98ea1013a05046984e419fe21bba5f9cbf3013a34c25f9c13f025a39040618cb10172369c02f8bf31d0239f41019247055643a4374800f22d543a69238f9324a142ee7cb8fb4a14b025c85d4ff192fa089260cc6db1f2e3fda325c447202a19f420f864b2649304e227845107060eec33e857d239615242b8864921d12fce5f98da7075a3a425f9c0c122f63a625f0c8031d2112de0de84b709ed2f6e351930497a3090488d81d297930a44072824497830e3c1e9854a975b3ed488583cc973f013c8528088970f135402d81a08e6b0e5c32791ca8e230f8c08280dc824b1c4439a81249707010c8b04b81a24a4b2a11ac1cd0469088613d826f03be2e020f9c1f30442300a5b5c0050fb11c7e1dd89ca8b6f09ec13781df17022e6211ac05f256908861108c4f03e616dc2d4871f046a137c11a84bb04f609bc0ef8b8117324b6c60e423584f609bc5b581df04692df6100933e96d72f6c025813923a62e645df9217013a0d841d186e30d922e0c1008b7d18322f445b5933f00ba41ba5c1d005151a2d8211ac2350462015c0d14b81846a08c402981f103392dfe1a691f522163fda38fc221189e1c7c9d4834d173202e45f48ba5074e017c8e84b7d96d62f448ce8b9e8f170fcc7bc471f9fe2011404e8bbf242e1b8c36d83a3175a2f843648f9518322044609934d0f161c7a546c1cd1f952a2e2898397225d088611080bd17491c7e5f9932b178108860618221025604ec5cc804517d22fd45e48203176108860618b99176e4f1c97386db1f2e3e7460e41f3989e4eb438f8b7f014a0f0c0648be904f602941378b7d02de076413c82132752017c1d382330462080c0e6924714ee2a3454586ef03e625f45fa82c504412df65ed827b04de077c5be4b7fa75a2dfc5ed9075010e2df25bfc0c317321c7c89586db1f2e307481e8be88e3f2e949d68313046a08dc04a938f006a0174627871f27524ef483781c716fa2f441a58039013a1b7c36b93c096fb08d411884d503451c7e38f93af0e3e08d49c7827b04de08c45c084d527651c7e1c98313046a08dc04a803500ba4e3c13d827904de09f405c8b5917162e0c1a5803d039a0c44048816100fa1b5438f817902fa2dfc25d903516f92dfe13d827904de09f411e8b87025e2dfc5c180cb221d4ede13d826f046a4eda9e3c20317d14eb69d6805127514f0e32881f4a75b4eb49e153c5847a29e29e1c05517311cb63968222a75b016c01b809d0dbe1b5c9d693c1983a2f6c0e68a1ca5931264964538f812a4e3a9dfc1ef05c94ef604a83c304f609e4137827d26de3074601834b271e4d729ddc05f248d4ee61a39138a76f08c40ef819ca76b3e449694bd196d607345e853afa75e2f6a9d9c1df03454ebe02a81f1275d4ec61b4846a9f333e648af534d846608dc9a653af846a08c426a81a4a75b0d2c60e4ff1869a3fc29d5c67d0d714ea613d827904de09f49ae53a7808225029c7c069271d4e960269354a74717249574bdf808a02745ef86db001e3e5492853a19f1a4312003c007001a46429cfc5e10b71408e81191629fab47f43ca41e183c212c47ea81a0a73b105421a539b89aa0e4c81a53998ffe17da9cbc34514a93d5602d8f54a72b107c4ae5393883e104a9c8c45321fd418e8318796a22b036c85049058c9e0e5c48291150a894c8e1a58f0681ff03fc9914fb381223eca9c7c31300a2267a9c6c4b30a3a168c26d538b91b605dc476417f847a05fc04e5181a3023a629c4c66909194e1e1a38f3c8a1314247df53858a16350a5c1cb8517060a22860d0c11ad54e0e2fa84328f170e5c223865b0f15196622383970cb14e062039104a6ff04a409782ba8cb3193c3c546478c8e19628a6c2df01e522ce45986db22bd06fe1d0914c837706ec0df8288a6fb172c9bdc3eb0a0d4cae15581ea91670ed499540ab8536017c4f080ab035a22ca0f5c35f06c20496092800f03d5251e24e89468f6b01143da9376a6f31c1408953778c5a285a9bac04522c143d628590f4a4172714022920a916703e417b88b2a6e718b4236494b92960c82956c65b072e15323e9d17923d643847ce81b50fce1f4c9565355846e4d5287ac04521e928ee118823503390ab602b9303004a01bc51d41a7855a069a9b8d3711e4e0d246765371868e0d34670536f985a0d1c60e536d8b2a411a9b5c62b26294da667c936786923cfa9b2cccb06923b929b1c3b10e354d863149314a6bf12a40d1535d96f22ddc144501380be404a9a9c43d08c94d2e1b48464a657111c91452e9938a1f8c84f51ab8bde17c435d5161874e2efa88ec42d0d7943d61d9820d1037206c04e50b1a0da04a2749c09d0dc61b6c3648f9721e930e68b083c8986b118438d4bb185564a2c82348bf880a22fa3c5c04508e60fa48d546fd8bd2) (ReplayFast.packedGroup 6 0x272a9a3c08d26c54a4e11482ed1f4650ca92bc4630d2e4d1a8e3c5bd24ad3f3e23c9293238e3f3aa19c5c9059609026eec2a30bae377493d543184be099c352830a9097173c425913ca85f114424653f585de1a7c0898671124a1bea948c2e10fe149f607d8116a3f7121417c93f52522471e3d5881e821f01dc08747a38bae49f212cc5d705460962083c107238d1b3e2e585cf09921f243a3459981f6045216ec5cd02ee47ec0e942bd85ba0af21fbc5c704861d2436787a3102e0fdc2cc8636a85b0e9496a4e9187d23a42a15c4bb121d50a61a49224a83f024428583ab0f25506e27f83b30f255056106804310354e861f48952a6bb10f4812c4992049236633e88d898af09ec13781df25fd2fa601c899a93d30ef44f44a3ba8362f82411c82313891f8e22f932883db507c06081ec8b6f00e43f1809c84fb4e844e241eda852507c62b827b04f209bc13e942b0b6e160c6298ba526ba313c10583b31fee017c75086e90dde505c36e893112fa08944e28b99282a014c25d8be9147614a44c481ed058e2fd22dbd41f07a62e94a158b772856017c62b8c530b0a30bca0b8be920ea16dc87a8c02a857031ca0f4bd1835e2f42a14cc57038e314c5d293c7183930be10583b31d411f8e3f18c2e890714e434a8998815f0d348ce4007874a13fc3ed878f0dfa1f941828f97041623fc7da80af044a49ac1778007090649fc30892308c130e9427f86fd1f2e082c47f8fb5015e0894935860905de001c241927f2461509e25594258f9e1edc2645421860e089285dc0672175507e62b8c2d03e6147c2c35419a6521b6a953d2a7061507de0b781f6a78f019c1d6820b1d41315ea0f8c4f2832315c13d826f03be50845bb8c2d01722e9402f83a7284a505c9e38ea0a84b50545f484bb28473e9449a9246a843031462b541b8982300aa0cc0c318af506c5d28c5717322fa4616820303e60e9c2828cb1000a00040f393a99f22475262bc0c70b0215fc62793a91732271437189632832149462b90010c5631140a18bf4a83f147c2bf941d83e630b2802c72f2009506e06080bd16ee2e6461689c50dba1e5c4018c1ca83314145f4463b86220eb431d5417a7824ea2a0ac0532605504e1198237087610fc0948bc4a8230e9c658540f80722efa386c70d07954ed610193b520794fde17b80f9043942b626890aca6230d34988525986260c5c26f4da7833606342f0823118924964a0693f68a5714ac6d353f78c4a28ca7ecc29d0bf53c4630f8fb89157013c9fb459d9e223f6474343f5900a1ffc3e488ab099216741fa53f186f20dec9f85311874e4c4292cc38724b150361c2837f0069502e8608d56a7ef07549fb540986ea0e1c2a6540786de0e042a643df87be104aa02c34d178d4d1e304847d05f24d1a0adc47502b5500e23e82f92521496e1bb925aa50b4fec8ae4fab87263eaa3c2c92525090d3e3c2834e95670814559540182d616e29ffcfff27fb002c7fc53fb86da0dc42494c25984a3bd29fcc31306b54fde0b481a0a7eb121408c53f398d60d346b553eb8bde17c435a53239cc64fac9918efaa7e30f9c31285b8a7df0c4c9f6c53109b14fae7318ccea7d300fc1d8906710220274904c6df0dae1b6c7cb9208925b24b424653e7893245aa94fc161253e05f29f2c56704294f8e28d8388a7c30d2c9d353df811a1c6c21d848ea11f00fc84789c491a7019c1d688d2a7bb0e9c96283caa7b716fc2fc53d9881610e29ebc30f0b294f5624d918aa7a715fc89852cf871e4b3a7dec095077e3ef29e8c5c321aa433e86787fe830300f403c417b830200140bd53cf97c207346784fd989823c3a595ceb10556394225ac5a31fb105b625a816c961b2c341628b2a9ce73bd473982ab1db94f360bb8be0a79709fc13881d8846b00f411a50ad8626439c85653c9a1c2442c0df501d807240748bc52a38a260eec83c50878aee15c40e084f69f27421c7c991e6a2bb0ed41ea50f78772489a7d4c0fb1f513ece212843697b7022c21e83b122b9101620290b68c77019c7d9463982ee2f6a2c7c6390b1e18ea7f2c2a325453f4e11882a105112b7e1798fe495bb1ac488d4a6f87720f5242dc5c310b64352533ca6715ba29a42428ae694cf2b7c533847914dd2b7e23d847d15bd2d5e87b8fd316ae2cca96ec31100c20d2c96e4fad807a07347d653c1839a2f829d1cee1263313045f050f78cd243da874c69d21d14a7616493a29cc74c64731507b85d24a725e4c31120f523fe1d988fe8b9f173c5e45119895e44629dec3bd136d30ce0f98c329fcf0eec7f34ff5897e3fd284cc22b21313fe60488ff8a2d34c0c8b453b38c3a0e229d7c35314a949ce36e912a8e3b0fbc7bc4235a07a1c7411a4f8b839a00e48958f8b0dbe002c93940b1841a02c28fccf970efa1f4a886c3a700be44348fc53ad80ce19f41dd88d38aee15c410084e511a54ca61889328a6eb0d1c9ba534d808a0d1c90b53258cfe1ae2875c03d039a01f2446c2f7053606b4085888c846b08d40e6834521d605f28d1c1cd23454c461e49109213d4c2e2da84daa60b07c42a452e9a18a24d448b52e78e96084a96dc3592569149e7e3805109760cac29383e927614ad62c191309d270d24841405980b23a4a8e9c3451021436e1d990daa2f700e497450c38a62430a8b5c3f12315449698581a0a237))))) (q (q (q (ReplayFast.packedGroup 6 0x135400c801f00a6013c110844d071215ac1e780c88ad70ee41ad4221803612ec29f84d5009e0884345865b1fb615aa345c643099a17642f7842d248a27c421583e68ad7196c29f85310c9e15ac77a8ae915961a9c570456b8ad639cc561456b860e2b2a110c3450c9e196c119813104422d8c5bd8b6116be0c1c5604569809e007c00c84d50a5e14f425d8569068a15ac13c8af90d16193c2268a7519591a2e027868a95f3015c0298af904f20d1430a804f003e00643478cad15161a2e345822116cd1a2e02b804f00a608845ac8b5b11ea2dd22b5c5690c2a17c402b804f00a6007c00c8017099a1354297853d0bb249142b5868b14ea0de422a8af913b227c47cf8057068a013c26a8b35168231e46478ccd1942518c65b4b419b7e3c4c70a8f931ca12cd602b804f00a6007c01b80190a5e14f429f853109761b1459a83210ee21ddc7cb8fc121120fc462d8cfd1a2a479c6854b3580a635ca57cc6510c9e052a53ac389076e0d6a345c5f100ae014c00d868a8ad750fc1ad45698be2015c029801b099a17642988a7515f2194432786ad0ad2410481f82790ad515a657c853d0a3e464ca0e853d14ea18542f884cd0a5e1764298856895f329d430a85f1099a14bc29e85d90a621a3c13c85698ad2491253ac615009e014c26684d50a5e14f42ec84bb0a3e2be41dd86890cfa4f4c53a81f317262ff45b88e63211d2be6297853d003e006430a85f1009e014c00b8af9195a09e49719245287e0322592c6ad10a609c46564af98d02193c328861500ae014c00d814b15b3114c9bf45698be2015c029801b0ad21a2e345903f0ca2193c2b5d0b1029515a602b804f00a6007c00c8a9f15b2194432785690ad62c5c1c4456995f215a458bc45502952be62ba83bf01912b6630a801714ea3e7c0644a9f876e4f4a53ad133003e00642f8868d1e2244b2110c07304422e648478c0294af2dc45c9908f17f926e66228bb71732204460146198bea1864a1e49b5a5460e4c19647b381e6453493d4749838613da363c3b1087a3ffa2fdd21b120e0fa425d87b308d5173e49887af093e18a49a5900085bb18542e886ad0cbd09ae2389018800f001c98a40d7812e01ac06b424588a640b2087c2910b9a05dc12282dd0e9209ac7f7810e8b3317042fd44f581f20bb410e43f985364b921fbc3d70b3213d41fc42dba36609020eccb250bae2c2c52b82910baa2cd407285d116860b2c59d84630d4a0fda089c3a3280901d656c85cf03b22a7c59d8b2514ae2d04a3e88071fde1a9c16d830328f229d414c89b51372045c089803b289201d4116822b045e1b1c36481e517d50b6e2e781d9153e2cec5928a57168251f44038fef0d4e1adc14c830328f22be416d8b17045629d4a24811694eb03e453a45cf96762c945a085cf161651f440486ff0d4e0a6418582eb05d22be458b8ad905aa0b6c35b8ef483b3173c58581d9031e2b620ecc5cf16160a8459d8b2514ae2d04a3e88090dfe201c7f786a70532076416182550bc610e20ecc30b04d20bac08b8af900e60762a3ecb2516761a9c95245cf96822c9459d85cf14ad2cfe05181f88b9f173c2e186a7053243543ff880710121c0c7f786ff048209a40b7811700e607340ee8a9e8b9f1a9c16182cb058a2b645a18b170c3643543ff8703167e028c29c81ff02de295c2e78b3528f711c47eb524f831e493aa3cc21f164951de1ab864ca39f473c04f50b381f20a44a3986fb022d2f4685980b482ab05dc03b8bd08203029c0808154a8eb1ffc8a454738bd606d49fb54718f4a13aa91cc0f92471229e45385fa912b452444a8112a8df012c61c546d8ae207042bb546b872613542a44b15963e2cf41638b14a8d30e4c1955467896e13dc18b8034938318a424f89c0a8cb43d476050c78b0615227c8cff704160ecc86344db8afe136a658c20319621414002800103ce3e4492354638406466aa30c2031d611e163c287baa8bf01441b14af1871a11ca577caef15e148462129211092524a62188929086d4cc62fa93308e1b127c386900ca8bb144c1cb83bf234a28cc4f88fbca63b057c98e545b874e45f24e0c9c122f95166282899aa8572d145a386a3164d45b68b6912a969f0fa4a154b4d84063f2a596cb4d169e1a8c596529d8d42118c94e5457854a10da579c52f0a7a0e22577caef159e1a545664aef8d3a1a645774af195e62b443518af0a547439c9515455a8a207bca03485b8526216aa29c63d0c9228caa28c6450cae28ca84dc43d0c52426a962c3a7258a0f22a27c5dd04ad51360e6803d0dcd45ce065843f07e2414c3b887771f2a1be47e09172a897110c51b47a18f4225c435b54498bce0724a23c21d0ffa17f2a22c2eb10d5510e1c58328a5831ddc3ba8fc10f324b04232479b893210f43cd52b987d24ae23f2d0c50fb61f947cb89fd28833ed4000809ca4c707349315073869641ca8ddc3a7069a46ea0ecc1b703b10f461da83d10711395e61e8e57188150fe1da844f071150f61f09244a8770d4c83a5111808a44427dbc38f1f6d50e62bf8576a86f3ef4225844921960e62a1ad1f51ef24b2a91ac45f2629444684190468e5b1cb493446e780be46843738fb48f1f10f48068629093644443f0430584161f6c3f28963000e1e3c182879d11fe089434f9234a6c714144ea4b6b96d602724e5c3bb0afa) (ReplayFast.packedGroup 6 0x27a493384911a0e105411dcd5f281647aa08fc0b10c86145c3038d4d1a46252c1cf8d1701962e7426684d3173227c41cb84d51aae01245cd8b9709761894334819b0ef21dc43bb87ed1f2a1be451b811f28960d7c1b484411af21a0c2398d7f07d2039c07485570ab603e411f823b2192357a0cdc04906460fa423940b19a9a348c4a5839f1a2e032c5ce84cd09a62e644f8839709aa12ec51992451a860afc0cd83b901620dec289852f1afe0304239820507b6123c8d743b9973a13342698b9913e20e5c29f83fb08e502c62b58d7911ba0e246af83b9076e341c0588d7e8ad72374a1f419b97322e745198d170ad61dc47ca8a37088235e41cb88bf0336107c85b802909222a2c592843292970aac6a1456b9aae0124a058320880f4e44691439f89aa355c1cf8c6b007e12ec203856b1b02160c2be8d6b27e635fc1d292de8ad70e7c63584d51aae00fc25d856b12960c822b5cc6b09aa15ac6ab4a17a5c2455a4a5c13d1ae60e7c2038c6b027604ac691843f1a9a18b43b887771f2e3f04234849f1ad603042bf8d070c333fdc6bf440789aa355c09e8d73073e101c635856b8692357a203c4d51aae101c6c0839f18d600fc5ce8b9909760c843b88f970ad635e41ff924508a218646b5890b893e252a30cc3b50182341c9148d5e8ad715a46b580c11abe341c03083a9248e350a203c4071af20e7c635813d1ae613546ab803f097615a46b580c11a0e357c1d880671a860d2448592468ad300fc1a692ec880f2e745cc83ff248a0f3e31e86790d710e7e5ce8b9909a6101c1ff83cf211649146af8d7308a20e7c06380bd1ad6341c1d08569093e36042b593ad1afe245c88591f48af319e422887f3285e108421592fd232915ae1d0857d079235fc85d87948ad302f468380670ad20eec5d68d7e8ad302f4683927123d1101e05e80c71a0e35e4203813d1ae5101e6b584d51aae12646af93c902a204ac69143cf880e0e5c1ff9289216d0e7e26a80c7281508de7d790a281b708dc06d924482a715a40a984d5097615ac55f856b0ad2015c26a84bb073e480470a439f8ad615a402b804f00a600dc26a86270976186450b91d3199e15e478383cf18060064297801f0a7a0e241cf863d0ca2054c02b8053162e491250bd201180918662b58569068a054c02b805309aa12ec52b89b911ea301430c456b873e18f40a9805700a6007c00c84d50a5e14f431384bb173235cc5ce8d171aae49141f8842f087a35e4a1f8a56873f15a41a2815300ae014c01b84d50c4e0e7c5cc8d73173a345c6ab8d8107e229bc6bc861914ad0e7e2b4834509aa014c02b815315d226e4027801f003214bc29e862709761b147878c051c2a3c6c7e6839f0dc215ac7e083890c2e285c922844f1e252ba62b4834502a6015c027801f006e006426a852f0a7a14fc2988627097633c46678c9919f20c841f8877714de3f046799089076a295a1cfc4d5180600dc3138dbf013a1b8460c8fc11e32285c1cf8f12957f0d143628f0e94df10f424d92228c33007c00c852f0a7a186252bc4d5009e0d6c2b44a4d876e19aea3688750ae11866a1f83b50c2e49122b4c15300ae013c02984d50a7a14c425d86190ad219ac6b98d171aae35ac6208a6f07aa1dc468383b71f2e357c48b8d7e8cd719ac53783d5076e29347878f2b0692423a526ca4d1c2a3c646df8efb1f9a42ec36d4a4d91ea2d0c847468b9ad619ae7a48e2711ea3c1a30cc15300ae013c029803709aa12ec28f81f30d160e7c2b4866b0c32345c6ab8d7f07e20d341d28c388c3315a41e186191c2a3c647e686dd0f2e4c8c8fa468b8c4e15a42bc866b9e1e35cc30cc34d0d8915e62bc8d171aae35e41f88c41069a126496045798af24d747894579869a23d419092eb1c6915a66788c6b199e23d464c439f8ad214bc298839f077615c2217d16f18810e7e2f9801f00321334297853d0af20e2430b8379889e4912110c4512489054e1108643009e014c00f80190036133426a852f0a7a14c425d815322ba44bc9918ae914ae49140cdc8bf2141054e0a983790ad2013c02984cd0a5e14c427b84b128da0edc064415382a60de411086430ad2013c029801f0032133426a852f0a7a14c425d819b073e0e241ea85710892295c5749244873f015c0278b35009e014c01b86c517322e746358d5f1682105445f842e83370de402b804f09aa2cd402781530c9e15a429f85310d164da20a9c3790442190c32785690336015c0278053003e00dc00c801b099a13540b7852f0a7a14fc2ec8531097617bc429826f13e2491445f838921420e7c59a8ad526460edc5a181531b8e186466d4153869231ac67c8c7f19e633dc48780670cd642345268abf02a6212a5a1cc990692386a5a0c39f20452cd6667813116811866799846f9f2604c472c43798442007c00c852f0a7a14c428f90f706f20e24a0e846f099a176430c89f115f317bc21743798a62088487b8643009e014c26684d509760efc9918a5706f22ba445f4a578a3e07cc52b4379877e14c411090f7077a190c32784d5009e4c8c1bc839f00ae014c01b801b09762ba492283e7082a2cd457c86c51e352cd66af8c6b2046355a57cd323073e1b147898efb1e0e333c70a849d27c12ba69918b7918622e7462a8ac1a0c647d253ac6c51df51a2e5748aed0d362b82110c53d0a5e)) (q (ReplayFast.packedGroup 6 0x266415285c3946a1a9c50444c5962e17cc28f807f0a6a2dec15282a115d2342c51a8a191292170c25584c49a172c5c5bd82a500fe33b65f58ccd932a1a844c14beb8d461a9450244c5898a1edca3a4b178626300c602807f162e51447708307166a14e44714b3580fe0c4c6018c0528a23b841838990962f01fc59a8b1714dd2cd65bd8b350afe0c4c03f8beb0ace33341838ee119da248447d81ef03ba518467ec0bd1b7d33b65bd8b350afe2fac2b38313199a3bec78383a100fe1a946768dbf00ce51847504ced862602f45af932313493336189890328c236fc05e8b5f264625da5f5c31316f62cd42bf8f070be6496c0db81df017a08041898efb074236fc0338ea0966b0c4c6018c0500fe2fac6768ccd060e3b840f79455166a2bba676c58b018e0772666c07f194326744cc869713052fae65083131e32162c5f58921040a3ac2656d0511d61328617f8e1897d70c4c5f5820b018236fa5f5c07f12061a944884b7b80fe234445886a5118117ce18b88c711920c5c46385f311a213cc272807f0ac22dec34b88c08be713941898c03180a01fca288ee1060e17ca5d6c56109e52dee18b8a29118e23522f9c3170be6262a5bac2a5162d2dc62f8861514652d9e146943296c724ec4e3885513be0a441fb4b6181ca37d21fbc0e507ed2d7e189808706b52d6e18b83130066007c8ab8b598ba6137a5a1c31318052d061898c04966b00cc00f8a16964b3c64758820d1b7d2c5e1c0836f10a622bc2e9854495e709bc2d488ae95d3289451086a313152afe4648177128529be5008a2f0d4228b252bc9390d3e2532526c07710c9252e02288b58406424a3e9c3ad196102c61bf80b08be7231c45845958bba068a2b5c92b0592254224dd0bd12f5115647182c711f50ee647182c511b50a0e2f98283050e17c44d54179a5561fba03fc3b908aa01fc24d81790ad602e46f2456b80fe360224dd371018635c41a38d6482f301fc6c084550ad6030c24d817919f200fc8dd832109762f8401f8033003e07c498780ae82f3030c2b5817919f64b1466241799e7e11542b58179007e46740e481d1007e46ec18f832100ce0e9c40192d1170244dc3ca87990bd61fbc1048f970efa1b5c99087d71a5627b224dc0c302de0ee41898cf906b64f040ee88b482f30ee40bc8ff71f2e1e548fa8f5a82f30ecc03f84550772126c48b8f970f2a099467680c31ae101fe03f83b91e7e05e48288ecc82f33cfc03f937508a9026e045809a80ff115402283b9003e00c43e985951d2e373489580bd0dc61b7c9b88ce10e461b5c8d681cd00fe43ac1f4800b02f208e407280f31c4116563e984550772379405e80cf26e2147c4a58e9f0b2a32ca4a5c3b908aa379405e9069269a33b23e9c56b1bca3cfc1dc8455019e0ee422a80bd26e233e428f816f0b2b457c36291ad0b6e1b6c36e85cb03921df43cb94348ad70ee47ad455787e246da24dcd650186338222bc1cd25b90ee622b80c108aa0ee4063849b19f23dc46f28f991fed14be60c809c8937154424d9369134226948c686e90efe3cfc6f287d30d89126e1a283d307020ddc79f91111bc911b64cc8949058a25ba232d0651fed0ee61dc8457818a36021dcc3e908aa011404e86df0eea0ee4915445586263c6a217cfc308d50ee6063936886f701248b943238bb21362157c3bd012a11449f14197872642b20c4c189032e00d211fcd5b1a5a4ed469f423b86e637f20cdd3c11f91047e2ef88e4816300c416c812880cb01946bc84d51aae0c3c25d839f1a2e047c6b98c410ee202c46a185951afe0fc43bb8fc104761dd43cc843d03de066c1c78d6b0932119a11dc43d0c4e1944232849b1b01066e89a857f248235aa08fc1430161019623a80b1058613546ab839f1a2e01241878b9b172e05bc25d8d430122047c69180cb028635cc1f88c411cae401c21f87710eee0abc2178f950df2039c07480cd0522172412087410e2608740ae806502c61afa08fc12f01630e7c68b84d51aae12ec6a680b11ae60fc462087710eee1df47e0823f1a460c8c28b8457033625c46a1823b1af210f49eb811f08ce35fc29a8499149a35aa11dc2450922124c6838415076a08ea0cdc4bb09aa355c1cf8d171a9a02c46b9823f1a460c8c22b8517012e31043bb8fc107e22e745cc84cd09a60dec6bc90b100620ee431286791b02066c6b5838f076a0e221dcc62715e618f423683b51b02127c6b5437b9a8612ec26a8d57073e345c6a680b11ae608fc691832308ae145c62087771f821dc49eb9377023e35fc6c0853f0cee1892191c4bb09aa355c1cf8d171a9a02c46b9823f1a462e745cc924508aa2e7425d84d51aae0e7c68b8d4d016235cc11f8d2301b62e6426684d3216235340588d7309aa355c1cf8d1707e212ec62087771f82134c26687790d9208fc6918b9d01b60c8c6b5819b1b02350c15482bb12e209fc17d837b1afe15f443a857286f712ec1cf8d1709aa355c0588d7318821de4364914e8647350c5ce8b9926fe42c417d82fd05520c8c8a78d7e8647144c1db9438847f252c72b419b893e4dca08fcc410eee3f041f8843d26ee119c2178d810932189c9678d6a816304c45ce84cd09a62e644f88d4d073e345c26a84bb1a46252c05885b10c86066c3b8823f1fd6047a0cdcd571a2e0e5c0cd423f9f2a1df451b84411af2) (q (ReplayFast.packedGroup 6 0x274c18d8a18856b131451c82b515d228ba15ac07f056a28e451e8bad144a17ac254894904520a3457989b3085a274c5ad88b70856168c4f7886515ba03ec490913d05d606d43aa4b5b92922864019801f11a2068c9e64af38952286409b8033003e0c6c4e985d5116e068c5ba4a3980fe1a942628a3916f60ad488d85a3116e2bca59fc9bb14360c6c4eb4a39898a01fc35282b51222221c51c8af395e627dc574c97315d12bce25d88c10066007c25481a3279a24e251cc2eb00fe1a9418b84a9116e231c49c85d513f608a414689c30bd606d4428914501f23e8a4b9c53507e923161899322912b23b418d88e49123222c18d888090ff0c6c4fb47c994260c6c4e6474786260c542f184128deb2dec650465f8e8e26422e1caf316e10ad615a8a2e898b2fac03f424180fe051e32f86f4826f1314189807f048204dc18b84d90bb2231209bc5c30482051c09b807f0066007c0d28beb06260b8c5ad46cf862e0c4c81345c380fe0904262813710fe2faa120c147098a00cc00f824126be0fd618b83131129090603f8241026e071c44881470d9e0ad63528a0084830ad41bf836f1ef61f220a3c2b504820fd493d814704b10fd61208137098a01fc1fa86a30b8621fe03f82e10bba21fc32f43f5898a2cfc47b424187ea090403f88c597d604da120c3f5026e01fc120874194021a9c516424180fe04dc1fa82b50cbe17c41208317062a07b432384c506263c5c03f83072745197e32f8a0d0d3a281232fc6a70d3e28e21fac137098a01fc1fa85d10cbe1d0416e88b711821a7c46a4891911223223a3ca310d3e28023a0c5ef056a0c5c18a8af30c8d197e1fa85d1056a090425d8137098a01fc18987410b662f3c32f82e327151d062e885ef062e0c4c18a864714660b7430d8a5702ee39fc162895f0d3e25ca1fac24109761d045ba83f505691d063a0807f098a0c4c78b862b04820ad43a38b3f11b51d1e1898177028639fa3a0c13700fe1a9415a88c107eb0dfc1b787c8848304dc15a84c500fe0fd43a3874104811d1e18984dd14321a8c50a43f5862e0c4c1fa93490b9b27dc3538a1487eb0c5c18a85ef0e8227dc34f8a131122286a120ca190d4a27da09bc8e3026e0ad42628241026e13147bb4241829207e209bc033026e007c12091250586261c15a837f06de0fd449581a50b9a0b8c3a389950f9322dc2ea847287eb0b7c471424180fe09044cc83f519991d1e4c3816f062e00cc00f892b03464a5c463874713161f2425584c887eb090409b82b506fe0dbc019801f08e617547f288b70345090609b82b508b611c44c1897b130e05bc019801f04822654444935e8483172c262807f0d3626741fa86152292197c2ee892a826f131418b8313026e0c8c262807f13320c4c78b862b1dc104de0b784c5062e0c4c161813705c60b7c0c98999125622c42e4828f04821c0c3ff84d90ba634b209bc2b5026e131418b8313118a2d8412784d896c3266403f8033003e0b940ce92e1132a1a547c0899c918b0c5c18991e2856b0ad44628999098a199c17188e2856b0ad4462c4c500fe0c4c78b86290fc30c4c78742b5856a1f84262866705c601fc47b86a711d51f8615a85c300fd1ece2f084e0856b0ad43f086cf0f660b7c93d47b38d9e25245b088b70626007c01885d513a621943d988c496c32524262874114321734468817706260c544328b610852175420989ef01be03ec2168a4d22b52d864328313003e00c44e987b316c11d0618b83130e811b3e262831706261b3c44ac5d309b11b3e0b78033003e12a40d18317116e231c2ea8a25143212ac4e989490d9e21923f0c2b511f51d062e984e0856b131433385d10cba186c44a8df51bfa27dc17082e311b60b841718033003e17446fa81a505860c4c14685cd1cae23cc46f8f7b113e4e2c7438e77048214143a085250eb21f8415a8fc12305395e1898f169bfb131433382e30ba2197430a88fc9beb0c5c18984d8912b1744262865d0cce0b8c30a807f0d3e23f2448c1ed0c8e0b72149c89110be28b44e6894301f20a4c07288949a171a6c51645958066007c2ec859499db03e44254bad862e2eb25bac8d114324f344a444c599da342c0f78b75098a01fc1898c0518062f84a288df5125605dc4c385351a2a29ba6facb750626300c6768c0528a237d2685cb7511c533b65ba88e316ea33b46858df5933201fc2548ccc9a5b3f644ca4d2b862e13ea685cb750a722642676cb75098a071c019801f19da068c29a899099db07d45ba899116ea13146858ced1255342e29a898703e24f32676cb750a7226640f8807f24f63332526ca4d13652dee6768a3d0d3e28225bac07f16ea2dec5f5cbeb0b852dee189807f060e3b842628b75095234545bd86a51a1534561c0836f062e0c4c2a5854503de2d62685c4a9127212a426281c70626007c0138d0b085a02244d2885100ee333a685c313003e00c40798e15138603944284ced8d4a1a645064b7b91f6252429a81ef279a28625bac07f06263014601945116b70c1c7704b17962e23dc29c8a2c962f1a7458b88fc966b0a7c9724483932a26742418990962f1a8c34e8a3d0a7228c22f9c1f317f9131626285f300fe29bc5ba88c88be72cd4262c3131806301403f84c528a214e4770830711c5131626294070be62ba69708b5a8be701fc58b8ced11a2) (ReplayFast.packedGroup 6 0x248447640e18ffe1c0c14c824316ce012c3dc807f0d5e0c5c1868639098205d431a860b0c1e1d4c4908827115a231c4b2882506660cdc3c986cb01c220fa412c8090dfe1ff43e6943109d91d4e0ba84c100960e041b783170a9a21fc46388ef1e7620941868333066e1d4c36180e110692486013837701460b6405880b51a9a3b946db94452125205e3dc870313ee24e45b388eb0982028c31a860f0c1a257c8c482d91a991e863dc8703200e07b42e686370b1e4abc30587a116ce249c85087df8162511448047a1a1ca1f7c7734747a54a25122e0c555104207b42a785cd0f421d1c2e089cf053216f440b45c1904248542e08299102f17e440486ff2282224216fc2df23fd1d1e2f88317062a178c0788feb0b721d1c303845b102e0a648e3481781e21d1c22d896b142a0ba42e28637102e1bfc467c86110d7408c185482985d221aa3d0c82103da153c2e6807f0be2425c33b86210cf2181c2aa87a112d60ba4502831510c2408c18587690f723e1c4e780f1250610dc4668425043e434c48f47a18be2425c303882103da173414c85bd0bf21ffc3dc86350a3e1b3a2aac82103da153c2e6807f0d5e28d414c85fd0ffe202438186ff0aaa1e84414856b12dd20a603f86af0be20c5c18a86211fd6425c2dd85df1292274c46788648f431abc161882912de0bf43d04829858a115491189488aab20840f685cd00fe1abc51a82990bfa202437f87fd0be20c5c18a8a190636274c2aa89490bc63fac2dc896f0cf215ac16180f104ae17de13a8fb28ad70ba41854555853201fc35788fb0aaa0c2c17582e9124202c44b7455584520a6418b82c512de02c44908897043e23444638a2528e621922a7c1ed1042153c4cc917310fa126a2a7c983104226542f385bd0d4215ac4c3831b0a9e25ec3fe87ff100e202438187b91fde15544a8892f12aa238c16180f11086493c43c902322a648e40e488b08aab1f344c3831b12f61a842de8829062e0c3418a86211fd60bf42f1892b11c602c448189a1252e05dc26088b1044e18d42c788c70e72182c4c5911b036a15543f3456b93061a842de86270be20c5c18a85f70ffe1c0c3dc856b0c423fac17e90970bbe24ac4bd846312ee268616182ba92ef4a5c2c7816f0a3e238c16c8f768ad726642de81550d2625442b58955244611524aac60f1f0e4abc4bd845b01e21d1a2b5c9510c1e24ac2b590bb1256254418b83130ad64a7494b897b02de402a497c92b12a215ac307929709824f42058c62112e202c494745cd97d62dc48b985d90b9a0c6c4e186a7139d21f62ec8b70908b07b443e4821935a07b4410884510fb1ac48c18154908b26b4410843912ee26944d786a700fe1abc4d98317062a211416582c7125e25542f18fea908b26944d789770d4e01fc35789b3227621f2410c977134a26ec34f82ef00fe20844d786b705324a9c4d289bb104207b418b83150872176c99885b90c3625541628fdd125d208634f807f0d6626cc41082c3059624bc3d180f11342495c43e48218d3e01fc35989b32456208437f9143052e2112915ce7710f9488e29a87b2a42b26bc18d8a14a40b211418d8854a4030c5c9f751e3846217742dc51d38bde4e0a8d7c9870d3e286a8ced0d50bf217044994fdd81e23f723a0c741132125364a680f113ad25fe4bf8479133921b643688d49a17342c50051838ba22dc28b9c5db16e13f76189831508e2104a3e0cfdd0f8145be4a281771429456e18b90a309e5453e2ec93eca29b28c42a98a1e90db11f44365145850e09eca29513d928a212c430512d88fa225a88dc45f0ea143de9898cf4a193117c38d47b383321eca85ec38106de151486f854aa177147c9e850b185b22582856ca2f12860b2c4c84fd99fb22342236c56b08d9429650c893b0596261a851c381003e00b40138377006251b4a338570a143236c42788f68f670c5c18987b2a12f0c5c18a8231273d422647182cb11b515ae7ed856aa0cb06542f09258a083082c1028daca06309d490a5027853e17e2811c29f052e2652803c5c90b7a25124add00712fe27ac83d895aa00f49f4421883f20f621827fac60f05d20b1c15942b5946a4f6c50c4155856a05544cc44e1862e0c4c2dd85c50b7a138450a4fe588f627ca7edc2cb058e249a7ecc8a9059622c25acc31706262d620bfc04702fd3ebe17f93e49f4700fc902410185ee04027c0c315287d233e14888ce9e370c44a0f4f1187364b0a743c35727b139fe02283209cef1a5ca014599853e16621aac35528bd055631381548e431c8484b4e73875a4eb26fec3af206134b627f8ff498270dc46094ccd81224cd2650c04126b50ab603882ac979f0d5c8524b7ba70e3d625bac311264d0c9e2ef832694730c5c463487fa716227a3aac87f1385055651c84a9056a28e44c1892b02aa24ac4c8801f0062210c3aa897b01e6118c0728e2e8eab2ba44c38313062a17542168413116e25dc06f88b1021f01dc0874155856a28e44c88ae9130e17143aa899d175a262c1bf836f08e6050c09885d5085a1bdc42188b712ee254414888b1059205522c9c0e50b252d8618983150baa104a5adc37f06ee15ba579c37f06de007c01880f308e6052a51cc07f14721a8415a898295bb14d40c984dc94730ad44ca46d18da21f023aac6690deb1bd403f42b580fe0ad433486f4898b)))) (q (q (ReplayFast.packedGroup 6 0x16662ec8317062600cc00f84d909be194429f90848b2b17bc2e88a3287730ee446f4579827e2fca261c31706264d2224dc5f10c2a0cdc176834516be126c519887d0b2a130c35786910a9f14e42c644c3806217c430a833705da007c1a28b5f0666126c8b980f31466165443e862717c215e4067854f26323efc26189c710aa24ec3b884e501ca1df470d91791b1515e62f8861514660ccc324874100fd153e43f80cf1e763d5c6f09375014635f2261cbe100964c6499689c7142a230c42a8a0f09fe12b42cc81af28e1126e189801f185a07cc28f913925fe2f82199c5d10d5a170a176c82101761744176936f16e10bb64108e630a9e02ec1c0801f004e0ddc06180891ef628e41528571017617442f788210c4e22bc8608b7b28a6011491d920e85b71d54199849a83b702ec0aa8555003e009c0448a390bde20841c0837f06de0c5c18a837726de17fc2dc82db03b60adc97e8195031e19ec2a686b90c4a161c17d857a856f49ec09d825883b705542aa80c3104243048af86e30e4602ec2f785ff062e0c549b785b90c0e007c0138089054a28e40e380730d260adc5ac918103b606a40db822905d6130c2bc85eb144a24fc44782cb08390bae17682eb10e515e626182970af2225c44588770b8a4c64165929a89872154432883b0e8e4c64261828d253515e614b80f9022e4b3427ac4f50df508a6421892b1206262c43c822921650ade16d81550aaa030c41090c1017617bc2ff8317062a4dbc2dc801f004e02241528a39038e01cc1c0837f06ee4bf42bc82e70cf6109431285cd056e0bec777925b16f61d14481898b0aa626723a2c7470e8a225c16588768e8f2194165883a8e8b0a5c07c81170df61c4c387815c85b702ec2f78155104217fc18b831526de16e43038555003e009c04482a500e61a4c01882850212076c21487450e8e1d4c16d83f48ea72084448849b083a095a3a3c5c10326131424d90a505960c6c4994745904202ec0138031021210a42aa801f01120a9414281db032a063c44a463586fe0ddc33c848c8b9317bc1c0836f0066007c01680270062152c842819d0d620b5c6d342db81762d640b7851f1042398c0398693032606542e082db1332219420e889685b70b6c2e4883b083a21da2e4c5c916ce46cc31a42db9256210c2e4829105b618d22e0d08911f50cce34f8b3e81770c5c18980bb0666453c2e046b591fa23ec473887123f62392199c6f501c21ad437a80bb10420dbc18b831306ee176426c87450666514a3a2c5f5086d0bf636783130066007c17e4703917225ec10f89088deb038403f860f0176038437a84838bb2480205dc483018e02ea37bcf331ed6377c6bc863f8416090602290928177120c1b7837707aa038412081ed0176208421c80e1062e1bdc45f863f0d6d1bde610834916f102ee241882101c20c5c18a86f706921c0c0f68cf116f209042c0858319ee33d427f86b70c824d944ea89a70fb631ac7cb80bb122e31fa381c48306de0ddc1ea46f799b6120c41080e106de0ddc1ea86f70b06090237bcf2b03da00fc79d82410b023cf427f86f726ca275491e87db1abe3e5c05d8ff71b8d1bde6108317062a4a1a348c87f17c118863a086bb00fd120e21c85c10bb62084070831706260c54731936f00e6476c2dc848314362854310841301be2154348869b13ed1a4614f85fd100e3fbc08a80f91115188631f89f70d3601fa241c4390b82176c410936f062e0c548ed85b901c2120c31f82408c1f342c5184483904210e42e080e10626176c18a841323b64dbc019801f01e2120c0d29319241e514c03f8b1711c5120e307936f23fe514c03f8b170905183e9b785db062e0c4c019801f062a191ca288413241e4c6412682e3034917de77583471dc917362e68a0d1fca22622e6c5cd110e11e444145cd88fa12144ed45c181c21adc37a4257a40a2122070c0e104ae090a2aac8c510410cde18b831523c5095e12b80e110420cdc8b987c88a9f4dbc410425784ae21f419bc0e110420dbc1bb833387aa4dba17ec19d09b9095e070824394de1af403f41018bc20c5c189810082b716f414c90cf0bf104060cc84de81c320842aa854f01c20b2c18182c303da173403f86af062e0c4c1218fdb11b61d1c31082fd0dee02c43fe811b10ee24043e68713043e04047ec88c7127e06d40ad87e715ba42920adc551185e056c3484243904207b42e6807f0be20c5c18a84390bc603c42dc82570cf217da0bac5f10626425c31092f10332237a070c5550b82401c41081ed0a9e17342f88317062a10e4070894504520a340ba896b1fd6177c50a824306161dac3b3874516ce05dc47b88cd0162231c48f8a21112651cc43042438a9e0bb44494175851a0ba43078175142a090c31a84c12541090e146876c82eb0ba40f6831706260c542ef85b925e205bc5b387030ed2233a070c5550b82401c41081ed0a9e173414c85f9087215542e0882103da153c2e685f1062e0c4c18a87ff10121c0c37f80e10bbe3fac2dc92f102de2d9c49382e910d620ea070c7ff0f72153c21c83e90aaa1704803882103da17343d0881701c224ec0ba86350c1e249c3ef88da82eb130485087df1052249a070c45f0ffe1ee438187fd0eb20a645b3824302de0384620877902ea147c89188ed1fea028c85881fe82eb012c31a860f12c2) (ReplayFast.packedGroup 6 0x45647f58a33098220fc303815a85d702ec1e98b5f00fe055435b8bad20460a4c18980bb06b601cc0ba82eb084e22044e389cf01f216fc45342eba04602ec189835b00e60a4c15382eb20460c4c05d835b00e60d140ba88cd142a27ac510927d0df61c043e68727246e45648d6833928de051c6b542eb85ba201c7f7927d22a6220a153c0bb02ea01fc4cc89d311a228d44328a19084e0a542df89ef01f6229a149c07f01760c4c1ad807302ea0fa421982931332234451a886514320fe414a82a7100d0a4e05d831306b601fc0aa83e908660dfc1b7847300e61a4c1499023054e201c8f08995119a28144498a2108c6454c2f581af188613d2153c7bf1fde01fc0aa8693062a045c08880f501f20fc4212888708ea128a149c0bb00fe0fa41bf836f08e621442318f2b1e924d340a38d72845300fc988415b858e056a0e2c07f08d905d603f815502ea2d6435e817516b202ec1a283170626137c2f085df09ba12ec03f8155003e00c41e9857d0a6a170407981c50ede08a4172903f0d6d08a677582f51c1d0716019802702ea2d6405d83d316be01fc0aa831309ba15f4258831709be177c1ad8433084216842d485e1054e1adc3408289038a02f410b417580fe055418a817505260bb417581ed07a608a48e986b70cfa19e4922858685d70bb403f824284530a4c0a38293068a12ec362806505260c4c1e9835b00e601fc0aa82ed02ea05bc34983150b0e1b3c35b843313262eb4212822905d603d4528830b233a44f44e7430b80fe0554349880710123fbc37f81170e8e0c2a17ac04925bd0bb603f82f502aa17fc1498df505da2d7c4b98603068a172409c84bb0d8a0e7a17ac07f02aa180c2ff8df502ea0dfc1b78381062e0c5401886b91a2a152c7f590df03e20b6a176c29300fe05542ff8df502ea0dfc1c08317062a00c41e98bc10d7234540f881991fd60b6e0948af2852701fc0aa831706260ddc05d81db0bfe4ad426c417586260c5c7e8807f02aa0ddc0ba92b50b0644720bac313062e3f4428f85df00fe0554019801f062a076c5af835b085a109c03986b70d7a3fac29a819d01e2104c22d829302ea01fc0aa869308aa163c40a837d05b50b7603f81550d2616f481385f90532210a16dc95b2046218483d8842852701fc47d426f80fe0dbc1bb83d503b508760db8574828f0c4c06285c2822b4b1470140e18926434c212407f828e01fc05d83d301c208c42ee829281c3051c03f80bb06b20f4c08a80e10c4209bc8b940e180fe02ec08a85db028e0f4c070810f0066007c0d18be1043a0a4e5b8862084df09bc13d81de843b051c03f80bb06b2038460e8c4f1efe2dda08ac14700fe02ec1e98292821f0c5c189832280ff0ccc176807f0cbe0bb403f82dd046617bc0a38317003e0c5401381ed07a63dec574864710420b6c2148b610112037c08a899d143621a446a810f0952295a08ac37f06ee12342f4831d12be260c4ed8851118208ac17a8077052e03ec08a86fb043a06b40d789111a5627ea18ec69f1162210c4bf807719e50b6e16d882085db0b742f780e1028e0c5c18a86b30c8209ec137836f06ee0f54189801f06b2077c62b941711910b7611985d101c2051c1b7837705ba0bb435983d51bea10b42158a3122b617a450089691426273442f89e7143e08ac30985cb095603ec23c8ffa85db038403f82dd0466051c313865f05da3dec5748821078a46bc18e8483018a00cc00f81a303f611c443f83b91cea5164778448381c2199c09e87a288e300cc00f81a303f621fc1dc8d26878b051c07082dd00fe0bb4410865f15d2199c238875481c30f14199848300fe0f140a380e107a61d02241c3c50c2a17c419b814706de0c5c18a83770d5e1924328914528a60f547f58359003e09bc0ef8bf5077214fc9819417115a22c416288a8878b051c1b7801f06ee0f142c1863d07aa451424185ef0466165419b826f06b210b4215891d26aa16649819417118222b445e88b1115222e4418886d058a164a241c147078a160c31043c5828e01fc1e286f507a6183a1e2c07f028e00cc00f837705da44c429c85311ef612a48ab869085db0f4c32f41478066007c24d82ed00fe051c32f8f7b15d212a42a781a30d210bb624d82ed068a0f1431091ab09064fe411984c30a3e193c31e9453066e07cc7758c29077210b49d280a3176620445c944c389360f1431082ed27f217442618df50856021c00f80330342028c067837f06ee123485185cd0ded130e24d83c50c4208cc17693f9010e120c1a284c324f63ddc1dc887f1cea15e47bb83b8846708cc30d85948af33bc477580cf258a367a241c3c523560bb418b831505c61944320827904f6033c2bc8213010e1cca1e2c2ed068a0dfc18b830d0066007c18a837703da2d7c241875305c60b8489286510ca6190443f89b717ba2f5c5ec8bd5179a10f41d1849907891d4e24d837f06ee124c1768745019e126c00f8315005a009c01887530ece1094140828528ce161c109925a8ecf126c2e6475385da1d143598eef09060c543a98433084a09d406782ed16be0d14019801f0ece068494a86908ecf028c7a88d79008a4d348b08dc48ea7176c7ee947b0c3647fc1dc474596be07b41a2837f0066007c1bb864f28a614e42988277136e068494a91d310fe0fa45eb8bd90f362f522e1c0c306b5)) (q (ReplayFast.packedGroup 6 0x1404281848705f219bc40e835d06fa01dc189801f005a009c0188efb28ce0d2c4fd811704be13aa070c077062612640708f1702aa08ae098822b00ee0c4c728422b88820e8c03b814306260c34770836b1d61038624c83c300ee04dc1bf83131df63c3c9c08e15028204c46ab8e512432110499180bd236101fe03f8077026e09bc15380e1045617fc51982b70cf61ae215bc07f04de0ddc1538077026e08ac2ff8a3301760c4c01382b7016a0b76592891a856f01fc137836f06ee0f541538077026e08ac2ff8a3301760c4c4d69323003e009c70c8088854f01dc5a1426f8bea2be2070c07f01c2165421c40e1862a0ddc03f837f0c2a428c8ad843104de0384149d14d123509be03b83131e3108ae21c807f80fe26b20e2c07706263c4a0aac0770fc1044603b83131df501fe03b83131df60dbc189837707aa4c8c03f801f004e022403b81370222176c2ff86bc82230c4c03b8c031466071c03b831301763c649e38cfc817f01dc1898f06817701dc09b8677214501fe5a0807780ee02ec03f808704dd01fe03b826f017601dc03f81550d7a4fe4216842b038a0c5c35c83150bfe3fac1e1869305262734231885f02220a5c48e84a70352279c05f89690f8617b407d822b0ead0a4e03b807f145d071603b8a0082eb12649e4411180ee264205fc317062a0bbc1748a311fd625a205dc0bf00fe055403b86bd0bfe1ae41bf836f0176208488e847327d605d40888677146631140e28bb682eb01dc4644111862e13cc03b8a1f035e044403b815b814623ca088c0bf00fe01dc0aa86bd0bfe02ec410837f06de4474239838102ea15149f583130066007c4dc8a330c0e0444161815b1c6e345c3fd81dba24a2f820adc15b00ee35cc0e2c3f11399056e02485eb06de0e040ba807f00ee15140aa86930d8a46b440885cb09560fb47b28c431a5a1b344cd411180fe01dc0aa86b90d7a17fc9f5831306fe0dbc05d8821223a11cc05f89b9146619e418b83151fd61e8c0e2815a817f0c5c03f807702aa1ae418a86bd0bfe3fac05d882108560dfc1b7911d08e60e040ba854527d600cc00f80df26aa28cc30386790cee02fc0b781a1224a028c088815b052635f40ed8d72852702ec02286c5013a1b6c2e5808b00fe05541bf836f00ee02ec410911d08e60e040ba8545061a0a4c6288f6d1ed23d94626937b20d50a4e2e5807f02aa0dfc1b780770176208488e8473097a0a4c6238c43215e279a149c07f00ee076e3188a2e82b701fc0aa837f06de01dc05d8821223a11cc1c081750a8a3bc47778eed1dca3534779843d01160114a0c809c822301fc0aa80770176208488e89d312f6255c8d682c71a9902fe03f815500ee00c400f80f3056e1af205dc077068a09ba03bc07f02aa0dbc18b801f004e02ec0ad80bf00ee10b4214882103b6464c04484f3052604444ed88c1110a27ea149c01f004e02244688a4d13de20dc512411180fe0e041bf80bb108a07b42f780770baa28cc31280bf02b605541b78317003e009c21684291042076c8c9808909e60a4c153811105ae1e8a153c8d513e62214514429380ee02ec1f480bf108a05d4019801f01e2068c08888d514364f344a64111806602fc00f817503460c5c03f8155017601dc21681db06de464c279837f108a0ddc214848d10420a9c08888b1279a24aa088c033017e007c0ba81a32632171403f81550b06056c14b92990586170406281fe80ef01fc05d884502aa01dc0ed842b0d260a4c08882dd14190a4e03f83170176211414982eb09f602fc381411180fe055418b80bb108a056c03b831303b60d6c21581ed0bde17fc519829305d613cc2a884fb0b9a181c03980bf0d260444336899d11aa087c4914111903a207c1be87bf02220fc425142eb911e289451489c924ae27ea149c07f01760dfc422837700ee076c215848d06de11cc17582930b9a3d8a175c07f017621140aa807703b610ac3498a0d13860b7650489db23f6221a149c07f052625ec2318998852707b405d85ef00fe055403b81db0bfe28cc303842b02b6211414b829308c60fc451e89ef225a03ec9fa429382b60a5c0f680bb0bde01fc0aa807703b617fc519860706fe21141bb842b091a0d144eb89d3137e03ec23c8fcf27ea3d4419c91b680ef01fc0aa837f06de11cc05f815b02ea00cc00f802707a6160c4108089098a1d541498463138e22e403b8cf521ee449498c40bf80fe02ec42280bf04ae076c218837f062a031c818921085273cac063834919e1095e1e98b5e817f02ec1bf884506ee10a4246842d10420c5c46380bf145227cc19a85cd1e6502fe03f80bb085a076c1e181ed0bde1754519860708520c5c46381550d2602fc4c589fb13c60bbc23c88190ce102fe03f815501760dfc4228377085212341c081ed0bde1754519862506de10b40ed9193104217347b58f330aa60d2419a8cf3121a02fc84e415b80fe055405d884506fe0c5c1bb815b07a6160441084f304ae2144434885908521234149884c84af056c1e9817504ad0a9e4ef8a0f05270cd423c8f3282b701fc05d884506fe0dbc1bb81db085610b4432885110d2123442684731092118c23c8f62817707b40ba807f02aa1a4c18b8313062a02ec1e98b5f06b601cc35b85f1175a0a4c15382eb1092218442188551062216414c82dd0c72201441d87270bc6) (q (ReplayFast.packedGroup 6 0x9c00f8077026e02c42f78317062a514c3208146803f00b40588077026e1acc2f7838106de0c5c18a8549017619040588077026e1ab435990a322b600b403f83130066007c07181a1010e06c41498f1881c702c403b8233062649ec1dc8ee0817701dc189801f180e2f9451d88ec805b02c42e882330bde01dc09b8df50c7a045c29f83370771009e05885ef00fe01dc09b838106fe0c4c1bb80270462175c519802d07a61ac4312842b091a02ec78b857d0ede038c07ac973016201fc215842d00ee04dc34986b481c70dfc1bb848d070208c405885ef0bae28cc31282a300fe0d1403b836f0626153416a82551e22038a05dc0b100fe095c28f83f505be02ea071c5cd1e0a473c6aa40bb816200cc16b8ddc816f0f4c2c3402d804e08c405885ef0bae28cc303807f00ee04dc1bf836f062e0c4c18a842d085611cc35c863501763fac279802d0bda3bec6008f191e1e3c4c1d58417083202dc4fd895f09d2139c07140b780ee0c4c77d807f093211ec7838359018a03046678d571b7e018401c908c805b0dfc1b7847300ee0c4c4f789bf0e9a276a013c027016201fc01683d327f201cc21580f4805b02c403f842b13cd009e058807f00ee04dc18980b700e60d6c1e9842d0bfe00c40588077026e0c4c03f80730bfe0d6c1e98d151bea00cc00f80c1004e00b40d193c11185009e03f831306b602c41e9802700ee0e041bb81b10aea0b72018c317062a01dc09b86b91fd623cc018837f01460b6a05bc415016e03d607a807f016201dc09b83d3062610b41c0837f0d6207b42f785ff146618941b7847306ee123412b82d925ee2d645b1854d10fe16747428e89093223aa07ac07f01620f4c03b81370d620dfc1bb848d006201fc0588077003e0c4c21680f306fe0dbc2398f071e263bec7878e151dc20e8424c92430202170205bc0b100fe10b403b885f12860fdc4e6402d8066007c0d18abf17c1009e05885ef00ee04dc18b801f005a009c018915b28ce13cc13d867701e902c603f80b706b202c2070c7d31d6102c605880e1016d04060518d5681c301dc18980bf818a355a058c11101620c4c03b8cce816301fc058834500ee04dc1bf831300c2271436d877d244a49541a083a9082a071480a8f18816f02fc05b80b100fe0d1403b831302220e846ab91a92042485a05bc07706263bec03f831306b60e84058807f068a01dc18980b71b7e44048bc40b180ee0c4c0588f1701c2043c03f8077026e1a4c1c083170626040447b88fb04562f0483285bd0bc2227c1ad84df035e0a74954807302de218a080c0e100fe01dc09b831302020f4c2be85351e323c1c03f834500ee0e0418991f5023e1e5c5f086dd0e5e3c446ab8b6b1d61047e03f834500ee0c4c8fa87970e5e49a47584101821e0dbc1c080e102021512070c10f046201dc09b831302aa0382087c0e1021e01dc09b811f054e46aca29411f80ee04dc328807f07a61d12087c07f068a01dc189810f0146090c1e98f071df64a046ab410f821e037c03b81370d2623dc46d88fb2112216a087c07f00ee0c4c070815b07a6095c0878e150146236c11592f7106a4964072811e82b701dc09b86bd01c201dc09b86510c92193c0ad837f062e0c54018814b0c423fac09440e184be02c607080b100fe147c10d8313062e3f4401886cf003e0f4c07980a3021f01fc1a2807706263c1c77d8e152432355a070c51f016228b447987b3128601dc09b86930626043c26e816f215a213a058c077026e1a4c0708a2d142616fc25580b109921edc9cc40b181c223cc058851f03ed038603f825707a602c428f834500ee0c4c77d8f0706b6161c07e8551079203843ca8f971f3a33f20a3c07f028e07ea058c0b102f20b8c479417980ee04dc18b8313062a07b4602864081630b0c03f8077026e1a4c0ed824304ae09bc07081cb02f201fc12b816f0a3e01dc09b869305320a143fe87ff0f9a1d6449287b90162230c46888a50fce06a41338faf228e2352058c077026e1a4c0d787ef09d613bc4168a19122623b42c885970a0218dc29187db1f8a4aec969921d1fea286c05889608397076c121826f00fe095c1618077026e1a4c50a88cd132a23dc3f781cb22de1f5c16a86ff0ad625aa070c2b501c2233215ac077026e1a4c15a8179930e05e445842b5836a01dc09b8693043e0a6446193db0f4a1f9a142c077026e1a4c15a84e10bf109be121807f07a6147c2a8858683b7090c03f82570066007c0ed425f80ee395a115c077026e0e041b783130a3e431c2a685f302a9086e03f825705f905566029452822f01dc09b865106262fb45f7945281eb17fc51940e1843e265203fc07f03da01dc09b837f0626007c013837701c21fcc4db811701862d6c0448d5702aa080408b80bd01ea038403f8077026e0e0418b8313003e009c6df820b01123c64463857d1a6105560e392fd1f962f8208bc55501eb03d403f40e181c201fc03b83131e0e03d603b81370626160406380c1018a3c646678dbf08ca355a070c0e1038a105403f8437108a1732070c07706263c4c1e1831501c226944ed842505020a1407a855100ee0c4c99180bd1b7e086c105891081eb01fc03b8137062603d478b857d1e3103d6070831513b610944288887050a03d441589a5074601dc09b8693061a08ac1e581550f2e1e5421e87510f1a) (ReplayFast.packedGroup 6 0x4e471b415b82720e8409f80b90186056c2ab8c8682b70e842ab843f18e632340ba825704be325c64e81e5193d012e2618e6b0096130c0ad84c702e602e46d241bf8196023c0b082ab0d861c2c51b41738622023c030821b1795056e26384c902b6032c04780610622086c0df91bb007e01841888321098a00540b986e706b11326065829a898f04e471744c58f2e2f2a261c0ff0095058e05c81628537019c14d404b8172012c0618c7e82c704e46c5404b8186012a0acc04904ae019c0468311207a1ba43758773002a1e048dc832102c2058c3c59178809733c409c804b02b106a601f91bb207a48b419086eb1f2e172c36b87810f2a06a48d0422f9d622f8495b8dbe81ff00fc7e481cd02f1012e81e804b0dd2461c644404b82c2012c033808d062240f41c086e90dd63e5c286850f0ee600543c0879520a60c7c11791eb224e2d7407f44a78ee2414a0acc3a102b2322c65583f128dd05660ac91bb20a505666f98bab04ae056425344c181723762258d0dd1d610cd605c8de0845740f476d415597c2019c19a822b09624adc0aa8cf689633b6ca268cbe866b019c1d0849f078e0cd43ca905f197d08ae11592b7207a33e47cb81e50f2a449c679422b8aa2023465f8edd045607948938ed4894f06fc1acc03f23760d620e5c3bb0395128e0f284650cc106c61d083c90f2a1df48b18b810f321b5c3cb8773007e475c7e480fb03a206c224dd2ef224d121e318934b13a911961dd84648907114416b41c38386200a0dcc03f17023f240e681b888f70d141e644798f2a3e5c230d03d1a85070e18883a10f2e437428289311f4a3f7c31784610f2a1df43cb87730e5e4b2c91681c288e34b14767446d9b2a033c727446588a2146c16b445587de4c220dcc03f06960e847e481af0371106610290dd08fe3422202c6271e210fe66ab8e9518d508ce1198d4287030e0481e43f78a2641620adc03f02b63f221fac64f27d62412119c3a104650bb628a82ec87a30d6c21843c59d623a5465f43b999ee3a5478c4335866a43aa1cfcc7f1d2a36fa1c4c65508090e1e25d93a08703080c80286e886ff084c2b94377a07a3b6219dc5eb0bda0cea1b7c3bb234e26da1acd22d064200cc8fc86d286730f0c06793b91bb50cde75282571b490cd688483cc86670eec8d283239f720b5a18ec72f24d2350a18bc72f24d234fa18ac08f21f10c4e1ab867d0ff24fec228844f214d06261008fe6803f007c0c440d7803e035a157c01f055d0c3600f83d08377007c0dd4107803e041a185c01f1f790bf600f8fb085eb007c54542ef803e3122176c01f17790bae00f923285d3007c4cf42df803e185a16ec01f225d0b6e00f90ee85b3007c4ac42d7803e0e2216ac01f1ee500d600f8034856f13fc04583a122fa027415ac99b0fc61b6a153c35720e904de00f854d0c2e04da14ec1f50a910a6e8cb9060801f080c00742999faa47d212bc3a704ad0a5695d87da824f082c89b400f855611040a890910dd21c24397800f024d0a4e285820b011a4d043648fc50e5e1bbc3a787370fd2436c7da9091088a0894935855b029e49fc1839230850b0c1c564427b8dd240f2137c1f1170d099e31885fa84cb00243ca41e58a26079212fc62d093e268c8f441e58afa39ca0bac15102e9003e00781e484af245c885826484ab007c1ca94368487188c15f40118022494a119d2690f3e0992092c50b087e0aac0928f1a845b18ac93a8802845700f403083110f2a047c0acc79502b21df42f592ca843700f43cb87950f321dcc36b8321063e01f40b98e80839f0e54881920682b3023401e806107420d2c18887970f2a1e647cb877d0dae3e7487092cb22c601f40da82f70206073c38c87570e2a1f5c27584ad0ea245fc21f8158841b4fdc37d41f7807600520edc499274d072e33e866a838b0e1c1b9864a838712aca12911e837b15f473e41b9a5be4c3461c41b19fc24b7a0d4c1c9286905e601f83a106962f2c7e492df18722e043ca87990b960fc4255877d0dae131c8b18fa30f9603ec14d937882b70e841a58bcb25be30e45c087950f32172c25581af0efa1b5c2638f790c663e8c3e280fb0f81055610693a91fe5051e10281cd0e5904de0d0819f02d6178c2dc411f845a08bc35f4117837221d2088cebd20ed043e2ef8fa082030fa491f40f589fe3e42071c01f21a22a2c27140bb8542065497940b1803e06f40e1803480ff007c17f81ba80ef007c4ec93b30d1d00ce1a58fac8063174c204923e805b022c91a9190804f0e2c1a99192803f01dc09b807f0162007c35986b1085a03d4016401f803e16ec013851f1bea00cc509402d803e00b450c85cb13a500b600f85c701c5009e00f85bb016217bc03f8077026e0c4c01380bb085a10ac0168635146608c46038d15006100b603b802701760e041b78313005a3c52071c5c5138d02ee05885ef00fe01dc09b837f06260ddc356842b091a2ffca298f14805b00b42a24027804e02c403b81370d5a01fc21585cc804f00b403b838106de0c4c013402d816200b400f85bb00fe37d468a8077026e10b430190bd006100ce00f80b100fe172c21689cc803f02c403b8137003e00cc35989908067007c4cc80b100fe01dc1bf836f062610b4239897b0e9a260a00fc01f052a0a5c418807f04ae217a013c5451e2d007e03b83131806)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35fa0cdcbe10066066c5f0801d0066341c6bf8917063a1ba20aac041177d00760d8801d17c205546df9073017a333a00ec1b102aa2f8400e8e9508060e4402183a120e60e7c5bc8b7704ca33d4185844b0892432c8f28345177d099689586e30806010c5df834523ca12ec89183c4803b099400e835700a207cc05e8de1175237641c9946921523f1c1f483fd1b164b248658ddf0d060eec8738492803b09940f98be120e600cc1d08c7f19e233d413383450039099e04a8513077e41e45bc8be122561b743cb80431282449c24f8cf319f24a8c60993c32369007604a8513077e41e421d839320e62de489586e11f82099c67992a3136a0abc1948017003a40a41f4933f097211ac2b1904884cf44ac36e92f884cb0e845f0804304ca45f489586e312c61b6c18880bd1bb2097c6d7426597c2010c1d0917d22561b8c4b186db20e60c446788cbf04bf022c28290c91fbd06c60aa80331a0e2f840cdc0bd257e31aa0aacbe102aa066c839912b0db63e5c81e83c483372f840aa803307f200f40cd415582aa06c45f0912b0db63e5c81e8ece845f1a94113421b8db63f320f1c4990742490a0d8c1550362078c5f0912b0db63e5c81e8eb107422f8489586db1f2e40f40fb821b1f2e019c05682011daa08bc76e823b8a26272a117c3571ede08ec116421b87422f8489586db1f2e40f40fb8043177e0d1410d422d8cfa062210dc51f04760e8476a81890cfa3b720fbc043093e516a0f1c15509322f84021945a82ab00cc6b981b100ce02340198311037e07cc5f08d7d1aae078c6bc839305fa348c0288b9d06ae42a47e389b51a2e12ec01080cb008e350c0aa947683c700cc23c924082e7126421e808d07420f1c24d87970f2a1ebc7cb903d02e6182c23441bf8066048e0918d428313019c7cb877d031202b2080c49f07961e5c38685cf097604020d9c03318d506c61e18033007702940644033818600ec1a3834b199e0d14958803282eb24c47ef404b8dde080c7f84033806604b402540338066030c0d8412380ce14141d08fff27ba40f422f89368067030c019812302e900ce09680328247030c0d9812300760d141a5907519e906ce0618123027e0e54049803b068a0d2c483921b16f2332c5bb84bb099e099c814843d19e602e42328c7f25d233da0d8c34b19e106a61a38cfc82eb0f0c9914163887a12644d1924082b302f46c54155838e4a7a091c0c300760d2c0ba803b069604e464c812d195204fc5f08cbf0246332a01dc12d0282012a00ad2bf00760052025c0c30095046623288d8809700cc735804b0066055408c8159007700ec0308505011e0e84188880303521e5c3ca8799170248bc2208445088624c43be811f0dae17ac2558fdf22c601ec2e28fa882b34b140ac411980663b3a00ac03b00c2032c04783a10622200c3cb87950f322e0400a877d0dae458c03d80fb0231055609c83a10622325440187970f2a04fc3978e0d1c0614140d492c52682166c116843b1b1238c471687f71c65012e0198e6b00663b3c2638f65009600cc0aa84c082b302e463e41558196023c67882350076019c188903d0dd21bac00a86d702be01f40e3826f17c1048e023831100ce0e041b481be823312bc0d9808f0622446436087a90fae13ac27f8b75268a110c20d404b80963c3c019c1550066012c08c80b91b2e0e8403391d11c8d04660ac83a1019610fc1888119035204fc778925102461bb481e8334823304640b14159827e030c05c83a1062206c48e6843f0f5e0c5427e815883630e847588dbf0196023c1888067248e1ba43848315187a49440f181f7198d05e605e8d9682ab05e40aa80b91b2d06a686e91cc82f300cc0aa80c302c62f84065808f008e058422b8175817231fa0b1c0b91b5d055606181550096058c7238ca9046a2f820aac0330186055408c92c5207a1bac36b81748233046476c417599ea468c5f041199d3210fc033812707420c4408c41739f2e1df47ce9179040e12b4275835d0a2104661e491370f2e1e5410382090f5e1c2418a877d202230f4281850122f247ac27587cf0faa1d6c3d582b3023245c20b1c0a5045e333a0acd04509aa0fa48198f10806700cc0b181391bde04e4025843f02e6056471b41738272385404683a10622411426a83e91c0e40f437487af0ea211ac27e84048067030c09c83a119320f243cc86d700662f820adc265224d05669628e06822b144c23283bb0a9a0b5c1708657089e50040d2404b82b60564025851f06320f0c08a846d258a391208ac51f0786033c6ec8257022a05bc1d080490196019c047831102e5045609c811482b705647358159009604e428f83c3019e056c0bc8175067236920bcc51f0786033c2a88509066d05d603383a10092032c0478311277205ce9628bcb226e4b7c61c87970f2a081c25e91f9002a3e5c3be93c90d8241848f587ad0231056e9dc8dfa82b30e842ab81391bde012c0ac8311053206c20acc04b0a3e04e41e180cf02b2030c6394159809605d40338311053210fc28f813907420f0c7ff8bcb226e1e5c3ca8201062a1df427e833f09ca38146988e088097012c0ad8159017237640b781a91d9d056609c815b02e602e40618c7d194e032c0ac8cbc82e7030c64a415b8096056c0b7817882b704e41d0815b02e6155c6f8417382e60dec09f8ef082e7) (ReplayFast.packedGroup 6 0x2f47d68ce6826f0efc289809520f210ec618939b054e411409b8e2707d207bc7e681551dd50fe600a8f490afa147c2a88f07008a204471380bd19ce0d6c030906917c202748d685b7211e1b6c36f83e907de072425d877d0dae497c7bc84a9273a0d021fbc6a508d50ee60728a4082ab1b843168996826f0e4c1df809509aa144c2a682df208a0ff402d902902aa04da1cfc2ab059d0de60438928828b176c80c81450825034e06a80d308b10d2e84184a6868f4b9c2ba425f868e097c06281ba868f097c683431d82d6015c04a82ad26ae03ac0d142b785be1982154d3c119cd099e9e08c6a84bf02e40608257802a35aa116c30b055e0de20ddc0151ba10556818886702d612e42788fd30349007613f88750e95005600a880b0039048e6588cbc803b00740918257272e00740aa812304ae08b40dd8345002a32fc2058505092a12ec4b6809e845b05541168cbf06220e8400a8155037641343cb86e312c61b6c678825f079508b600a8fcd045906ee00e812304ae0d1483a81ba84af4a0400a422d82aa3262091c123045a0d2c49e422d8246271400a41e387c610920ddc15519e905664a58cbc8247048c0ac41b983762f420accccf02ab056400a934d02aa01cc05e81b920a204f476741b9873e37620acc155074200540d9934d0622027c37186db0dba02f44b1879707964b54920825f005a3ac409d9003037e3bd47778ef306e608b46db4155802a027c0ac826707421b743cb8155003a06e400a90511d2a3b3c1d08015013e1b743cb86db20a2099c0f192d51db60e8476e8ed50ff219f40e1c383031106fe04f86e11f821b8c4b1825704c906e65db8bbb1c7206e496a92411c760c4c71a41b99d2a38ba0acc1550742005404f86dd0f2e473c1a281591d2a005402081b30742007405e9331174a37640f182b725aa377c6f183131bc905560d980150742055465881231d6106a636e872f16d505560d4801507422f1c0aa8e14824f00741538126836706e409381b3002a414476c41b9824e06cc05e8de083670a9c00e413392963b62093c133024e32b400a4133824e4dd400a412799fa048e9a6801481ff07bc956403383de0c7200ac12301fe049c0d9801517961e541a3877d23d6105467f92c5006635041a38bcb0f2a1df48f585ed1f2e43848bc879700ce44dc103808d00660e841889061082e12043a88b971a4634b4099932f25bd06ce07f8551036606e400ac0150066355a0d9c1b3068e2f2c3ca8123024e019c0198f97037e40f483081311a3906ce1548122824f049c28f801500660f0c0e14127824e00cc00a80ff0aa206ca19ac3970afa0fda0f2c40f00b647cc98f8400837f03fc0198f970efa40f48f5841519fe350200ac1e5037e048c098834b0066348c09e80151a2d07960918319055106fe091801d006641746be41b18d06234a0b9c49926a5048e0198d73036206fc019812301fe00cc6be834b0aa200cc1d08d43207a3e5c0b987951af24b540f28d80837f00cc6b98335037e06c219ac033077206c46b98033080a0e841e487951f2e40f46a283a107921e543be917909ca47ac20a8f9721c23e74100903d0f3a1e4407f803307f2343c09d8d37080e352424f926f0cd2121419a8d40880f3e5c03381e51a8241840958d1c880b0f0ca0543f980660e841e487970f2a1dcc7cb9053207a34e21dcc033003a31ac6be8065066d0e1e341902c8387341c0678d568363049c0d880331ae603fc2a8801d02de00cc0e18d4284af0e1c99c4233822e1d24a3b41b1806635f40f98127036203fc2a88033036706e46ab41b1824e00cc6838d7301fe0074822840907fa0e4c26a8033173a0d2c00e8033170213941ac83e90b720abc3cd8d78824f08cc0d940ff806635fc07f83b9003a00cc0d88d0700ce095c9cb8126877300cc1dc8d7d024635ca1dcc1b10066341a0d8c03307420c4405e81b3069635f440187970f3a1e543f6877d22c610546a184191af20ef41dc40ff836203fc1fc8061069600cc0938d0687f30fe412bc0331a0e095c6ab43f9803a00cc26a833718d50f1e00d91ee878b145c24143b98a1608145e4855b08764e221acc515263d03fe1ac80331afe03fc6b9803307860074039905d1aae0d6c01f834b074247d461c879507d21df461f916281ff00cc6a180910696142c24d8d790a3e00741d0831101fe47d46ab879720ea411418a8427080d0e060d290311fa50d7628590b486b302f40d942b385664682058c0b128cd0cfe865832886730bd42d590b6866f0e4c59143358776125c1c1857a863b15f491042b3838e07f2154c03307f10a6625d895284573f8c2ba409b83fa0bd200ecbe1045600741a39139013600cc0dc8c6b003a2f2c3ca8f97013600cc230809b046700cc05e8d06845700cc00e823301370e8404d801c833745fc97c401d83362f8489586e30d920074934822b1d6109be9c98438803b007478c822b83362f84115912b0db63e5c48b86e30d9249a48398cbf017a36ba115c19b17c241cc00e822b07723d9a115d07319ee44ac36e87970db63e547cb83a125aa3dc41378f6d072601446298c5506ae400ca348fc71c720fa481583fd21964b2431e8f6b21ce19e431282a9187a39c4122822b1bc509be1d0912b0db61b8c4b18043062245f412f8eda84cf413c48b42658c624ec44d341b18066)) (q (ReplayFast.packedGroup 6 0xb24598425584aa3baa26ec3e107ba10ca26ccabd14962b6c6768a6c89a31e8c35e44c794a629cc6768b1a898b2c245858a71160e495c58244c395ca2b8c3518ac888df11bc253c49d093e3d8a244cb2d21d22d2c34c8b2885970b2c5868b188597122416582c91621122657f82c71601007e2a2854706ea007a237c4451dd5115ea3682130aed11166b584891e0d095612a91ad1e261e6c78742559af21e6c6b9421da062077c7c1821c83b712ec34541bd96922d1434e8b2682f70e8c0ed413595762b941658ac8804300842534055837a390a010cbe102f601540a4802100f2336c03c817b00aa024c17a8255026a3b947998e591b8e003c75d413582f604d402a425582f60e6c185805508ae090c010807903ba147c0f98c211dca3aec72c825505560734222405597c2015403c802119b501560bd851f03e61314049846f004201e4261805509a230844da8345098d134603c846f1b8d131e95b8eba898b11bc0bd802100f213120b9c173224d131679584c3090600f475d84c50976371c02f81cd257a491a262d207120e0fa41a2879b256e3712261d3231d764adc6e344c192e24a3415d44af8d12124224bc6a5058e3bd223dc307009511be05c817a88d30584101903a82f705ec25341bd9b5a0024762417b97c2008403c8cdb092e05ec1cb851f03e6008403c8469068a0d349918979184206f470d84030672479479984d1099627c4185846f1b8d11a6234847a837b3bec61081bd1e7d11ee0bd807908f60ca46e3447b80f2025417a8f3288d30e8c01e8bbe82f705ec5f0432980be41c214ed0cb1f5505ee0bd80791e5505ee24b8021098205ec18c834d09860a7424f802100f23ccc0ee835b1e7e07342348a7e853b0084260817b069a0c640ee835b039a2a720bdc4af092e147c0f9807902f60ca424f829c88d311a40fa429d812a144c77d8c211e663cfc1c992a30afa11a414e4329877e025428f81f300f2144c77d8c211e660e4c83c912b254610ec36e90350f2e386c8c583e908f60ca20bdc4970042130403c817a898712641d18043128105ee24c83a300863bec1c981cd22561b8c4a08723068a42a470d849b07d20ca425d8f8b01ca05ea260c07919b512be01080c8895b054424c910c894f01e479044a39d2a356a010c0bd01860082244cf491eb61ed47a844859ba23d447328151140d119e21e916a881f484c8af409b9ca6425470b402180f23c8423380790042357c77d8079028601148af86e312fa371c772840f1e7e0c1ca2d8227093a071c04d8f3288cf01e479080790042357c77d8be100f2371c79583a703ee44ac79f86db0afa1e3423384690ca23ccc35c8499087a19a4244812f23b1119e03c81f71e7e44ac36e879708ce17dc75d804504062ec472c8f7502563ccc70d83f10935119e2be80450a2620448938e1b1e6604ac234871f1cb23b941008bb11d75008674a80208467126421e89e52481008603c8f2100f23cac28f81f300a2144c23383bb06ae0cdca3484cb04664cc481489b50d0600842bd88cb28ed119e03c80510726125c1ab900328d20fa4233848489374b2470d4467a2561b847e08f33093210f4233449780f2357a242cdf725923a3a241c3a3074e3712160c05106ae0ff4a34403383de144c019857d0ca219ac172867705810ce61cb833882e71e5c3d7817288f343046a9446d808a2ec211ed2f1003a1a3c335417f9a52036401a4111847a44ac0bf81110dbd11a62be8651275511862a182df0fe1115e1cb844d061511561f88d8688970ea4a1443f9808601046fc437b85360024001904684af11041fc407984ae050403c425786f6095a222d32306b62a4a20cc0c31ad510165f08043002a22d4763437b8832101403c80151d2a0dec783442f872e15145a7847288372e844a58be286f70dec0dd4419817a101220bc3970616112c19a857d099a134ca2e440f83ea1cd2203c34520e1101603c813d080a02640644405872e0054185843b089a389c0a18eeb1cca3b1c1fcc2ab15710fbe8d690670d8a115480e4333a41216da15bc3ed07e61f1a12fc465066505561c98513203e15242a6857d056d01e60aa8079002a097c1f78be11d8e005411a80c319cd0fbe00a807904be055409f80930726144c83a84d5208a4e6c1a28f110812389c251812d1d8e3d44a318e6484bf01e400a825720a23b1a0aac079002a055412b825f1e0d0dee00a825f92963b1a0aac0151e923c1c09f80c3027204b477593231c4e0dec732404b8096491a03cc07904be005418883ef068a101485490751ba2389c5f0815500823f3467382a90dbe018436b83f9030110161f7801508024c8a1f7c07904be00546e883ef02aa339c030840520e22f82202c25f002a339c01c8dd1077e144c04a907908760e4c7a4807909aa41142a283e9013a189c217415580a20d5c19b946907fa05521f7c51f04be00547a485511e0e01142028ce706b60184834809d235a16dc84786db07d20fbc0e4877d1ef230fc1a04405802a100605e8dd082ab0e4c28983bf06164e3c8d2866b0c3e439c8668458826f03ac00f407984be00541888137068a37440aa8be1008644ac36f86d7017a339c99182a900c201e48548e2707f31c847634155802a374409b834520ea02f499141378afa07b412f80151e9237447ad83f9026e2f8489586df0dae) (ReplayFast.packedGroup 6 0x36c06aca751aba35646ad8d0302b6347a069c34500db01b435e40b580d615f42a384bb0a260084a35873500f2154a04dc7a30546035469482ee80db180c8ca406b816a030c03580bd016901ae03c8f3f004201b482e806d01ba04c403c856b00d60d14082406b81ba144c03c8021016a01b404d80d303de30942b58397060e0654423854500d6159416c82eb08920a047d94105813e076436d8f1f1b820024729406b908e013c2ab8555087210dc1fd8425020a09d4140806b05aa46520cac397095206545cf8345013e1b8c4be82251446076624191ce832b013c0418183116e0de42d385d5084a0414a06847281bb01b41cb851300f2008404d80d30a8a07bc772830701ba12242b3830700f2289c57a40dd80da02d401084a90596138c25481ef0596260406e85a302620afa06ec4a90bde07bc0278513116e22bc8fb83c704e609c404480b126ae04c4109842b085a0ae49f8857a81a707bc26981990a6a064c79f80dd184a0c1c0698b3109c61a5c59940dd9e7e50ac457827304e22a8c5938213043e2bea04dc51300f201b41cb80210a9a3cfc05a809b09ea03740a18c25060e2b3c3508acc81bb0e5c289854d09a6133489a85ef13e211cc16c842d03b1026e289807900da0e5c010854d1e7e134c26691350136211c24485f113e20b6204dc51300f20e5c010854d1e7e134c26691350bde4b844f881fd05b20372036c0b50186026c03680b5066e01e42728020826b144c2a28b5706da15c422b946d09ee09c42d288ae813702d405e809a81bb2b9c564869915c9026e03685130a9a0e4c01080b500f203742719409009e026c0418135156a4efc772409b9e7e09540cf84a91e7e04ec09784c3094e356478f809b1b81037603c80dd1e7d04d60c285930069037605a8021009e01b445580dd15dd03be01a83e307be10d206ec0790a2615341c992f5004205bc25484f1034a175425b87eb0af6084c26c82fb156a4efc76f8d4b1dc63bbc2338e0a80db008426a807909ca01b2069c30709bd01b605a80bd00d901de43a82e480db01e401084bb09aa134c09a84e3051617c426680b5009e0f842a7819500da021407791351e7e15940fe807705b20bbc140868520da0f9406980dc81df008403c84d50976138c2a7818d09a60a2c266851306da0dd4299801d05de1a3c1f185b1086603bc193406d804201e426a84bb026a138c05a84d305160f842a78195099a01b489a85670a1a0f7416c406d80421334027808900da1d2417243e18042134c26a84cd009e01e41a28f3f07ba0f840ca93bf156a16421f0c08903fa01b43a482e505b244d21eec5f10c3e16e41f083dd08690b96289836d0a660d1a145c4a9115e144417285910a9d04d603c8135051614d45ab8f3e851701e479f8aef026b008426985130e8622bc1398271026a14d43358573077e084a09ac0790976008426a84d3115e16541a284a9085a02d4043804f22ae480c2cb828b02de147c274850f09b204d2274c2c309b213a22cbcf311aca3c0447a8e208b2b008426a80791e7e16540f782548b2b01e401080b503b2163a2c9c3e306f116462fb8ede87c70f8c2a5458f95de3cfa2bccd5f1e563bec47a8e1a8aab476c5fd437f8a260db4299866a83b3134c027874309524b84457827304e202240128069033a14d41bf40b580f2008405a905d0282044e7908d5f19b63ccc0898efa816b02d4010835b208a155428983930a8a0ff420481d91e22032418585790be2158430f931f0b7115e603c8f3f0aef15a4244456b9aba12746ac45699e42127c79540b5804241d428985551e2201e405a84e583de131e79f82559abe3cac7998efb0f6a3b9205ac25509c617c401085130aaa3c4406483bf03b2151c2b384c709ca02d443382a117a102d64fc80b4898f4efc12380b517a2219c4fc446f854213aa12ac02103b2158c03c85571e7d076601081d906b610b482241d98042144c2aa8f11019212a40ec82550ad6276212ac02104aa144c78880c9061614ec25484e3277e158c03c8b151dc9095625484f1033e168c433868e83b3008428985551e22158c03c81d91e4e359479c83a3239d076628980210aaa3c4406483bf0ad212a40f784c10ac601e412a85d508de0762262c2a509d511be0b784c51dca0b2c34f84c684ab008428985551e2203241df8569095207bc2608211116e47dc12a931f1f4e02d212ac8b70042144c2aa8f1101920efc2b484a903de1304108853b061641d42f7856320da052c8f883e904aa11bc16542118042144c78880c9077e17bc2a2857128da15dc1b884f7123a084418e83c70252052a260c1ef098214ec1858623057615ae43391f71f3d15a625484f1033e180427544c1877e144c2a3857128da07bc27b85af0981158e1a290752645155e03a855721d22c82172c24705c9155e59d8b390d2a2cda2aac0790976008426a85539e42336c7958f330ad23bea2a7c2e5156a143a2a5c107084914462548ab48a1f3bac6a58ee31dde3b7c02292ec8a1b238444d821f11ad1426300824b0bc913ee18580c8849f093c32b85e489b31364352869715a10886227822089eb00640158a17108d13ce6908d1323363412278c4a9116e067a277c12f0e2113ae433903103be3e0c0db857a89d32adc26c8ae725322b22272cab51dea309426144e18d362c8226fcb131606))) (q (q (ReplayFast.packedGroup 6 0x3cac0bd8e1a81af01e401080770a3e01ac00f80b50a72032479f80d7068a03b205ac0770042144c06e80b50a3e01e4035801f0042189c83a8345208a0fa482e8f2b1e4205cc79940dd87364c1205ac079016a02f408940b580ee008403c80c9010a07bc05a8f3e81af3c847998efb1abe120c4a340b59dca3c84799849d060e2c9a042c04f0a2640e42a48be713f20dd445580b1068d01de28f807900d6007c0108513099a134c298853d00ee0eec12f8095010a045c2ba81b7068d0216010851f00f201ac00f81530a7e144c298853d099a134c03b825f0056067425486051e7d01b603a806d037901de28f807900d6007c29f85311e423ccc79f849d15c101b634f8b1e80d707cc605401f803e01ac2be93aa80d703740358085010e144c00f83bb004201b403b854d050602140f78f1105fa01ac01081c700f224a421092fd0fea090c06b820104461ce404dc6dd013e357a03bc077004201ac042801f06e20eec4de87f5125a108497e408581360084036806b00f2144c7888077003e02d417e854d1e7e07bc0fe82f5020a02140fe80eb095e109c0a5813723e103ae1dd81fd05ae113c232828301d61584245931f086616e4206814a81d707f41dd8109078e03ac0a54109809e02c48ef89aa820b12a421691f1029502d6010806d00ee14ec0cf84a9072e01e479f85690985026e010806b00da144c05a801f07760a0c03c8f3f003e07f417a802120ea01b4035807901361a242bb40ed809e27e404440b589522e7a03bc0dd004201b42a385130a8a0e5c1c9837106ea007c1dd91a500d601dc34480b5010e01e4010851300da151479f801f077601ac1ba804f006612a42898545072e01e42b4942a81b7356424f8d5a816b013c04d818325fa041c247409b809e46545cf8249049612a4137843680ef01e409a8f3e80db01b4035807900ee14cc06d8f3f010e07f203bc06b003e0eec0108513234a19ac00e8683248a02d400f8021099a134c03c85130136150403b825e8137008400f8079226a0e5c1dd8513234a19ac341924507fe1334269809b09aa12ec2bc406d80da037605e806a80db01b429a8533004201e479f84f501b7008400f83bb00f2144c16b8c21044102d60c980dd06ea44d204dc51301260e6c12f406d8042007c1dd8513234a19ac3419245003a01ac04d80c300d9026e0eb92fd1a52108c06c810880db01e40358021003e0eec28991a5044201b42a082d700ef07f479f406d8776144c8d2801d09aa12ec89a8077072e01b4124857880db013c8ca406b803e0084289806b012a0bd4036835b072613549cd82fd0a9a3c440f7814a80db026c05a886700da007c03580db0a7603b418583bb0be2159c245945717a103b603c80210ac6007c035809505ea144c0368f11013602d406d81ef0a760bf4157814b0616113c0e383bb09d6131413b80ed267e01742ab8ce120de3592076c18f012a3e9c059931f05aa16e407685e481b7007c43383bb0a264bec9de80db08de0a842b38bd081b74bec0109151267e159c81640b5803e026c035806d016a14ec17e802103de0abc15f830b0a263c4483a809505ea01e406a933f2386035c156814a81af1a2418040d58402034e7728d5f1d763bec2368e58816b008403c819f13f212a499f85670b1d026e010806d003e01ac04a82f50ac601e42a381ef1e7e3b94795862d167901b60109075003e01ac04a82f50ac601e425d806d0a6608b45b68bfb181e305c613803f121501b603585130042133404a801f09a6097c1cd84bb004241d42b1807914ea357a035c0210a2601ac78880c880d701ac2998021003e0eec28980c901260b5c141822080d7008403581f1019101ae89a839b019100ce8fb83c7034602c40b48346803f007c05e8021006607bc035857d0a2601b42a2836d234a0dd48da801f009e4c9422b809b0cee447435e842b0bfe180c69480b501a6021c1e340d381d61e8a05ad357217d026e010803303e207bc035857d0a2601b42a2836d234a0dd419a801f009e026c0eb818325fa34a406b82db0295026e02786bd173e0a8c8ca406d80661504010818b09a6133400f804f00d615f428993eb00da02541df8069082e0c2c33580350c3e41b41f2845880db026c035857d27d600cc010818b09aa12ec00f804f03e201e4036911d0d7a1ae421586030cfe19dc6949245016a0f9406d910501a902d6a0683e680db0084019806b0afa4fac0c9801f009e1ae433f806c81370084035857d27d600cc0c9801f009e4c94069401f806601ac2be8513003e1f74433854506da087415286bc803f01ac2be8021006607c404d80c903de02d435e857d0a261cf49f585d70f461ae415681050cee420400f40b58afa1af4010807903e207bc2be8ee501920cd405a897105963c8479584991e65041698f856d1ef902d601081ef0982084204dc021006607c406483bf004213540198541097601ac2be93eb03e201e4289866b0cee491427d84490aa500ce019802100d615f42a391cb06ea144c40791a5003a0dfc33b9245016a02f403b809b0d7901de926807680670084035857d0a8e472c1ba8513101e469400e837f0cee491405a803301bb013c0eb818702fe4bf2019c021016a013c035857d0a26203c8d2854723960dfc33b801d07360dd425d946b0e6a01e405e80d3006606341238d29006a) (ReplayFast.packedGroup 6 0x56e16090cb066d055610281a913e9054e01f834d25bd051615b80e8826f1f448af41358f2a3e5c3cb86dd0416274208bc01f1eb1045677586930889044e24f917c821f10146e841099e9a0fc47154107837a041c353869f16a9041e0de8b330d362cba082c4f31ad103b679280ed1e1503be6b88ecd1bae252c78640ed9ade37544a58eca81d7005479f40e39dd6005477240d99ec2375c7668d7121ea3c3206ac41f21fd034e269824e81a311441c340b18bea043a043c3a10905020e1cb838880f3198c071403186ae00c203bc4cd06b101d6023872080db0a34949406b803e34c2034c5eb1a59013e046941a8067120c78f83b11b8100ae7948e550012370a010cd4b1b6a3bbc80d8e4a803f00cc041833700f2147c035801f0056144c010857d00660374036802100ee020c027851f00f201ac00f802b0c92193c2be85130bde1ab41538075012a0efc39e80690ae24bf405884b701b2041c0688413010e10c203ac0210a3e01e4035801f005619440198083054e1ab4289857d01ba01d41dd823b08ae08043f9845301a501d603c851f00d6007c015864f0a2600842be803301ba020c1538074810b10c492581e301e5020e03b8513004200ac2be803301ba147c03c806b003e193c2b1808501d601dc28f807900d600ac2be801f010a4c04041408590ce40c435682a5123a3e0c0db857280ef021405e80790a3e01ac00f802b0a2600842be803301ba01dc327856301aa03ae9cd86bb0cfa03aa06ac0790a3e01ac00f802b0a2600842be803301ba01dc036c64f0c4e4c0403640858066021406a833701050356015857d00ee4c02042c513004200ac2be803301ba032203bc0330a3e01e4035801f005619442be80210a2617bc3568077009e02141df873d28da15c425b84f703460c743d14085804200cc03b851f00f201ac00f802b0a2615f406e8651010a150c153808305fa035411d40b59f2e47546d581e91b21020e03c8513004200ac2be803301ba147c04140778a3e01e4035801f00561ab42f78513004215f401980dd0ca2193c2b180c9077e1cf4a36857109ee0c740758245029500ce010807700f2147c035801f005615f432785130396030c26a803280ef144c015857d0396147c03c806b003e008426a8076810701ac00f80778c9e01d6313806d9e423ccc77d8d5f1e5610f40229024806712ec2a9402b8a3e01e4035801f004201dc03683bb0056024c1cd81f105ea0f14948819f00ea41d40198087010501d601580c3004200ac03b806d01260bd428f807900d6007c1cd83bb078a4a4428982d7089e05140f8819f11120d6c21c403380b60e4c1dd811502a900ae036851f00f201ac00f802b05ea16ac79f402b80ea02f403a80210a3e01e4035801f00ee01b402780330a7214dc01580870a3e01e4035801f004201dc0368075009e00cc29c85370056222479f80ed0b5602d2076c3bb0a260a0a05ac53707760f1429c8021009e147c03c806b0872045480c402b8776144c0cf81a10bba0a0c015816b078a0c8a019c07500da0eec28f807900d6007c01085130066075405a81ef068e231c06bc5a50b5e198205ac07700ea00cc03680210a26445c1dd91a500f2147c03583bb0ade1fd497e40338042147c03c806b003e01dc03683bb00ea013c0428f3f03fa07bc2898461006501d603c80210ac601d2041c277050e077a03acf2119b63cfc6af856920c60f32036c0770a3e01e4035801f0c4e008428980b5111201b41cd81f100a6020c8229075202e0fa4043807510ce04fc89980d7060e044c56440d79dde3bac1198ee2810701b40a0802100da147c03c806b003e02d431380750106030c036408383e2035a03acf271e72058c798406d804201b482e802100da01e4082406d8a3e01e4035801f016a222403b802100ea020c79f80ed0a7202f4444856306b6219c899806c8107008428f807900d6007c05a80ef0a7203244448f3f0c0a06440c18083010e0b541f1843681df01e403b80750a3e01ac00f80b511123cfc076c3970a261524010851f00f201ac00f865b1dca0a1408983070be215942b088e1263e1ec203ac0790042139403a80bd0a3e01e4035801f00423cfc05a80d7911203b203ac079098e147c03c806b003e01d401080b5030a093432b80c9009e222479f85ab0106021c07740758042035c064804f00ee06940b5802b0a3e01e4035801f0c8a195c29b80b511123cfc0848565010e04d403a84e1022d04d604385550b720de41ed8438822f2cdc58e869d00e9042628f807900d6144c14182d709ba16e206bc0b500ee147c03c806b003e008428990390a920dd4064804f03aa035c08485dd0cc216bc30a84f70ae1042601080b5030a01e428f806b003e03240ea804f1112144c32b824d068e231c2da854b0826021c21a40d7a072144c0d284b7068d02d603b851f00f201ac00f80210a2602d429c819f0952035c822805b20ea2e1c01584b7026a045c170826b02aa185421383bf025a04246128a6702263ce209ac6430cb610440f28277289d045e010807901ae041683a8345273603aa06bc0790a3e01ac00f8627020a035a089c307159a1a6c5684109a21e29a2082c1411e423ccc0b18f2a81af008406b80770a3e01e4035801f016a14e40cf84a91e7e02f4076c56306b62b4c56b86a7158d03ae7908f331abe)) (q (ReplayFast.packedGroup 6 0xdcc0828031039622ba077c13b005602f4077839d02331fe41c2811881df03bc7934105809a0a8c15282368057030c01540f781962772000c20b0766142c0d4881b0dd20002015c04b005603da075c0eb1eb500ae1ab8393200602f400f851f26620f04015810503e600545e78d031a2235746b181271a3d04161c99003003e34145c98d6f04162f3c082402b803e0f04028835728d20fa41c990031d2a147c0d981f3002a2f3c04f86db0056126c79941b3985a007c1e0839320062f3c24241278196466207bc12701d603da093c0f702c6012c07b8127028604ec09781b3218200546888d5b1aba1b9468f41b3802a39647958f331c3611049f34127824e058e00a8efa824f058c00f851f03e60fd425d8131027a0c3c0d990c103d2049c6ae8d111a96347c0658dfd1a7507a668d8d4f1af63494024844106421dc47ca8a370556351a0d9c131027a049c72c8f331c36425405e8dc682c7058c0938d5e82c7007c3b7851f03663cac0228f33093245f207bc04b01ee35ac098813d017a121207bcf5101ee007c0b18f0b1aa63bdc7818e13062201049b68eae83bf245c6de4163803e02f4084cd6b1e42457c36d8f9702c646b40ef89170211077e22a8dce82c72dec48b8dd081ef3d44095801f017a04ec07b8d531dee39341bd8dbc81ef3bac07b8d051b9e364c6ea8bdf1b5903de6b5915f0db63e5c0048e53122e399a04dc43d09320842025c09b00963c5c07b814101ee050c0b141a58fd20d720b1c09b0096355c0d2809b009607a40c883a303f6058c478809f0db6077c5358ac308ee438c5958ea683bf07ec4b881df02c5091e4be87ed1f2e018a0f4c09b00963c1a0bcc0091fd902be01f80ae8097012c0bc824c83af00546e3417981ee05040bc41bb802a34ea0bcc0f7028606ec0258191019e05e468383a3280a31fa0bcc1bb009603dc0c880cf061e04c41d181791b6e11041b58dae8377012c0c881a504760114a08809d0db6002472341a5826203da025c04b1ead068e7138f21099239920cdc41b1815012e0cd80f70322068c0678dd1076235ac0a4804b1dd505d6a1187db0016435a025cce71d8e017c9dd898900961ba41638174834702645f9419b819e37440c883b1018607a46b541938376370207bc09b01ee064c78b41878416061a0c9c0f703263d92000c0011f69064e0c88193019e03dc0cd8de119ea0d3425691bb1cde414c0d1419b818606440c980cf01ee378424c843d1afa066c8b581a3825638da0cdcd7d081e39ba0c9cf5701ef026c07b8f0f033603dc0c8809b24821e5c21e849913fe0e8c25840f781ee033c0cd8193018633c46ec834d08e103de0cd8193032204fc1879241087a0e8c3cb90dd0f5e126475581a301ee381a0d1d1850256391a0cdc09b03363c1a0c1c30f03063fda0cdc1910336033c0d2419b8186064e0c9809b0322066c0d180151aa1068e00a81d71df1066e0c98191019e068c18780151ab6340c24c808d033634ea0d1c3a3008a0054123917c832706440c980cf049e068a135c183122d093e7a481930322457c18780cf01161b6c4fe935104d5064e0c9809b0322354c77b83a9017a093c6de426b887a4aec019879284bf32c4767425591ea0fc4804424f99623aba0c9c09b17e63c1a04dc09b0326093600a8f3a83af12640eb424980be1b6c7cb92471db1066e00a850527ba066c6e1409b81360504124424b802a3aea124c1930322026c00a82490172371c9ee8eba84930054123c4991e55090e99c8e91090d08ee00a8d5e845b0054251409b8322064c04d822d017a3a5400a8d5b1a0612649ee8d3a83af0e8c0eb4233802a37fa116c3a303ae02f474a8015074612646e1821d99623ada0ebd1650795058e0fd8ae08137064c0c8809b03ba00540b1814303fe282c5424163843a04ec0b1409b83ae29541a283a3002a0f2404d879682c70054795801524821e5c0b186dd0c62027c6a5421d802a3cac00a83a3093249043cb86dd043a318c9218c90843b27146af41d7802a3cac00a83a3093210f492089ff0f2e437475d41d5916a3b220c9c1931ead06f605e8dd320a23b220d2c1a519cd064e0c98141032604fc10e819103aa32ec66a8ce3037a0244282829483ab064c0c880b90349003621e85050d8e00349a341bd9dd6338c9b18cba834b3d246e881bd1d8d064e6b5821d0326075c0a1819103aa04f40d241d588062714371896300b647cc25d81d4834b324c7758131034a32920ebc191043a3d246738d6b1e42271436d808b26a24aea0c9c21d0322064c6738f2100c205047a480b903ad064e10e82a903ba064a10ec191018635ac05e8dd1076207a2108d249145507a66588ec683cb169c98541a39a0a356403381a283c71d24463864c8347068c6b341df94d611f457641a3834634120cec19d1acd07666b5812f0909075e6e886c71d8d07567d28ec6837b017c36341a58882396c55c419d833a373a0d1c6c71a79067e0068ff8833b32c4761419583f22b520c9c1f9150906467a880151e650636043818d1b89063e6e280871aba06366588eb88317463c8c4406389fe082c1d987e50e1e3ed447f891721b649ac2ac81af246e018c17c9036830f085c57d41858dc61b844b18fc10a4d060e378804e82ff19947eb84d7066105ee2828fdf04064c1c4cd41738c621cfa0b4c88928ed) (q (ReplayFast.packedGroup 6 0x199c57541158056058c015823b0056033c00a8dc7005600540228105a8223aea06cc6291f9a32843708369132d00ae061840101b235ac0158143020a001c0528115026b18a40ce4115814a05ec08a8fcd00821b844cd8fc11d5e0da412a819c822b05ec700402b9ad6001c349802b1dd60c1c315805508b611d4039809f0dc6258c4be87630f224dac2928529044e0894169850302ee06b4104828f03a61c94394872b124a1efc4048675094245243554109a1c61f6c7ef41058276001c775862b027a001c77583070d2601563338b30805704140158d6d1c5201040ea8f228057041401580070212045402a862b02863baa02ac13500aa34846b484c91ab1015609a80a51f9a05ec02a86da826b389468981791bd904560158131021302940ce4105827a00ac6b38f031e3a3d1c022809d00ce1b6c7cb90610256398206ccd6d1e123c8c02281d48057036401581a31ea100ae097802a81b304ec015408983f22baa015c45b022a001e06180068017005479e400781b2001c00f800b0056014400a80bd054e0d5c6b28dcd1e8a013474b402b817a005400f8f451aca3c04a328dcc801700ac06c80070a3e07cc00583570726014419684cb28d24cc41e7902880170364005823a80c70a4c69d404d841644ac7e586db038e3e5c044805d1f6900b623580e90592039a005c0d9000e007c05e800b005a00546dd8dcb22ce47d2016d1bd0f2e1b7409a801522be3bfa005c0d9002a001c00f80bd020a371c000824a800f036412680d9005a00ac0268015017a08b45c48d031aca0e9c0058d6309fe082c69d821727ba2464003845f27fd002e05e8d031eea347c21f8d3b0a0a080c7ff800b033d013606c802d009a00ac00a80bd00e63a540318dcd1b8636140df8fcd1b6a061436d812f1b963e546c891fd2022217420e898e80c700541d38cb11d820e9c6588e95002a3adc1d38cb100e606fc08480411f9a490c37186db0dbe1b844b1897d0fda3e5475e8fc103664b5c07381851f2e00540cd812f1786018c72e40e7887e032c8088c3d08d6039c0748adf05221d741be915283670fa42318d0112a5066e00a8ee917e2182498a41859f9a0d5c33e93ab0c4e4fec0c24109874e32c4119402d81b2093406c80151abe036400a802d1e82036400a80bd01fa371c6588eba805b013406c802d002a387477e8d61241a2042016c0d9017a00b400a8108805b00ac06c80bd002a357c00a819b013e1b8c36d86dd12c625f43f687971b8e3e5c00a83a7237a0f2c0168bf717f2018c77f402d861e00b49c3419b802a4eac313809f0dc61b844b18fc10a5214941b08369239e11ac18d8efa82e73dd40a541199b860e9c10e41099aca37341d38cb11d81013609d804c820b2dec77f404d820a013406c8015027a3cc2082c0d9009a00547a1845b0cce05cc77a404d81b2005479d810901b2005409e8d5b0212036400a802b020a04f405e804d0816370c0d98f2e8213036412680d9002a041401581091a96005431880bd009a2e2468180071ac5042606c8015020a06fc772410581b2093401580bd01b200540828109013e1b8c36d897d0fda3e5c09e839d182230546e1811900c63cba084c13d1ab5041622d839d01b20054015812b017a04640828ef11dbe352c6da8e4b1dd20c3c8af843f13fa013a082c105011e10fc07e80151e760054318810917ee36ec0038efe82130054187907d1e79041600a8e5881df0e9c65840d9818635ac077802b017a04240828e95003e0362082ce95017a04f490f8447003e020c1fd81050082193c9f5801f013a1b6c7cb81c3085e066c845410981de007c05e81091bae07a47b04109821203bc01580bd0ca24fac35c86790396056c6058ba120a22f8a0e5c1cb021203bc05e8dd1003e3d64328821103de076c2a3421184221b6c7cb89171e4108468af912b1d0907a60008ecc821303bc0e58eeb003e02f40848051054e0cdc1ab84bb28d204461f481e907f2027436d8f970422245c6d181111b0d08461fc8e1702223a2a0f4c3f91d3a04447154109803e02f40828fcd0db63e5c08481c2839703bc85580ef003e02f40e5904f0385072e05e80ed017a37440e2c63f1e4103b600f80ec83873c2c0ef8ef6824f19f41d6809f0db6070c3fc40ef824e03bc01580bd08ea01cc6b581cb058607120e5c0bd1eb2072c6e98f231e9618fc74a8f08839702f47ac80fd1ba213fc04f86e30db625f43f68f970dfa245c6048062824f00ac05e80ef042e11d40398127058607146828d6f0416072a0e2c217038a41040e5cafb15ee293c25282970f86455437f8268824f03bc05e821703f6049c69e8ab31add049e0938eea838b3d747928dd50fa63b2a093c0bd024e3d620d9c2990fc9049e04f86db1f2e1b8c4b193171ba6245c79141059c56385c6c3863f1c2503be01580bd07760dbc0778105024e19f40ce9343038a115a0cecf4b1e3a373c1d6819c81df00ac1b783bb017a03bc082867d26024eac2ff8627024e06cc22b81cb0fea12bc9fd843b08563f1c0f4821083130eb40c442119a0a356423c8e7283d33f343708fc108d60fc47848eaf1dee1f4c6de41b387064c6c4d44127981630cc5d08b930fa62f8a082cf5f1e4e35c476687d31bad03be05e80ef1c52344c70b8d870fa63802077c45b005603bc026c04d06ae400c2058e87065e) (ReplayFast.packedGroup 6 0x387a073c0bb0172005401f834d0a3e0c3c1d291f516fe054c61c87970f3a1fb40488daa8177005404d8d5b069a0f0c00f8d63074a00fc61c83f11a2247d43cb93371a221cbc0958d1f268234ea048c72f24d2172c048850b01760f643a840bb8e5e024410292d90175026e00a83c3003e026c79e40c3836e2f4205dc0bb0a0e1d442ad85590c2212ac3c440bb8bd217ac2ae409b869a2b02044c77f22c501fe2f8807e810f271436e87970dc6258c4bc8411068a12ec894408580b647747c28427065901561c9851720560cfa028c5870095013628594148087396475d80111dc900ae6c5812b1b2d00862a6865101b5001e0038121021d001e0158e95000e010c2c380db00560084026865100a207b41ab933102b602eca34404d80aa043c00380430b0e00ac3b782a7017a00540288357022204dc24c8f371d1e01346e240558056001c08980438042050c05e8135021e010c00f800701b600ac00a80c303da026c04380851e5a015479a4085802a022404f86dd0f2e49040c640438042050c05e802b0042043c00f8163002a021479d810f002a010c0778dc6810b00540428f2c8087043c04f86dd0f2e1b8c4b1802b00a2010c1e5835f06c2062a021c10f002a027c3708fc10dbe3af436d8f950dc6258c01580070042036c09d8f75058601cc0d980431c7a37dc02080e68087005402181151c35058e0438015018604ec0b1818f1e69058e00a8f3b010a126409bc01522da490c6fb410f9e42030c6b580bd021d049e8719046821f001c015810f054e161c05e800701b604dc7a881271ba104de09a8021013211d40ec41358276008605e8020822742ac2c340b5926a4c5a010c0b50042048205ac419004300ac1ab800701b64cc402881ed0132008419b946902b614c405a80bb8cf202ea05ac01f078202d2088c015022502ee35b8429092102d61ab90a91d2a2f3c0a5409b86ae4cc418940558932490c70e4021800e00ac06d80550b0e008404c8e95013605cc00a8e951dde3cd40df8f28813701540158015049a021404d8ee4810b005404c8e95011100860f68099002a0d5c99880512006102c743836d06e20dcc4a9812b0d62180c042927b0176133ca3b919503c601743fa809f0af61b6c10080b500410216205900306ae01449fd808480ab00ac1ab80511dd6015400f82a7066e51a485484bb0221015600380db0b0e04d402a8f50826b3bac0158e951e9210f47ab809f0dc23f04371896304ca06cc515400f9a8635346bc800f1a450486061823a820336bc1028de2805700ac074c1631e0d00ae061802b014f08ec6b5402b817a011401580151d76371c87a9411049a007c79e402b8202007c015408f8196023c074812102e2029c36540f79b6a372c6c88d8501ee36aa08ccccd1a85045e031809c822b039c72c41139b86005479781191d1903b6101820b1a8d036e2c6801f0b15018e37182470db500ae0158f5680ab37440938f20805701547904007817a00ac03182a701da00ac06d801f000e018c74a8015018604d2076c02b00c60a9c003806301b6030c74a80151e56357c0fb8be081b710040158063054e00ac03180c31ad6045c8558f21122e1ba436e83f90139018e015801f000e036c07680c3028602f400a80631a06372c6da830702aa36aa031c0150186050c1d38113022a35441878131171a2e246a580631a3d045610580150286000409e8ea9060e04dc112919f1c21044e00a80c30286358c7748eff060e05a409b40ed800e00ac06d81431dd60c1c06180bd003e03b46828dd502aa36b2076c0070056036c0a18eeb060e030c05e80ed041604540898ef6822b082c7208916822704dc6ac40db800e045401580bd003e005406180db1b76340c6e18dcb008a127c1d2917c81b700ac00f8007017a045400a80c30226358c06d818682270e9c0898001002a3adca1687970f2a1b747cb94408227005477f8f2f008a044a0b4c20b04063afa09acd031b42370c6e5849f02f504665c183450099045605e8dd10056030c08a8d6b018602f407681c51dee077c1b28e12822b00ac061801f025604546b38d591ade348448b843f0de23c6c69e41158056030c05e80ed00023abc31f8eb48203064c7838f210c7e3d62018c35f06d2206a015c02b1d2a030c0038101006202f400a8d611b923cb41d3916525a904060188f23018600c40de8d6c8063030c0158e95006101566e887d31d8d00c60158055000e00c43148015017a022608c822c806301540158089000e1a4c08a803102d20d5c09a4031817a1a4c0188357167a29641618015063201cc5a9810116a22bac0b78199105e2c3a08ac0070d261d82080c34f1669015608a8101000e1a4c01583570112015409a816990a605a401282e324d904d634984390812197430a8106822b02f409a800682032d1c01580bd000e1a4c0808031966200c445b88af155609cc138821f04262bf2080cb530d4e2cc202ac0070d263bac315830700a902260618007022a00ac1ab80bd011208b400a8101074e340a08ac02b1d2a0d5c05e8089000e045400a8e8d1b420e9c08041158086270400a8e95017a0462044c02b06ae06540158e951e9200ac18c807306a21e1c38280070d2600ac74a8629022a01cc04482e3149229ac565830922a504560ff81768057030c0158115049905ee1d2916c82ef))))) (q (q (q (ReplayFast.packedGroup 6 0xec400a42fb8406141418782fb1a450cd6003819a864f03140638c6e846b08d40bb43239f2e4eec0bb431d8b5e1854843431ba76e4912051c6310556028c562411382e2001c089431784521b1c0c343139f26078a089c113276a0652185c3b100210c2637183058d92258c6628fa504064b4c25d870719650c061d68311011a1c6c27e908285fb001c10842eb9c6a479c6f742dda4520e0c749417d871a0b720b0c16102fa1cc486c42d98b020edc33e82ea8583025c22682d6847b007c1c782a90a260b641718544803b007c1db82a90a26007411e81ef05810076335801d2265060602f818085f70ec422093fd21e106060e68f9b0301070e0ce81c3276a06ea17ccf331af21f4c76a42f597162e3c7c242ef8b0219f4942417f85be05fa175ce730706124a0d8c51b03610b969c6832c85c31ba47da4101876a040216dd0751ec901365f0804d197d0b1e7c2870681e303c455a40b5816a3fda047c2c70082323a023c047011d02162fa808482ff016c0bf404d8766013206ac44f01a90b06160913485b33edc00f42d5953e007a166c2c105f90aa62bf801e84d70c44135843b055109ee62f8bc904f50a8616f865c826b27147e68c88822f04d4150811704850b2e9eb8264859318fc65c42c796ca2da408b8cd0858746343bf42c1871e007a15cc3170dd10ade7fb86ef0fda060c23f88fe855313fc1058067122e3e2437586690f0247b4246400b80160aa2156c00b05990a9e00594128547002c25042a180162dba14cc00b1eb90a560058f588527002c616429180162e4a147c00b17210a360058d6e8517002c5ca4287801635b2142c00b18190a0e0058c0a8503002c5d9427d80162f8a13bc00b186d09be0058c6484d3002c6904265801634f212ac00b1ae1093e0058e26849b002c61d424b80161292123c00b1ead090e0058ce88477002c791423780163b22119c00b1acd08b60058c288453002c7a4422780163d3a10ec00b1e8d084e0058d688423002c672420d80163c220fbc00b1ded07ce0058f0283e3002c78641e980162ff20f1c00b1c0107860058e2a83bf002c71141db8016324a0ecc00b1a25075e0058f0a83ab002c67541d380163d320e7c00b1ec1072e0058e64838b002c6f641c38016390a0dfc00b1b2506f60058e668377002c71f41b780162f120d9c00b1cc1068e0058e68833f002c652419d8016394a0cdc00b19cd06660058c2a832b002c65d419380163b0a0c7c00b1d6906360058eae8317002c762418780163b1a0c2c00b1d9905ee0058dac82ef002c765417580163c920b9c00b1c2d05c60058cd482d3002c745416380163c820adc00b1ab1054e0058f1c8293002c79341378016338a09ac00b16e504860058e84822b002c74f4113801632ba088c00b1cf1043e0058df8820b002c74e40fd80162f4a07bc00b1aa502ee0058d868137002c6ea409180163742043c1ef22d1014e9fd80528017002c1e180068017002c04d40538926124422780ba802b317c10181751f49002e04880151df6014c0058039010e00540828dc681771144042400b801608ea043c00b002a014c28f8d5f007202ec04384031c3603dc79983a3177e0d140a18a5523ca07fc77281dd27822f8412d93c481ef100c1c88095077a111c85b914b0c4e13f44cd40bb80a6002c00a8d5f138a1b743cb86df0dae1b8c4be8039183a308479589c124823cfc79983bd017619f4068902d220e4fec1c1844f010a4f0411182010af64cfc00b805d00e201f443a90428177024400a80530016357c4e286dd0f2e490479983bd0072270479f86e312c63074610851f0786161c79e80f7262a080431386b90d7a1a043018bd080871b1c6a1400b8122005477d814101760e9c005801500a63cac09f8ee5021e127c24c8f3f1e663dd402140bb802a02e46e3400b8122005477d80b9002a014c28f83c300160e640a484bb01fa371c75d805f2845002e05c800b027e00540298c1b1e56371c05d8ee48087010c79540ef81de2ac2087c05307961e5c3d78931048503de546827d138a1b8c4b193150b8a1fb44be8015267a088c0e4942709d9014e00a8cdb002a3cec0878141002a0f0c00f8f3d021e04440f880530786007c048801503e6078403b80f7182e3be426a90452052073c815858b0c7a3c4207bc3c30ac6007c00a91f50f2a3e5c7fb80b9027e04e409680f6821f0f0c00f80151e7a043c0899075068a00545608d5e82270f0c00f80151e7a04465f08015028e3aea087c091002a0f0c6a8810f1d06007c77f83a50ac6503a087c3c3003e005477f81471d59040622982d68003334c0008cb681df42e456440e78202082c1018eda815f0c1c93240918786398c04880e7258a02bc65f4091812233d4057c0e701de02441a680af0282043c96281ba821f050407780151ac103be1d39404815f039c8dd922d007e0d3402f83a70122005407792c5177e44dc96880af04520f2410381d10f2a3e5c4f681bb1d6e04e407c83f125662ebc10640efa37648b418c80ef1eca04e443d40efa37648b47b28c4d18a235f41f8920a81cf02441e180cf03ad02ee318830526290246048809b802a336a048c09b017605041a683c3003e00546b191f50f3a1fb41d281530f2e00fc61c851f061e024469d40bb817602e407380bb002a0d341e1801f1b963cbc8dd90530272) (ReplayFast.packedGroup 6 0x3c055813d1e563ccc1318cdb183e4fa200ec01d0479040e006800f05aa0d1400f83b702b102ae00680c7003d00360068efb001e00341a380ab19a200e445a8eb28157003c070800d801e00241a38103001a04cc79d400d827a042c06f8c1f1836336c795805f138a1b8c36d86df0dc2258c7cb86d71f8200340958e59087e05348bd89b1027602ac7728361134d05361a282ef26ce18a408ed0fb2019003666d89c50db63ccc0068eba82170edc04c915f0db63e5c3be810b21c2047418091eb09020be208ec34919e605440958ca88207003c01dc099007502fe3c2824a806702941d68032801f0474081800f018e03140b282a905aa0d1413380bf18d600fc8d086d30216357a05fc0bf0205047608181670b020aa4004813d0256031c062814d1abe0eb46b991c9023a360c6a2847b1de1059e0078103001204f409580c7018a059416a83450276059c0d5803f1aad06ae06280c7025604f416a834502ce357c16a8345071e144c09e80c5076e042c0d882d90da646840e380650a8a40643f891f082cf31846318c5d18ce317c08582d905561d7c1678c7082cb0024081813d0256031409d8d731abe0eb46be811d9a9a0474691400f8012040c062813b0256003a0a6c13b001104760088d42822304440b483ad1ffd040e004813900f7001c01d406d842204dc0cf824306160652023d32b0021010e1b5819480130024021801f018a0b541a280471c2a0024021801f076e0aa42898102808f355c004c0430012011c00f83b70552144c08e806d1d26386a036c6db1389011e021806d0012011c8af86df0dae144c00f83b705521b6c749803f00be0e3c8ae834510221b148d6807b09760fa407285450c4e3cac00f838f055245741a282cd0286196419c8ec11dea49e472f4047808601b4004801f071e0aa48ae8345018a053400f80c50a2605f46af801f071e0aa48ae8345007e011c16c86d305663602036c16500da010c16a8345003e0edc15485132222386a0b2c06d008604761ab801e80db002408e804300da0b541a288111e56007c1db82a902b3144c888406d803e0e3c1db8513058201b47998f931cb104760048043003e031416a8345023a05366af801f076e0aa428990830ee24cca08ecd79003e0e3c1db851305823e4c69140098012010c08e801f076e0aa428980c705aa0d148888c90823b010c00f80c7018a316a004c043003e0e3c1db82a90a2600248ae80c7068a0474408915f0db6420c66b801f071e0aa48ae8345076e144c8af86db210646b41f480c70cb20ce4670411d866e007a004c043023a002400f80c705aa0d14408815919ad002600f838f076e0aa4289922705820d14063915f0db6420c66c800919450476021801f076e144c08e801f076e0aa428980c7018a0b546338c63068a0d2a08ec38f0582031c0628c5d18d2032c14d8c62821b46b41a282d480db007c1db82a90a26489c1a291108087010c78b806d0086038477d410b87760d3c11583830699040e77d9083043501b60368043017d01b60748043808638dc085806d00860cfc081810d10223d94086810311663cea086c0c51af9042e0218e3700da010c19f80c51afa3da41d882491f99040e1a48f3a80db010c123404787760d2416e4043808e010c19f83571c3600fc1d68349013a2ed45dc8332808f093c021c11d0086053419f83bb00da0fc44088047068a0bbc06c8f3e80db0474021814d067e01b408581031e55042e01f805f1166463460f81311d761b5404e8e5922f6080c8d6908f13621b6c085810d25160fcc1f684bd03924262036c34918363cac60f81311cb201b475d414d867e04740818162823b0534021833f023a03141dd80471abd0476062814f007e017c6b98d5f173604c41d68d231a86141487982031ffe04747508f530886316480981c903a2059425f810b0355053e1a480c51abd053619f8043029a058c1dd8046829b0d44114406d807e027436f805f011a0c3c06586c30db63e5c7ca927708d201b20a2c6290291011e1a490530ee21df48bb8415075a0cec3bd86d90eee1be401f805f011a0c3c08f8f951f2e0fc423a922921c23e747d191a1028a4f7c21d814f029a06b408680cb0a0a1404023826d02ce40ba0d5d09921e505168708f9d213e22348d04043808638d40218145067e38bc02f86c71c0d010e0a2833f008606ac7b1881106923cca0d5c043035603146bc4043828a0ec40218bdb04bd010e0d580c5067e05146b9805f008506ae0c88145067e017c18b4145867e00fc17d8145013a1b6c7cb813105d5051619f82fb007e0c3c02f808d013a1b8c36d86df0e463e5c7ca811f0dae0d646258209026205bc73680cb122a1afc76a806d813a1b8c4be81ab029a053c06586df1d7a1b6c7ca86c9040632c40f5945902ca49ac11282b100da0514379435987623e4c65881311c8d082601f931927822f84807890e820700fc04e86df0dae1b6c3be8f9700be02341d687d3048243848bb8209040e040c01f830f023e1df41a490690b6e423c8d6833b1d0207444ba4357818a345a17dc351018a04c46bc82fb1a850d460a080a6867f0d1c6678347067e336c4a58cbe869f0edc914834504550d361a29082868f031c003422b876e45741b8837300ce0eb47cb877d1f3a0804115416182c2343a19fc335066f031c0628c6a802b)) (q (ReplayFast.packedGroup 6 0xd1c1644037806e0c6400480c7052900de18c800919ed00ce003811703a900c604e8fc3230900a604f86e3040a258c4be86c9218a088c3ec84bb2639005604a81b8802706ec0b4843f1e35000e10289dd00062ec2008d06902a5003e01c83af087a41fc04e801320a90036004800f06a60b540068011018a031c02c8015006233d200ac1f903ba34641338c6d1a66351444e805f24ba060403a873a802300240078059004e0d4c16a800d0022016c1b183e9002a031c0148031938a1b6c7cb83771e7500a664d8cfb19823f3402082030dc61b84018897d1f82462c1fb8224802b00240078353001a031416a8d7c802300a4008800d001e00241a982d5018e005475193cf169a3b4200ac35305aa009c00a4029801e00241a98011001a031416a80271aea0056201803300850046006800f00120d4c9d782da801b0024007800d0066031c1a9801103ba0edc998838b07aa07b416a802700b200a400a806d0dc61b6c4b1897d006e024c25d8f8f28860cb41fe8409003226a41508465205212e42b08189278249740348ec0812714a429186290a0a3b7201bc963060a18a47ef8cbe802b00a40078009076e03141a9801105aa07e40068033018e0774998838b07aa07b40138059011a4f3c717889b113a3f3436d803707fa10244d482a1002a0c345438f2b0a4210ec1d6871a806f0d4c02c944309760052019c35305aa100c2cf814323ca17644094029801e00241db80c506a6004416a81f9018e07741c583d5001a009c133889b150600a4019823e80530d4c0be84030b3e479428c90c2802300240078353004e031c1db838b07aa1c1c25d800d03da016c1b183fd002201649d78015006e017c4e2802921fa1b8c36d820106c213f428289630efa470429482c70c521a0c7f38ec0806f027c3718963201a0c1200ace2f1d363b3a008c00f018e00241a983b7018a0e2c1ea81ed001a4ebc6b980270e0e12ec6c0862900b60d8c1fe85290fb63e5c0088465058e0bd481e8b84802307f42d587dd11f1003600a8011001e00241a982d5018e009c02c800d00860fa403686e30dc200dc4be8fc10072024c9e0925d1db9024e31480d921365164702406da25604d201bc6e30dc20c147e080d92136325a006c00f00120edc0628353002a0b540fc80c703ba00441c583d503da009c02c800d138a1b8c36d897d006e4f3c541889d11364cc402183fd081226a415082d7150e10ec03685051cf63b4c352926480db4d1c7b1404386a6510c21c843103ca174c4578275084900de4e286e312fa258c0fc81310806479425d84b5005214a410086270286096c15f80ef156a4f041178ef4801b031c1a9800d080647941b184bb006e02743718963060a14a4291862b0a0a050c65a4029a1fa0d8441140158012003c1a98059004e031c008801500521c1c25d89c521fa1b8c36d850512c63e5c29486290c623b5c77a812f23ce3922014c05b06c60fa438384bb00523f3406c8308805300a464b40158012003c1a9870709764ebc00880c7001a43f42828ece8023003c00483b7018a0d4c16a80c7004e004400a81dd04ce010a034c629155e2a9c34f8a9880870e2c1a983d503f235cc44d8a83006700cc2048d810c520a845434033a8862a0425a846311762a1a00ac009001e009c0638353018a004402d83630e0e12ec00a83e91ae600cc6a0878f1a9100ce02f86c71af1005600a8c688023003c0048353018a031c02c8403275e47941b181dd04ce12ec01b801102c23432008c2d5080647940a181ff04b62a041dc8a78801f007c123800f0066038c0558011000e072c02189c50dc61b6c3648f950452011c0c34043826e05c421f8311075a010a019c06d002200cc0078229087e00e40b18069030d01b609d8033000e0044007813703b610fc020817100d20652019c0ab039500460048e95006604f40078391088e0eec2018143002242dc36d801f102617648f2834501ad00ce00780ab039605e40c840119f9a27140ed400f814e04e40538007002205041148033001e10fc089805f0222058c31d8186802300440538009028208a4049839508ca0eec055801f027e038c0bf82bf0396028c0c34011814e04e400840338156070a008c141000e02ac00f813f01c603240e5806d00660044189818a819306cc0ef821d1f2604da055c0a50156026400380c881af48a40b140ab825a029a034c311075a049a014c78f193d003e0b981e3276a043a006ccef0762048a004c0091df6003c004800d0552038478b4009801a0aa40078009005201a42c0813d1e76011479f8f2b0c52516475d406982c600a600680ab0012003c154813d018e16042a8802901ae3d940348cf480530024095800f0aa20114014809d06921b8c3708cf919e232a44b18fc10c5210fc08e40d7869233d2055c00d0552003c2a88007264600a41234069a0d20fba014c067075a0114187808d013a46b436282410db6172c25e82070efa047c19d91eb22f20f5c3f380690f9e266c38d860d0f8d00360148efb001a007c1db8513001e0b541a290831fd900a608180ab001a144c00f83b7071e003c00482d5068a042c09e813300ae04ec8af91ad0dbe0fa43ba8e7f09761514014867d0d7610ac8834029863a035c3f88661210e03cc2e880290866122c16b413399b60ca45f0410b801a0b541a280090206) (q (ReplayFast.packedGroup 6 0x12f498c81c703a207243b18f950dae0fa4231845d07d647c47d1812b027608e408580f305a60b440668303034d059600780ec82c3031c077805902bb3f3406e4159818e02b20a7c4ff011600e40a7415788d64ae42944151869220420a7c2b5138905361de83c4804300842a44141817204e204dc01f013504fe07d9053014904e6062804c80570e2c0524001800200aa09bc0011b3904d60008c8082670004641412d8002055a093c00102b9048e0008dc8823f00046c7411d8002363208cc0011b95045e0008db8822700046cd4111800231d2087c001037d042e0008d96820700046d44101800231ea07fc0011b3103ee0008d8a8177000405d40f5800237aa04dc001013503ce0008db681df000463c40ed800236ba073c0011b5503860008dc681bf00046f340dd800231ca06bc0011b6503260008c76816b00046f140ad800231fa052c0011b7d025e0008da0812300046f4408d800236c2040c001190901ee0008ba680eb00045d1406980022e92033d0ed1761018e0ad812504d10146000817a809b000404840498dba2714053403780023792019c0011a0d00b60008de0801b00046ef40099bb200060248009001a00040a08d7f0282018c0a08347005a00dc02683b500d2019c1358349006501361a3802d00d2019c0a08051001a0004146828b051e013413784ff04163e247da803f030603d430886e90dd61dcc36b878102b60d247d1917709ce0c7c19080fb07ae12fc3d340378282014401b40698282014400680011d2a01a41098d7b18d24ebc9318d2e80d305040008019014d019e00081411aad017e4ae82d680a3017c062805080cb050c071405188ea00b4006851f00a1017e00080a700d2000410583b1068e472405686eb0f0200246af802d000231ac9318be1275e355c15b9176805b00b4024c0c50091002600480011ae500b602f81430092031c006802d001200046bb8c6705723fda02fc02d02de029402480c7001a000413381dd01da085c0fa8a76809b0004033815a805b00b4024c07b02820024114402d805a2f8201dd3951f0100b60628049001200046b980c7000231ac000800d1afe0004032803b17322e7403a802d03de03fc97d85150a2e22fc578403b8c9e196c016c3b300be00046a18d8108f63532004c02d018a0022016c009018e00b401d8049800235f2016c001001a35fc0168037087a0ecc00091c900923ffc69d40498002472401b843d011a2dd4170403b801a000401d802d1af100ee00480492876000401d8d5680930d1c21e809707660004052820b03ba099c10b88a302322f8201dc347087a025c000803b04f6318a01dc30f076600040468ff70dd24e143a84037800235e2004c07b027201341058007006e017c0ed800905fa466c0244037809a04fc0718fb50dd21cbc01b812d009a001c01d819e809f0d24190402d8012013c03d4009868e013c004800d016a07540b880670192076c17081d5005a0126096819e805b1c2404087af00920fc421f80cb187a2f2401640c9809e0d1c0068009016a05c403381d50256067c21f82e11792065205ac0b5019204b47fb86e9027205cc0f181c5087e2f22064c13903c102d605a8175075a0d2482983230ee102d67fb86e90ee6414c1a4872f027e04b40718055831e4d040ce404f818a01a4004804f007e003423a800100aa1ba437587730dae1e046af814f23d63e8c373831f20a603ec0e886d0812f00046bf4069800200346bf40638002357a027c0c7006700046354009801a000400480b5018e03148e4801b0066318c1938c5d06220eb421f8fb50de2013c636943b04ce498462f4033816a03140198001001a35fc0a38d4280ab000430c4033801202d41a9933100aa024c0f6835308a200ca02ac35326620ed4006849300aa024c0f683530b0a19e4019c03317c1015604981ed06a64cc406283b5001a0004a1d80631a69006e04981ed06a64cc41c583b5012e114c03482d700aa006a05ac00900020cd405380c9009a04fc05a80e28193003400080c9051a09dc126829902ea035c082904520ea1354815842701ba3c4424886af01b5035e00082350519032603d803b827e038c7fb86e90e5e04b40e58037a682061a004c0090002355a004c0c501d1000600483470002326401b803b00b20d1c667403b868e00ea055c40b0539027e04f8f8d2629002601c852f001a00241a38cf68013002402680011e32016471c40a38082416a049c38b06a6457200cc3530031023e041908a80eb160c1fa406d8bd617b41a1828480d30ff488a404d801a0a52000c0010099018e039907503ba0034052848f083e085c02a907904164f04450401b871645740f69331076a025c8ba84530202107c21092110c3a00cc2c287f300c6006c9bf406387160b92026c00d1e7a010445a800d1db500ce02d82c707fa0d8a00cd2c7088e0e3420193af23ca0d8c85b80190bb214ac1864001800230647e64009814a3cf41d680e71f322782000c335018e00dc0198009000100ce0198335001a50ec0268cf68067018c020800d0065018e03180c700d1018e03180c700da3f32031c03701be031c047835300c501b636d8f97122e3372031c0df006e023c27f83b30082027440686e30dbe12ec3f68ebd28861bf41f492d700c501a6020809d0db63e5c0068cdf207a330a01bc03721ea) (ReplayFast.packedGroup 6 0x1540e78175037a075c0f08177060e3e8c7fe82ab01ca280a02ac0550ac618ca024c1d302a60eac0c981a9034900a601080db005e0a5405e8049001600a2024c0b913d240b4228849101aa4fec02980850706091499d8021009208842a2854905c6038c33080e90ba2041c11381a304aa2f7c0c24049819e07cc07b81f1041a18a404f402993d21244210902d08a2091499d80bd00a600841de847500524f2c02482a50172041c12a811520ae0612014ca6315462ab402b8aab25222a44014824b017e1ef454a8801057a435413888531551015e34b8e77237e092a029c021005e09e42d9868d13d2037411682a700ad00a634f8a96804300a4010802f018202e413b80fd04fa415c148404981860a22014c053005210a406080210d2600bc05e8475001607740248201267e01c427c8063049629845528aa1148a0bdc2f3829f036a03e40cc944680c71ef43dd88010e26019c031826101f217f45234067947e297453282970bf9018e17b8126807b0d1401e81628053030401080bd0052002c21c83450172058c0cd803d80c22f8401e80a700fa49cc36a402980a60304010933b0d2602f41de84750856180c00581dd0172018c99180670fe60dc4195801716fa00a2033c00b077a2f44100802880c7297c5218a9d153603e412587bd0f760df4389913f024e2a3c12e883904b1014e2488681077a123c228802f0182257499d80bd00a64cfc5e8802500e22614301843709f20d6c192805d897240a2029c201009302e406080bd0042002c014cbe11f96029a010c0c1005202e405e802126460fa405391ad01d100860148021005e10241ed933b077a0a4c02986790d0202147c285b906e64c7c9a784f904e62f42014c021082a4cec01780bd077a00a406a819b0526014c33c91dd1f0a0e5424a8035868a058c14a863300921dfa014c0b9006a487c05e802900ba008c010841502de00bc03380e90336018c11981d302a6064c1d5834903520222033c453048a04a4097897080c7018c146826902b609941d5843f06922f240444063807e147c04e86db0dbe1df436b877502c600fc1a486330682287418f8321035e1c72014c0bd01d2033c90f819b00c600a41164063805e02e407480cf243e035499f933b077a019c1b893fb0fe619e40358063042901ae99d80e9019e035403393fb0cf2491499f837102564fec33c83bd0fe600bc70c8ad917ce0f1c0f7853b0a861342033c02f017203a4067921f01aa4cfc99d83bd012a0534922806708a60b5c3f9908b1c322b642ff864917ce14b435e406780c6085417f84f900ee16e42ff86490d6d018e92281c100ee16e42ff864901a61794128814a80430ef405e933b091e0dc4010843b00ae113c22891dd01820f4202bc02f017a03040cd827701720a0c1488311075641fc13e4029812a02e4174829100b6015c14181e902a20a02010c3bd091e113c6648095005200842d482e900b6015c2094021805e332401480c1017a4cfc05c83bd091e113c228837112ba45d499d806300422fcc0748f8520524d3c98f402183de4914010406381c6019c146823300c60992033c19b077a00e4071818700ce072a014c3bd091e0dc42488681017201bc0388017089e11444ae933b005e02f4060806b005207bc18d8020805301fc1188277052209f40148c3280ff0a243018437016e44741ad84f90c820c9498f406b89221a041de9175005e332424784510172086406080e300fe01ac0fd8fd701e2052a03fc277036e0a4413e8003045901ae66483bd091e124434080b900de01c4227845122ea4cec05e82890c06052c21b80ab06b500be05c812d267601fc060802f00460ef405980530d061a2456c81870182007c123807f018201ac01780eb039502ce05980bd003e03460fc800b03ba055a059c07f0aa20ef423a80c10cfa007c99d812d00a6046a035c06b06e24ef403f8393071600bc0388025002e154405e847501aa0344096813b0fea046c0fd8f8502cd01ae03f855108ea0abc060801f00d64ef406a812d0816477408d406b870601fc0178071206a21d4059806a80ff030400f8035819e03a2017c0c1003e033c074933b01a20354060801f0172154423a812d005e00d47c2811a805f04b499d80d101aa4cfc107802f1f0a05b201ac4750aa202e4060801f267604b47cf933f041e046c0688161017a025401a816703f604ec03f83710706114c1988711205212442b6931e80ff0ef4277848e805f11d42a880b90182007c99d812d267e046c06a80d102c208041de8095005e057c0b590290b7247141b893fb0ade01fc2848627048e061c28281e71f8a44820b3c3810341058600f855108ea016c08dc1f9023503ae00f80d526760344096855108ea03ac0fd811b1f0a3d540a540eb80ba02f41de81430336058c11480a70622141499d89c50dc6093c4b180cb2002412c0758be10cfa014a096c0dd0525046e003800b03ba296c5418a4101f2058412587bb124a1c4c3398127025a2a24179811b14f60b9c10c41618d26055e06d8a8480cb2714371897d24ca0c1c0324145828a08ea020c041040a2ec2077c0c10159037606080688103020407781610c52016437186e101ba258c7e08ca100f70da40ab4047825603cc085804701d901d640880ad01f601d403d80e1138a423c2db86e30db61b7c8d684bb097e)))) (q (q (ReplayFast.packedGroup 6 0xcc09580050022004c063801b814a006c3bd89fd138a057200dc13f015a0d240704015802a002c08540158036002c00280a50016004401080c50066005401c8073002603841a48075006200a609d80f28043002c0168013087e00140058475003600a406580170066271455c80a10dbe0bcc75e80a507e245ac05180d900421c5c1254029801603ea00dc01100160562002c01100160064017831100220014014800b002602d41d5801b2876042c5f0843f199a03b2017c011018e00140778029001650ec04b8119028e039a014c011000a0aa4049400580220e2c06383190026002c002801506a601640138081071600964e286e30dc203ec01b89631f823284314807a800b004c008800b000a00e401280df013a27f400d80ff024610fc78d808c804b009400580b4804b0014008801b002600440058353138a1b8c4b190c50976510c1f489c50dc23f04070814f2226042a002c011018e004c00581350266006c088843f09fe022c080831107564ca43a786db0d92027400287d90191008e0638010802700440058013003303140194013801600440ac8025001600b401180110032004c00580a48027271436f87750dc6258c0088023001600a41f4859f0c4e4c5405a80230eca004a014c03900163ff407040258046002c0a18131027a0094087809b01c602ec0208050804b008c00984470c9e487c1da85831fd21af2011c00b0011004e00580090016004c0198017818a0042009c01300220ed4223848f0022009400580170b5600da009c01301324d64008801711d20ed41c683d508ea20cc15187bb0e26499c331884111ba235c178886f004303e4093401780220e341da844705ae008c00b83d50abe499a00bc02900220ed41c6844705ae008c23287f509fa005c0098099028607ec15d80c707a600844cd8acb1586125c570402980320042011c011071a004c01183b5088e017c16b80290a3a169442b802480530e341da82df004b109c2cf4023876a16141ea4021808a00e4667401780260056005802c8027008c0a1800b0026040c00880d7060e23844c6883d0b3e211c2ea8014802700441da8447136e004c00b81430016008477a8029022d0086008800b004204c400b8025055200bc09b82ab12cd00be008800b004204c400b802500530b541548cff08561812012c0f502260c1c155894e804700441da8447136e004a010c07924cd005e0088143076a111c4db800b027a020c0988013002a04dc08f80411de900560fe85ab116e211a009c08301ba0e341da844705ae00ec1764011809a002e06080b90016004401780bd033600a4334801301ee0a340ad834904ca0eac187850b06ba1fa43b9831520a609a409581d8802700bc0108011017a066c00580390026073c0ba81d702a207840958177013a06f4371876302760e7c07140138016004405e819b138a1b8c3f6802f004200940148669002600d400a80170292063c316815506ba038c352835f027645ac0b94017861e1b7c3ba86db0072022c1d58c351ff90056131850b0029004e00580130a160634009850b0016004405e819b138a00bc010802504c600560c783610dbe1dd436d877d0072018402790691ffa01b49be4013817a066c4e286e30fda00840148669002601240a44013805219a4008800b017a066c04589c5006a0c3c36f87750dc61e443f686db0072004c1d585b71ffa1c6c2ad821f08ba1aa2009c0290cd2008401790d10022002c05e819b004a271401a86e11f821b8c3f6897d01aa17c402983bd007a15bc0098687002a4cfc100855b28420d7c071813b1f7605ca00ac6e11f821b8c4be8023002e0054094819d087e11ac1f483f102e6284409d8169015e038a009c9c513fa43442f8868d25c6008c00b8129033a063c102814717be004c1b380e3248a071c043403d802210ec229819d08d60fc40c7817317be04ec071403583ee1b8c3f683ab00ad0096067820d03e2075c07b862909fe2fa2005c021005e00441de80290016187404a845120f2162430a80b9017a066c3348025006a095414380550c5204bc39f40358072027437189630fda00d414c803d046d00d601a81cf0093061401ec3ab06b900d6314936128b205da012c15b028a08ec0c7803928b1002e01780290172035405e819b004217c402983bd012a1a3413f92e3002e0094005803d06e20e4c87f804900690156188828d04d209541438265075610fc3148108806b105413f84f9097240a401a832e80933e14068403d89f200f47c2819701a100f602e833080170dcc4ae8085001600f41968427066100f61b984b3016200f41954011805217c4010802f077a02540088229088e452c30e868d25c6005c1c88447077a02548a580530042035420190b7011e0cc40a18c228023004402480b9046501260148669005e02f405c8cc9051a09bc07b841502b60eac1a486330f0609943f6835c802302f40cd804900aa00440f94055839a05bc04c802100aa033c03281f080ab0084017802921a202f404a8143072e04f407181f5029a1a3413893cb04a629f453c82c514f5012601780290cd20124664841500aa04840b4810506920b0c3194055805219a40178055019e07dc0eb83ab138a1b8c3f6805786ba063202accc9082a00840178131007202f40a1813d01c6271437186db0dbe1b243be86d70eea) (ReplayFast.packedGroup 4 0x400687b5003a03ca002c04d0012154400240138016013402c80a5002601340168139006603848af86db0dbe1df436b80150aa20edc16a92db068a000c83486c5235a287400085cb039200347bc844a802b013400280088027013400c8011809a031c005813b0006271437186c90db63e54004804700150026004813d001700040268015002204e4019800b00e6006a002c0c70009002e005800c80230044004400b8022002400b800b087a01341a9802707d20e2c00980c705aa000c012809127aa047200bc04d0022031c00b400b809a01a400883550016005e00280088017013400b800b0b5a16d4026838b0b5e477426580270085002e026800b002f0d4ca21400b809a0edc18c835306c6002c02d84db0ba610e2008c0130002004407d4015818e000a008c00d0262042c07682570021004e09c80328023050c079400b80560f52002c003016a04e4019816500020032001c0ef033500060058005014a005c00580fb002a004400182d5068a0aa42898023002e002c09c8033008a0e3c00980ad0002038421f810d22be41a436286db0dbe12ec7ca86d7027615147d180f301da189c066884b24f1000e00580b5002e002c00080fb001604e4019801301da000c01440178026002c09c80330022031c056815101c100560058015002e)) (q (ReplayFast.packedGroup 3 0x1c00180390276038c04e80150dc618c44b18fdf030d00660a08264802f05041194015827a08a2002c13d063200140a08001003e1dbc0038003069200fc030813b01c60054095835b0862105419e877f0dba02741198269051a04941324015800a04f40a08001003e001c0018349007e0fa418f8771235a084c11982cb0519003609e800d01d2001c001814117c241a4053400d801a004e0a080a6801b001c0018001062204ac005800d048e27140c886db00230ea48718186801b0184854840717c10016067800480170ab410e8441036500260608005809a0064008802d000a02d40268013006e002c02c80a50012) (q (ReplayFast.packedGroup 2 0x12c21e86db01b6007c003816306220042001c003001700240a180e3026200040a080a7039600140c88257030d001e2c08246800b093c00281628007001c001800104520a540c8800f030d001600280e9027a0034000831102824e6c095813b0016038c00a8017050e18c4054810900310056006939b048e) (ReplayFast.packedGroup 0 0x48013001608a40018005000206447e68001003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33228 : (runProg 6 (evenMask 217) (s33228,get4 s33228 0) p33228).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3914 := (m.poolC true [21] [4, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [4, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [47] [4, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [4, 32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6259 := (m.poolC false [12, 34] [58] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h22 h24 h38 h52 h56 h72 h78 h80 h85 h99 h108 h112 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u78 (R u72 Z805 72) 78) 80)
  have u76 := (R u80 (R u78 (R u72 Z814 72) 78) 80)
  have u96 := (R u80 (R u78 (R u72 Z817 72) 78) 80)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33228 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3860,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1148,(R (R Z4660 u56 56) u112 112),Z1148,Z1148⟩,⟨Z2148,(R (R Z6553 u52 52) u116 116),Z2148,Z2148⟩,⟨(R u108 Z3094 108),(R Z7219 u85 85),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R Z167 u8 8),(R Z4220 u79 79),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u91 Z1388 91),(R Z5318 u22 22),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2395,Z6745,Z2395,Z2395⟩,⟨Z3247,(R (R Z7518 u52 52) u116 116),Z3247,Z3247⟩⟩,⟨⟨(R u27 Z529 27),Z4372,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z5601 u96 96) u112 112),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u37 Z2706 37),(R Z6888 u85 85),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3436,(R Z7740 u99 99),Z3436,Z3436⟩⟩,⟨⟨(R Z909 u22 22),(R (R Z4526 u96 96) u112 112),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u101 Z1899 101),Z6046,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2893,(R (R Z7033 u52 52) u116 116),Z2893,Z2893⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3886,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 (R (R Z1222 u8 8) u22 22) 24),Z4700,(R u24 (R (R Z1222 u8 8) u22 22) 24),(R u24 (R (R Z1222 u8 8) u22 22) 24)⟩,⟨(R u108 Z2203 108),(R (R (R Z6588 u52 52) u99 99) u116 116),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z3144 121),(R Z7264 u99 99),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R (R (R Z272 u14 14) u22 22) u38 38),Z4258,(R (R (R Z272 u14 14) u22 22) u38 38),(R (R (R Z272 u14 14) u22 22) u38 38)⟩,⟨(R u91 Z1422 91),(R Z5398 u112 112),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6769,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3276,(R (R Z7553 u52 52) u116 116),Z3276,Z3276⟩⟩,⟨⟨(R Z640 u14 14),Z4416,(R Z640 u14 14),(R Z640 u14 14)⟩,⟨(R Z1735 u38 38),(R Z5714 u96 96),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2758,Z6924,Z2758,Z2758⟩,⟨Z3491,(R (R (R Z7772 u52 52) u99 99) u116 116),Z3491,Z3491⟩⟩,⟨⟨Z932,Z4556,Z932,Z932⟩,⟨(R u37 Z1959 37),Z6138,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2930 121),(R Z7086 u99 99),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4078 u76 76) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1329,(R (R Z4937 u22 22) u76 76),Z1329,Z1329⟩,⟨(R u37 Z2291 37),Z6627,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3188,(R (R Z7316 u52 52) u116 116),Z3188,Z3188⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R Z4288 u112 112),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R Z1499 u85 85),(R (R Z5443 u22 22) u96 96),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2560,(R Z6815 u85 85),Z2560,Z2560⟩,⟨Z3319,(R (R Z7604 u85 85) u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z4454 u56 56),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1789,Z5787,Z1789,Z1789⟩,⟨Z2798,(R Z6966 u85 85),Z2798,Z2798⟩,⟨Z3563,(R Z7794 u99 99),Z3563,Z3563⟩⟩,⟨⟨(R u91 Z980 91),(R Z4594 u112 112),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z2009 u99 99),(R Z6258 u99 99),(R Z2009 u99 99),(R Z2009 u99 99)⟩,⟨(R u57 Z2949 57),(R Z7137 u99 99),(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4112 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u27 Z1365 27),(R (R Z5201 u79 79) u112 112),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2335,Z6720,Z2335,Z2335⟩,⟨Z3207,Z7371,Z3207,Z3207⟩⟩,⟨⟨Z462,(R (R Z4326 u22 22) u96 96),Z462,Z462⟩,⟨(R u78 Z1545 78),(R (R (R Z5490 u22 22) u56 56) u112 112),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2592,(R Z6855 u99 99),Z2592,Z2592⟩,⟨Z3376,(R (R Z7693 u52 52) u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z836 1),Z4492,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u37 Z1880 37),(R Z5978 u85 85),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2837,(R Z7006 u99 99),Z2837,Z2837⟩,⟨Z3602,Z7817,Z3602,Z3602⟩⟩,⟨⟨(R (R Z1041 u88 88) u116 116),Z4630,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u121 Z2102 121),(R (R Z6414 u85 85) u99 99),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2981 121),(R (R Z7167 u52 52) u116 116),(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3864,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 Z1156 24),(R Z4668 u112 112),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u108 Z2157 108),(R Z6569 u99 99),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z3106 57),(R Z7225 u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z191 u76 76),(R Z4230 u79 79),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u91 Z1393 91),(R Z5326 u22 22),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2406,Z6750,Z2406,Z2406⟩,⟨Z3257,Z7526,Z3257,Z3257⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4388,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u24 Z1624 24),Z5615,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u37 Z2714 37),Z6900,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3443,Z7745,Z3443,Z3443⟩⟩,⟨⟨Z914,(R Z4534 u96 96),Z914,Z914⟩,⟨(R u101 Z1904 101),(R Z6065 u99 99),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R Z2909 u88 88),Z7047,(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3930 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4708,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2252 108),Z6606,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3172,Z7269,Z3172,Z3172⟩⟩,⟨⟨Z320,Z4264,Z320,Z320⟩,⟨Z1447,(R Z5412 u56 56),Z1447,Z1447⟩,⟨Z2488,(R (R Z6775 u52 52) u116 116),Z2488,Z2488⟩,⟨(R Z3288 u56 56),(R (R Z7579 u85 85) u99 99),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R Z670 u79 79),(R Z4426 u96 96),(R Z670 u79 79),(R Z670 u79 79)⟩,⟨Z1759,(R (R Z5735 u96 96) u112 112),Z1759,Z1759⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R Z6950 u99 99),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,⟨Z3514,(R Z7782 u99 99),Z3514,Z3514⟩⟩,⟨⟨Z936,Z4570,Z936,Z936⟩,⟨(R u37 Z1969 37),(R (R Z6156 u52 52) u116 116),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2934 121),(R Z7096 u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4088 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1347,(R (R (R Z4962 u22 22) u56 56) u76 76),Z1347,Z1347⟩,⟨(R u101 Z2307 101),Z6665,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3195,(R Z7331 u85 85),Z3195,Z3195⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z4300 u56 56),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1507,(R (R (R Z5457 u22 22) u96 96) u112 112),Z1507,Z1507⟩,⟨(R Z2565 u52 52),(R Z6830 u99 99),(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3326,(R Z7609 u85 85),Z3326,Z3326⟩⟩,⟨⟨(R u78 Z717 78),Z4464,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨Z1822,(R (R Z5849 u56 56) u112 112),Z1822,Z1822⟩,⟨Z2802,(R Z6970 u85 85),Z2802,Z2802⟩,⟨Z3569,(R (R Z7804 u52 52) u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u24 Z995 24),Z4604,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R Z6278 u52 52) u116 116),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2953 57),(R Z7142 u99 99),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4120 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u27 Z1372 27),(R (R (R Z5215 u22 22) u79 79) u112 112),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R (R Z2353 u14 14) u38 38),Z6726,(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,⟨Z3211,Z7376,Z3211,Z3211⟩⟩,⟨⟨(R Z484 u14 14),(R (R Z4342 u22 22) u112 112),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u27 Z1554 27),(R (R Z5503 u22 22) u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2613,Z6860,Z2613,Z2613⟩,⟨Z3384,(R Z7703 u99 99),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z859 65),(R Z4500 u56 56),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 Z1885 37),Z5991,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2847,Z7011,Z2847,Z2847⟩,⟨Z3615,(R (R Z7843 u52 52) u116 116),Z3615,Z3615⟩⟩,⟨⟨(R Z1066 u22 22),Z4638,(R Z1066 u22 22),(R Z1066 u22 22)⟩,⟨Z2117,(R (R (R Z6434 u52 52) u85 85) u116 116),Z2117,Z2117⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7171,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3874,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1194,(R Z4678 u56 56),Z1194,Z1194⟩,⟨Z2161,(R Z6577 u99 99),Z2161,Z2161⟩,⟨(R u57 Z3117 57),(R Z7248 u99 99),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),(R (R Z4240 u56 56) u79 79),(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u27 Z1397 27),(R Z5348 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R Z2431 u79 79) u112 112),(R Z6755 u99 99),(R (R Z2431 u79 79) u112 112),(R (R Z2431 u79 79) u112 112)⟩,⟨Z3263,(R (R (R Z7535 u52 52) u99 99) u116 116),Z3263,Z3263⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z4396 u112 112),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z5656 u96 96) u112 112),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2722,(R Z6908 u99 99),Z2722,Z2722⟩,⟨Z3449,Z7756,Z3449,Z3449⟩⟩,⟨⟨Z921,(R (R Z4540 u56 56) u96 96),Z921,Z921⟩,⟨(R u101 Z1936 101),Z6069,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u57 Z2916 57),(R Z7059 u99 99),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4060 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4720 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R u108 (R Z2271 u76 76) 108) u112 112),(R (R Z6616 u52 52) u116 116),(R (R u108 (R Z2271 u76 76) 108) u112 112),(R (R u108 (R Z2271 u76 76) 108) u112 112)⟩,⟨Z3178,Z7281,Z3178,Z3178⟩⟩,⟨⟨Z326,(R Z4272 u96 96),Z326,Z326⟩,⟨Z1467,(R (R Z5424 u22 22) u112 112),Z1467,Z1467⟩,⟨(R u121 Z2516 121),(R (R Z6802 u52 52) u116 116),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3295,(R (R (R Z7593 u52 52) u85 85) u116 116),Z3295,Z3295⟩⟩,⟨⟨(R u80 (R u78 Z701 78) 80),Z4434,(R u80 (R u78 Z701 78) 80),(R u80 (R u78 Z701 78) 80)⟩,⟨Z1763,(R (R Z5748 u56 56) u96 96),Z1763,Z1763⟩,⟨Z2790,(R (R Z6955 u52 52) u116 116),Z2790,Z2790⟩,⟨Z3521,(R Z7786 u99 99),Z3521,Z3521⟩⟩,⟨⟨(R u27 Z947 27),Z4582,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u37 Z1973 37),Z6201,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2940 121),(R Z7104 u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4096 u76 76) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1353,(R Z4988 u76 76),Z1353,Z1353⟩,⟨(R u101 Z2316 101),(R (R Z6691 u52 52) u116 116),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3199,(R (R Z7358 u52 52) u116 116),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z434 65),Z4308,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1525 u14 14) u22 22),(R (R Z5463 u22 22) u96 96),(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨Z2584,Z6845,Z2584,Z2584⟩,⟨Z3341,(R Z7620 u85 85),Z3341,Z3341⟩⟩,⟨⟨Z739,(R Z4472 u96 96),Z739,Z739⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5858 u56 56),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2806,(R Z6992 u99 99),Z2806,Z2806⟩,⟨Z3575,(R (R Z7808 u52 52) u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u24 Z1006 24),Z4614,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u72 Z2053 72),(R Z6366 u99 99),(R u72 Z2053 72),(R u72 Z2053 72)⟩,⟨(R u121 Z2973 121),(R (R Z7148 u52 52) u116 116),(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4196 u22 22) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z1379 91),(R Z5237 u79 79),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u78 Z2374 78),Z6730,(R u78 Z2374 78),(R u78 Z2374 78)⟩,⟨Z3234,(R (R Z7393 u52 52) u116 116),Z3234,Z3234⟩⟩,⟨⟨(R u78 Z504 78),(R (R Z4355 u22 22) u56 56),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u27 Z1564 27),(R Z5507 u22 22),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2633,(R (R Z6870 u52 52) u116 116),Z2633,Z2633⟩,⟨Z3390,(R (R Z7727 u52 52) u116 116),Z3390,Z3390⟩⟩,⟨⟨Z885,Z4510,Z885,Z885⟩,⟨(R u101 Z1891 101),Z5998,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2853,Z7015,Z2853,Z2853⟩,⟨Z3632,(R (R Z7851 u52 52) u116 116),Z3632,Z3632⟩⟩,⟨⟨Z1140,Z4646,Z1140,Z1140⟩,⟨Z2135,(R Z6497 u99 99),Z2135,Z2135⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7185,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1198 u85 85) u88 88),Z4688,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2188,(R Z6582 u99 99),Z2188,Z2188⟩,⟨(R u121 Z3137 121),(R Z7260 u99 99),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z247,(R Z4252 u79 79),Z247,Z247⟩,⟨(R u27 Z1401 27),(R Z5371 u96 96),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2437,(R (R Z6760 u52 52) u116 116),Z2437,Z2437⟩,⟨Z3268,(R (R Z7542 u52 52) u116 116),Z3268,Z3268⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z4407 u56 56),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1712,(R Z5691 u112 112),Z1712,Z1712⟩,⟨(R u101 Z2738 101),Z6914,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3483,(R (R Z7764 u52 52) u116 116),Z3483,Z3483⟩⟩,⟨⟨Z927,(R Z4548 u96 96),Z927,Z927⟩,⟨(R u101 Z1940 101),(R (R Z6086 u52 52) u116 116),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u57 Z2924 57),Z7065,(R u57 Z2924 57),(R u57 Z2924 57)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4070 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1307,Z4728,Z1307,Z1307⟩,⟨(R (R u108 (R Z2275 u76 76) 108) u112 112),Z6623,(R (R u108 (R Z2275 u76 76) 108) u112 112),(R (R u108 (R Z2275 u76 76) 108) u112 112)⟩,⟨Z3182,(R (R Z7288 u52 52) u116 116),Z3182,Z3182⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4280,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R Z1494 u85 85),(R Z5434 u22 22),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2537,(R (R Z6809 u85 85) u99 99),Z2537,Z2537⟩,⟨(R (R Z3314 u96 96) u112 112),(R (R Z7600 u85 85) u99 99),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z4444 u112 112),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1782,(R Z5772 u112 112),Z1782,Z1782⟩,⟨Z2794,(R Z6961 u85 85),Z2794,Z2794⟩,⟨Z3546,(R Z7790 u99 99),Z3546,Z3546⟩⟩,⟨⟨(R u91 Z971 91),Z4587,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1988 101),(R (R Z6219 u52 52) u116 116),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u121 Z2945 121),Z7126,(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4104 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1357,(R (R Z5052 u56 56) u76 76),Z1357,Z1357⟩,⟨Z2325,Z6713,Z2325,Z2325⟩,⟨Z3203,(R (R (R Z7366 u52 52) u99 99) u116 116),Z3203,Z3203⟩⟩,⟨⟨(R u65 Z447 65),(R Z4316 u22 22),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u78 Z1534 78),(R Z5472 u22 22),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R Z2588 u116 116),(R Z6851 u99 99),(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3359,(R (R (R Z7627 u52 52) u85 85) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R Z747 u16 16),Z4482,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u108 Z1862 108),Z5954,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2829 u56 56),(R Z7001 u99 99),(R Z2829 u56 56),(R Z2829 u56 56)⟩,⟨Z3589,(R (R Z7813 u52 52) u116 116),Z3589,Z3589⟩⟩,⟨⟨(R Z1036 u88 88),(R Z4622 u112 112),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u57 Z2070 57),Z6384,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2977 121),(R (R Z7159 u52 52) u116 116),(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z3805⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4212 u79 79) u96 96),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z1383 91),(R Z5314 u22 22),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2388,Z6738,Z2388,Z2388⟩,⟨Z3240,(R Z7493 u85 85),Z3240,Z3240⟩⟩,⟨⟨(R u27 Z518 27),(R Z4362 u22 22),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1572 27),Z5550,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2645 u99 99) u116 116),(R (R Z6880 u52 52) u116 116),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3417,(R Z7735 u99 99),Z3417,Z3417⟩⟩,⟨⟨(R Z904 u22 22),(R Z4518 u96 96),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u101 Z1895 101),(R (R Z6016 u52 52) u116 116),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2857,(R (R Z7027 u52 52) u116 116),Z2857,Z2857⟩,Z3639⟩,⟨⟨(R (R Z1144 u85 85) u88 88),(R Z4654 u112 112),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R Z2141 u44 44),(R Z6535 u99 99),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R Z3074 u52 52),Z7207,(R Z3074 u52 52),(R Z3074 u52 52)⟩,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 Z1151 24),(R Z4662 u112 112),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u108 Z2154 108),(R (R Z6554 u52 52) u116 116),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u108 Z3097 108),(R Z7221 u85 85),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u72 Z173 72),(R Z4224 u79 79),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u91 Z1389 91),(R (R Z5320 u22 22) u112 112),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2398,Z6746,Z2398,Z2398⟩,⟨Z3251,(R Z7522 u99 99),Z3251,Z3251⟩⟩,⟨⟨(R u27 Z531 27),(R Z4380 u96 96),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u24 Z1608 24),(R (R Z5604 u56 56) u96 96),(R u24 Z1608 24),(R u24 Z1608 24)⟩,⟨(R u37 Z2708 37),(R Z6892 u99 99),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3437,Z7742,Z3437,Z3437⟩⟩,⟨⟨Z910,(R (R Z4528 u96 96) u112 112),Z910,Z910⟩,⟨(R u101 Z1901 101),(R Z6050 u85 85),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2899,Z7035,Z2899,Z2899⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3891,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),Z4702,(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56)⟩,⟨Z2209,(R Z6593 u99 99),Z2209,Z2209⟩,⟨(R u121 Z3150 121),Z7266,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),Z4259,(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨(R u91 Z1424 91),(R (R Z5399 u56 56) u112 112),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2458 u16 16) u44 44),(R Z6770 u99 99),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3277,Z7554,Z3277,Z3277⟩⟩,⟨⟨(R Z642 u14 14),Z4420,(R Z642 u14 14),(R Z642 u14 14)⟩,⟨(R Z1737 u38 38),(R Z5715 u96 96),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R Z6928 u52 52) u116 116),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,⟨Z3495,(R Z7773 u99 99),Z3495,Z3495⟩⟩,⟨⟨Z933,(R Z4562 u112 112),Z933,Z933⟩,⟨(R u37 Z1960 37),(R (R Z6153 u52 52) u116 116),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2931 121),Z7087,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4080 u76 76) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1330,(R Z4942 u76 76),Z1330,Z1330⟩,⟨(R u37 Z2294 37),(R (R Z6657 u52 52) u116 116),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3192,(R Z7324 u85 85),Z3192,Z3192⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4292,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1500,(R (R Z5450 u22 22) u56 56),Z1500,Z1500⟩,⟨Z2561,(R Z6816 u85 85),Z2561,Z2561⟩,⟨Z3321,(R Z7606 u85 85),Z3321,Z3321⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R Z4456 u56 56),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1791,Z5788,Z1791,Z1791⟩,⟨Z2799,(R (R (R Z6967 u52 52) u85 85) u116 116),Z2799,Z2799⟩,⟨Z3564,(R Z7795 u99 99),Z3564,Z3564⟩⟩,⟨⟨(R u91 Z982 91),(R Z4596 u112 112),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2011,(R Z6259 u99 99),Z2011,Z2011⟩,⟨(R u57 Z2950 57),(R Z7139 u99 99),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4114 u76 76),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u27 Z1367 27),(R (R Z5204 u56 56) u79 79),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2341,(R Z6722 u99 99),Z2341,Z2341⟩,⟨Z3208,Z7372,Z3208,Z3208⟩⟩,⟨⟨Z463,(R (R Z4328 u22 22) u96 96),Z463,Z463⟩,⟨(R u78 Z1546 78),(R (R Z5491 u22 22) u112 112),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R Z2593 u116 116),Z6857,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3378,(R Z7699 u99 99),Z3378,Z3378⟩⟩,⟨⟨(R u1 Z842 1),Z4494,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u37 Z1881 37),Z5986,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2839,(R Z7007 u99 99),Z2839,Z2839⟩,⟨Z3603,(R (R Z7833 u52 52) u116 116),Z3603,Z3603⟩⟩,⟨⟨Z1060,Z4632,Z1060,Z1060⟩,⟨(R u121 Z2106 121),(R Z6418 u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2982 121),(R (R Z7168 u52 52) u116 116),(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3866,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u24 Z1158 24),(R Z4670 u112 112),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u108 Z2158 108),(R Z6570 u99 99),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 Z3110 57),(R Z7239 u99 99),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4232 u79 79),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1394,Z5327,Z1394,Z1394⟩,⟨Z2420,(R Z6751 u85 85),Z2420,Z2420⟩,⟨Z3258,(R Z7531 u99 99),Z3258,Z3258⟩⟩,⟨⟨Z567,Z4390,Z567,Z567⟩,⟨(R Z1629 u16 16),Z5616,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u37 Z2716 37),Z6901,(R u37 Z2716 37),(R u37 Z2716 37)⟩,⟨Z3445,Z7746,Z3445,Z3445⟩⟩,⟨⟨Z916,(R Z4536 u96 96),Z916,Z916⟩,⟨(R u101 Z1932 101),(R Z6066 u99 99),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R (R Z2910 u88 88) u116 116),(R (R Z7049 u52 52) u116 116),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3946 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4710 u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2257 108),(R (R Z6613 u52 52) u116 116),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3173,Z7270,Z3173,Z3173⟩⟩,⟨⟨(R Z322 u8 8),Z4266,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1455,(R Z5413 u56 56),Z1455,Z1455⟩,⟨(R u57 Z2490 57),(R Z6793 u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R Z3289 u56 56),(R (R (R Z7584 u52 52) u85 85) u116 116),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R Z4428 u96 96),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1760,(R (R Z5736 u96 96) u112 112),Z1760,Z1760⟩,⟨Z2780,Z6951,Z2780,Z2780⟩,⟨Z3515,(R (R (R Z7783 u52 52) u99 99) u116 116),Z3515,Z3515⟩⟩,⟨⟨(R u27 Z938 27),(R Z4574 u56 56),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u37 Z1970 37),(R Z6181 u85 85),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2935 121),(R (R Z7098 u85 85) u99 99),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4090 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1348,(R (R Z4964 u22 22) u76 76),Z1348,Z1348⟩,⟨(R u101 Z2310 101),(R (R Z6675 u52 52) u116 116),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3196,(R Z7344 u99 99),Z3196,Z3196⟩⟩,⟨⟨(R u1 Z411 1),Z4302,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1513,(R (R (R Z5460 u22 22) u56 56) u96 96),Z1513,Z1513⟩,⟨Z2573,(R (R Z6835 u52 52) u116 116),Z2573,Z2573⟩,⟨Z3327,(R Z7610 u85 85),Z3327,Z3327⟩⟩,⟨⟨(R u78 Z722 78),Z4466,(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1825,(R Z5850 u112 112),Z1825,Z1825⟩,⟨Z2803,(R Z6983 u99 99),Z2803,Z2803⟩,⟨Z3570,Z7805,Z3570,Z3570⟩⟩,⟨⟨(R u24 Z1000 24),(R Z4606 u56 56),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6285,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2954 57),(R Z7143 u99 99),(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4190 u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z1374 27),(R (R (R Z5218 u22 22) u56 56) u79 79),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R (R Z2354 u14 14) u38 38),(R (R Z6727 u52 52) u116 116),(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,⟨Z3219,(R (R Z7384 u52 52) u116 116),Z3219,Z3219⟩⟩,⟨⟨(R u78 Z491 78),(R (R Z4344 u22 22) u112 112),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u27 Z1558 27),(R (R Z5504 u22 22) u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2616 u52 52),Z6861,(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3385,(R (R Z7708 u52 52) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z866 65),Z4504,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5994 u99 99),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2849,(R (R Z7012 u52 52) u116 116),Z2849,Z2849⟩,⟨Z3616,(R (R Z7844 u52 52) u116 116),Z3616,Z3616⟩⟩,⟨⟨(R Z1067 u22 22),Z4640,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z2122,(R Z6445 u85 85),Z2122,Z2122⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7172,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3875,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z4680 u56 56),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨Z2168,(R Z6578 u99 99),Z2168,Z2168⟩,⟨(R u57 Z3118 57),Z7249,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4244 u79 79),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u27 Z1398 27),Z5353,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R Z2432 u79 79) u112 112),Z6756,(R (R Z2432 u79 79) u112 112),(R (R Z2432 u79 79) u112 112)⟩,⟨Z3264,(R Z7536 u99 99),Z3264,Z3264⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4400,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z5659 u56 56) u96 96),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u101 Z2729 101),Z6909,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3460,(R (R Z7759 u52 52) u116 116),Z3460,Z3460⟩⟩,⟨⟨Z922,(R Z4542 u96 96),Z922,Z922⟩,⟨(R u101 Z1937 101),Z6070,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 Z2917 57),Z7060,(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4062 u22 22) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4722,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R u108 (R Z2272 u76 76) 108) u112 112),Z6618,(R (R u108 (R Z2272 u76 76) 108) u112 112),(R (R u108 (R Z2272 u76 76) 108) u112 112)⟩,⟨Z3179,Z7282,Z3179,Z3179⟩⟩,⟨⟨(R u72 Z332 72),Z4274,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1469,(R (R Z5427 u22 22) u56 56),Z1469,Z1469⟩,⟨(R u121 Z2519 121),Z6805,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3301,(R Z7594 u85 85),Z3301,Z3301⟩⟩,⟨⟨(R u78 Z704 78),Z4436,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1771,(R (R Z5749 u56 56) u96 96),Z1771,Z1771⟩,⟨Z2791,Z6956,Z2791,Z2791⟩,⟨Z3524,(R (R (R Z7787 u52 52) u99 99) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u27 Z951 27),Z4584,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u37 Z1974 37),Z6202,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2941 121),(R Z7106 u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3747⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4098 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1354,(R (R Z5002 u76 76) u96 96),Z1354,Z1354⟩,⟨(R u101 Z2317 101),(R (R Z6694 u52 52) u116 116),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3200,(R Z7362 u99 99),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z437 65),Z4310,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1526 u14 14) u22 22),(R (R Z5466 u22 22) u112 112),(R (R Z1526 u14 14) u22 22),(R (R Z1526 u14 14) u22 22)⟩,⟨Z2585,Z6846,Z2585,Z2585⟩,⟨Z3351,(R Z7622 u85 85),Z3351,Z3351⟩⟩,⟨⟨Z742,Z4474,Z742,Z742⟩,⟨(R u108 Z1855 108),(R Z5869 u56 56),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2824,Z6993,Z2824,Z2824⟩,⟨Z3577,Z7809,Z3577,Z3577⟩⟩,⟨⟨(R Z1013 u52 52),Z4616,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u72 Z2056 72),Z6370,(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨(R u121 Z2974 121),Z7149,(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z3789⟩⟩,⟨⟨⟨Z141,(R Z4200 u79 79),Z141,Z141⟩,⟨(R u91 Z1380 91),(R (R Z5258 u79 79) u96 96),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2376 u112 112),Z6731,(R Z2376 u112 112),(R Z2376 u112 112)⟩,⟨Z3236,(R (R Z7394 u52 52) u116 116),Z3236,Z3236⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4356 u22 22) u56 56),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u27 Z1565 27),(R Z5508 u22 22),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2641 u99 99) u116 116),(R (R Z6874 u52 52) u116 116),(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,⟨Z3408,(R (R Z7728 u52 52) u116 116),Z3408,Z3408⟩⟩,⟨⟨Z887,Z4512,Z887,Z887⟩,⟨(R u101 Z1892 101),Z5999,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2854,(R (R Z7023 u52 52) u116 116),Z2854,Z2854⟩,Z3633⟩,⟨⟨Z1141,Z4648,Z1141,Z1141⟩,⟨Z2137,(R Z6498 u99 99),Z2137,Z2137⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7202 u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1199 u88 88),Z4692,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2193 u44 44),(R (R (R Z6585 u52 52) u99 99) u116 116),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z3138 121),(R (R (R Z7261 u52 52) u99 99) u116 116),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),(R Z4254 u22 22),(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨(R u27 Z1402 27),Z5373,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2438,Z6761,Z2438,Z2438⟩,⟨Z3270,Z7543,Z3270,Z3270⟩⟩,⟨⟨Z618,(R Z4408 u56 56),Z618,Z618⟩,⟨Z1726,(R Z5708 u96 96),Z1726,Z1726⟩,⟨(R u101 Z2740 101),Z6915,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3486,(R (R Z7765 u52 52) u116 116),Z3486,Z3486⟩⟩,⟨⟨Z929,(R Z4550 u96 96),Z929,Z929⟩,⟨(R u101 Z1941 101),(R (R Z6087 u52 52) u116 116),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z2925 57),Z7066,(R u57 Z2925 57),(R u57 Z2925 57)⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4072 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1319,Z4730,Z1319,Z1319⟩,⟨Z2276,Z6624,Z2276,Z2276⟩,⟨Z3184,(R (R Z7289 u52 52) u116 116),Z3184,Z3184⟩⟩,⟨⟨(R u72 Z383 72),Z4282,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R Z1495 u85 85),(R (R Z5436 u22 22) u112 112),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2541,(R Z6810 u85 85),Z2541,Z2541⟩,⟨(R (R Z3315 u96 96) u112 112),(R (R (R (R Z7601 u52 52) u85 85) u99 99) u116 116),(R (R Z3315 u96 96) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4448,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1786,(R Z5773 u112 112),Z1786,Z1786⟩,⟨Z2795,(R (R Z6962 u85 85) u99 99),Z2795,Z2795⟩,⟨Z3547,(R (R (R Z7791 u52 52) u99 99) u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u91 Z973 91),Z4588,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1998 101),(R (R Z6220 u52 52) u116 116),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2946,(R Z7128 u99 99),Z2946,Z2946⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4106 u56 56) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1358,(R (R Z5193 u22 22) u79 79),Z1358,Z1358⟩,⟨Z2329,Z6714,Z2329,Z2329⟩,⟨Z3204,(R Z7367 u99 99),Z3204,Z3204⟩⟩,⟨⟨(R u65 Z450 65),(R Z4320 u22 22),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1535,(R Z5479 u22 22),Z1535,Z1535⟩,⟨(R Z2589 u116 116),(R (R (R Z6852 u52 52) u99 99) u116 116),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3372,(R (R (R Z7628 u52 52) u85 85) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R Z748 u16 16),Z4484,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1867 u99 99) u116 116),Z5962,(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R Z2830 u56 56),(R Z7003 u99 99),(R Z2830 u56 56),(R Z2830 u56 56)⟩,⟨Z3591,(R (R Z7814 u52 52) u116 116),Z3591,Z3591⟩⟩,⟨⟨(R (R Z1037 u88 88) u116 116),(R Z4624 u112 112),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u121 Z2093 121),(R (R Z6386 u52 52) u116 116),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2978 121),Z7160,(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z3810⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4214 u79 79),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u91 Z1384 91),(R Z5315 u22 22),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2389,(R Z6739 u99 99),Z2389,Z2389⟩,⟨Z3241,(R Z7495 u85 85),Z3241,Z3241⟩⟩,⟨⟨(R u27 Z522 27),(R Z4364 u22 22),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1590 91),(R (R Z5568 u56 56) u112 112),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2646 u99 99),Z6882,(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3432,(R (R (R Z7737 u52 52) u99 99) u116 116),Z3432,Z3432⟩⟩,⟨⟨(R Z905 u22 22),(R Z4520 u96 96),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u101 Z1896 101),Z6026,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2858,Z7029,Z2858,Z2858⟩,Z3641⟩,⟨⟨(R (R Z1145 u85 85) u88 88),(R Z4656 u112 112),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u108 Z2144 108),(R Z6536 u99 99),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7209,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3862,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u24 Z1152 24),(R Z4664 u112 112),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u108 Z2155 108),(R (R Z6556 u52 52) u116 116),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R Z3100 u116 116),(R Z7222 u85 85),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u72 Z174 72),(R (R Z4226 u79 79) u112 112),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u91 Z1390 91),(R (R Z5323 u22 22) u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2401,Z6747,Z2401,Z2401⟩,⟨Z3252,Z7523,Z3252,Z3252⟩⟩,⟨⟨(R u91 Z554 91),Z4382,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u24 Z1617 24),Z5608,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u37 Z2710 37),Z6893,(R u37 Z2710 37),(R u37 Z2710 37)⟩,⟨Z3439,Z7743,Z3439,Z3439⟩⟩,⟨⟨Z911,(R Z4530 u96 96),Z911,Z911⟩,⟨(R u101 Z1902 101),(R Z6052 u85 85),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z7044 u99 99),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3914 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),Z4704,(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56)⟩,⟨(R Z2222 u99 99),(R Z6595 u99 99),(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨Z3155,Z7267,Z3155,Z3155⟩⟩,⟨⟨Z300,Z4260,Z300,Z300⟩,⟨(R u91 Z1429 91),(R Z5400 u112 112),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2460 u16 16) u44 44),Z6771,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3280,Z7555,Z3280,Z3280⟩⟩,⟨⟨(R Z643 u14 14),Z4422,(R Z643 u14 14),(R Z643 u14 14)⟩,⟨Z1752,(R Z5716 u96 96),Z1752,Z1752⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z6930,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,⟨Z3508,(R Z7774 u99 99),Z3508,Z3508⟩⟩,⟨⟨Z934,(R Z4564 u112 112),Z934,Z934⟩,⟨(R u37 Z1961 37),(R (R Z6154 u52 52) u116 116),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2932 121),Z7089,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4084 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1331,(R (R Z4945 u76 76) u112 112),Z1331,Z1331⟩,⟨(R u37 Z2296 37),(R (R Z6658 u52 52) u116 116),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3193,(R Z7326 u85 85),Z3193,Z3193⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4294,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1501,(R Z5452 u22 22),Z1501,Z1501⟩,⟨(R Z2562 u52 52),(R Z6817 u85 85),(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3322,(R Z7607 u85 85),Z3322,Z3322⟩⟩,⟨⟨(R u78 Z714 78),Z4460,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1818,(R (R Z5847 u56 56) u112 112),Z1818,Z1818⟩,⟨Z2800,(R Z6968 u85 85),Z2800,Z2800⟩,⟨Z3566,(R Z7796 u99 99),Z3566,Z3566⟩⟩,⟨⟨Z985,Z4598,Z985,Z985⟩,⟨(R (R Z2032 u38 38) u56 56),Z6262,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u57 Z2951 57),(R Z7140 u99 99),(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4116 u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u27 Z1369 27),(R Z5205 u79 79),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R Z2350 u38 38),Z6723,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3209,(R (R Z7373 u52 52) u116 116),Z3209,Z3209⟩⟩,⟨⟨Z475,(R Z4336 u22 22),Z475,Z475⟩,⟨(R Z1548 u96 96),(R (R Z5492 u22 22) u112 112),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2594,Z6858,Z2594,Z2594⟩,⟨Z3380,(R (R (R Z7701 u52 52) u99 99) u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u1 Z849 1),Z4496,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R u37 Z1882 37),Z5989,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2840,(R Z7008 u99 99),Z2840,Z2840⟩,⟨Z3613,(R (R Z7837 u52 52) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R Z1063 u22 22),(R Z4634 u56 56),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R u121 Z2109 121),(R Z6425 u85 85),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2998,(R (R Z7169 u52 52) u116 116),Z2998,Z2998⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3868,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1164,(R Z4672 u112 112),Z1164,Z1164⟩,⟨(R u108 Z2159 108),(R Z6571 u99 99),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z3111 57),Z7242,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4234 u79 79),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u27 Z1395 27),Z5328,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2429 u112 112),Z6753,(R Z2429 u112 112),(R Z2429 u112 112)⟩,⟨Z3259,(R Z7533 u99 99),Z3259,Z3259⟩⟩,⟨⟨Z579,Z4392,Z579,Z579⟩,⟨Z1659,(R Z5636 u112 112),Z1659,Z1659⟩,⟨(R u37 Z2719 37),Z6903,(R u37 Z2719 37),(R u37 Z2719 37)⟩,⟨Z3446,Z7747,Z3446,Z3446⟩⟩,⟨⟨Z918,(R (R Z4538 u56 56) u96 96),Z918,Z918⟩,⟨(R u101 Z1933 101),(R Z6067 u99 99),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R (R Z2911 u88 88) u116 116),Z7050,(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3950,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4712 u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2263 108),(R (R Z6614 u52 52) u116 116),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3174,Z7278,Z3174,Z3174⟩⟩,⟨⟨(R Z323 u8 8),Z4268,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1457,(R Z5414 u56 56),Z1457,Z1457⟩,⟨(R u57 Z2499 57),Z6796,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3291,(R (R Z7588 u85 85) u99 99),Z3291,Z3291⟩⟩,⟨⟨(R u80 (R u78 Z699 78) 80),Z4430,(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨Z1761,(R (R Z5737 u96 96) u112 112),Z1761,Z1761⟩,⟨Z2783,Z6953,Z2783,Z2783⟩,⟨Z3517,(R Z7784 u99 99),Z3517,Z3517⟩⟩,⟨⟨(R u27 Z941 27),(R Z4576 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1971 37),(R Z6198 u99 99),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2936 121),(R Z7099 u85 85),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4092 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1350,(R (R Z4965 u22 22) u76 76),Z1350,Z1350⟩,⟨(R u101 Z2311 101),(R (R Z6689 u52 52) u116 116),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3197,Z7354,Z3197,Z3197⟩⟩,⟨⟨(R u1 Z417 1),Z4304,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R (R Z1521 u14 14) u22 22),(R (R Z5461 u22 22) u96 96),(R (R Z1521 u14 14) u22 22),(R (R Z1521 u14 14) u22 22)⟩,⟨Z2574,Z6843,Z2574,Z2574⟩,⟨Z3337,(R Z7611 u85 85),Z3337,Z3337⟩⟩,⟨⟨Z735,Z4468,Z735,Z735⟩,⟨Z1831,(R Z5851 u112 112),Z1831,Z1831⟩,⟨Z2804,(R (R Z6988 u52 52) u116 116),Z2804,Z2804⟩,⟨Z3572,Z7806,Z3572,Z3572⟩⟩,⟨⟨(R u24 Z1001 24),(R Z4608 u56 56),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z6352 u85 85),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2955 57),(R Z7144 u99 99),(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4192 u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z1377 27),(R (R Z5220 u22 22) u79 79),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R Z2355 u14 14) u38 38),Z6728,(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,⟨Z3232,(R (R Z7388 u52 52) u116 116),Z3232,Z3232⟩⟩,⟨⟨(R u78 Z492 78),(R Z4348 u22 22),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u27 Z1559 27),(R (R Z5505 u22 22) u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2618 u52 52),Z6862,(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3386,(R (R Z7719 u52 52) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R Z878 u85 85),Z4506,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 Z1889 101),(R Z5996 u99 99),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2850,Z7013,Z2850,Z2850⟩,⟨Z3619,(R (R Z7849 u52 52) u116 116),Z3619,Z3619⟩⟩,⟨⟨Z1138,Z4642,Z1138,Z1138⟩,⟨Z2126,Z6494,Z2126,Z2126⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7180,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3876,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1196 u85 85) u88 88),Z4684,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2170,(R Z6579 u99 99),Z2170,Z2170⟩,⟨(R u121 Z3132 121),(R (R Z7253 u52 52) u116 116),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4246 u79 79),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u27 Z1399 27),(R Z5359 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R Z2433 u79 79) u112 112),Z6758,(R (R Z2433 u79 79) u112 112),(R (R Z2433 u79 79) u112 112)⟩,⟨Z3265,(R Z7537 u99 99),Z3265,Z3265⟩⟩,⟨⟨(R Z589 u44 44),Z4402,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5668 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2732 101),Z6912,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3463,Z7760,Z3463,Z3463⟩⟩,⟨⟨Z924,(R Z4544 u96 96),Z924,Z924⟩,⟨(R u101 Z1938 101),Z6071,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z2918 57),Z7062,(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4064 u22 22) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4724,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 (R Z2273 u76 76) 108),Z6621,(R u108 (R Z2273 u76 76) 108),(R u108 (R Z2273 u76 76) 108)⟩,⟨Z3180,(R (R Z7283 u52 52) u116 116),Z3180,Z3180⟩⟩,⟨⟨(R Z352 u79 79),Z4276,(R Z352 u79 79),(R Z352 u79 79)⟩,⟨Z1470,(R Z5431 u22 22),Z1470,Z1470⟩,⟨(R u121 Z2523 121),(R Z6807 u85 85),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R Z3311 u112 112),(R (R Z7597 u85 85) u99 99),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩,⟨⟨(R u78 Z706 78),Z4438,(R u78 Z706 78),(R u78 Z706 78)⟩,⟨Z1773,Z5760,Z1773,Z1773⟩,⟨Z2792,Z6957,Z2792,Z2792⟩,⟨Z3525,(R Z7788 u99 99),Z3525,Z3525⟩⟩,⟨⟨(R u27 Z954 27),Z4585,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1986 101),(R (R Z6217 u52 52) u116 116),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u121 Z2942 121),(R Z7119 u99 99),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3749⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4100 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1355,(R (R Z5010 u76 76) u96 96),Z1355,Z1355⟩,⟨(R u101 Z2320 101),(R (R Z6696 u52 52) u116 116),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3201,(R Z7364 u99 99),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z441 65),Z4312,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1531,(R (R Z5469 u22 22) u56 56),Z1531,Z1531⟩,⟨Z2586,(R Z6848 u99 99),Z2586,Z2586⟩,⟨Z3352,(R (R (R Z7623 u52 52) u85 85) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R Z745 u16 16),Z4476,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1857,(R Z5870 u56 56),Z1857,Z1857⟩,⟨Z2825,Z6996,Z2825,Z2825⟩,⟨Z3578,Z7810,Z3578,Z3578⟩⟩,⟨⟨Z1018,Z4618,Z1018,Z1018⟩,⟨(R Z2058 u112 112),Z6372,(R Z2058 u112 112),(R Z2058 u112 112)⟩,⟨(R u121 Z2975 121),Z7150,(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z3791⟩⟩,⟨⟨⟨Z149,(R Z4202 u79 79),Z149,Z149⟩,⟨(R u91 Z1381 91),(R Z5276 u79 79),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2382,Z6732,Z2382,Z2382⟩,⟨Z3237,(R Z7490 u85 85),Z3237,Z3237⟩⟩,⟨⟨Z512,(R Z4358 u22 22),Z512,Z512⟩,⟨(R u27 Z1566 27),(R (R Z5535 u96 96) u112 112),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2642 u116 116),(R (R Z6878 u52 52) u116 116),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3413,(R (R Z7729 u52 52) u116 116),Z3413,Z3413⟩⟩,⟨⟨Z892,(R Z4514 u96 96),Z892,Z892⟩,⟨(R u101 Z1893 101),Z6006,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2855,Z7024,Z2855,Z2855⟩,Z3635⟩,⟨⟨(R (R Z1142 u85 85) u88 88),(R Z4650 u112 112),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R Z2138 u44 44),(R (R Z6518 u52 52) u116 116),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7205,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3883,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1200 u85 85),(R Z4694 u56 56),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2195 u44 44),(R (R (R Z6586 u52 52) u99 99) u116 116),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z3142 121),(R Z7262 u99 99),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),(R Z4255 u22 22),(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨(R u27 Z1403 27),(R Z5375 u112 112),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2443,Z6762,Z2443,Z2443⟩,⟨Z3271,Z7544,Z3271,Z3271⟩⟩,⟨⟨Z634,Z4410,Z634,Z634⟩,⟨Z1728,(R (R Z5710 u96 96) u112 112),Z1728,Z1728⟩,⟨(R Z2748 u85 85),(R Z6919 u85 85),(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3488,(R Z7770 u99 99),Z3488,Z3488⟩⟩,⟨⟨Z930,(R Z4552 u96 96),Z930,Z930⟩,⟨Z1957,(R (R Z6088 u52 52) u116 116),Z1957,Z1957⟩,⟨(R u57 Z2926 57),Z7067,(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4074 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1324,Z4732,Z1324,Z1324⟩,⟨(R u37 Z2278 37),Z6625,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3186,(R Z7311 u99 99),Z3186,Z3186⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4284,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1496,(R Z5441 u22 22),Z1496,Z1496⟩,⟨Z2547,(R Z6812 u85 85),Z2547,Z2547⟩,⟨(R (R Z3316 u96 96) u112 112),(R (R Z7602 u85 85) u99 99),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4450,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1787,(R Z5784 u56 56),Z1787,Z1787⟩,⟨Z2796,(R Z6963 u85 85),Z2796,Z2796⟩,⟨Z3550,(R (R (R Z7792 u52 52) u99 99) u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u91 Z977 91),Z4590,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1999 101),Z6225,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2947 57),Z7129,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3760⟩⟩,⟨⟨⟨Z88,(R (R Z4107 u56 56) u76 76),Z88,Z88⟩,⟨(R u27 Z1363 27),(R (R Z5197 u79 79) u96 96),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2330,Z6715,Z2330,Z2330⟩,⟨Z3205,(R Z7368 u99 99),Z3205,Z3205⟩⟩,⟨⟨Z455,(R Z4322 u22 22),Z455,Z455⟩,⟨(R u78 Z1536 78),(R (R Z5481 u22 22) u112 112),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R Z2590 u116 116),(R Z6853 u99 99),(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3373,(R (R (R Z7629 u52 52) u85 85) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R Z749 u16 16),(R Z4486 u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u37 Z1878 37),Z5963,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R Z2831 u56 56),(R Z7004 u99 99),(R Z2831 u56 56),(R Z2831 u56 56)⟩,⟨Z3593,Z7815,Z3593,Z3593⟩⟩,⟨⟨(R (R Z1038 u88 88) u116 116),Z4626,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u121 Z2096 121),Z6392,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2979 121),Z7162,(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z3811⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4216 u79 79),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u91 Z1385 91),(R (R Z5316 u22 22) u96 96),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2392,Z6742,Z2392,Z2392⟩,⟨Z3245,(R (R (R Z7497 u52 52) u85 85) u116 116),Z3245,Z3245⟩⟩,⟨⟨(R u27 Z524 27),(R Z4368 u22 22),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1592 91),(R Z5582 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2700,Z6884,Z2700,Z2700⟩,⟨Z3433,(R Z7738 u99 99),Z3433,Z3433⟩⟩,⟨⟨(R Z906 u22 22),(R Z4522 u96 96),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u101 Z1897 101),Z6034,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2887,(R (R Z7031 u52 52) u116 116),Z2887,Z2887⟩,Z3642⟩,⟨⟨(R Z1146 u85 85),(R (R Z4658 u56 56) u112 112),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u108 Z2145 108),Z6538,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R (R Z3077 u44 44) u52 52),(R (R Z7211 u52 52) u116 116),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3863,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z1154 24),(R Z4666 u112 112),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u108 Z2156 108),Z6558,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨Z3105,(R (R (R Z7223 u52 52) u85 85) u116 116),Z3105,Z3105⟩⟩,⟨⟨(R u72 Z186 72),(R (R Z4228 u79 79) u112 112),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u91 Z1391 91),(R Z5325 u22 22),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2403,Z6748,Z2403,Z2403⟩,⟨Z3253,Z7525,Z3253,Z3253⟩⟩,⟨⟨(R u91 Z558 91),Z4386,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u24 Z1621 24),(R Z5610 u112 112),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u37 Z2712 37),(R (R Z6897 u52 52) u116 116),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3441,(R (R Z7744 u52 52) u116 116),Z3441,Z3441⟩⟩,⟨⟨Z913,(R Z4532 u96 96),Z913,Z913⟩,⟨(R u101 Z1903 101),Z6058,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R (R Z2908 u88 88) u116 116),Z7045,(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3926,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),Z4706,(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56)⟩,⟨(R u108 Z2251 108),(R Z6600 u99 99),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3158,(R (R Z7268 u52 52) u116 116),Z3158,Z3158⟩⟩,⟨⟨Z317,Z4262,Z317,Z317⟩,⟨(R (R Z1446 u76 76) u96 96),(R Z5401 u112 112),(R (R Z1446 u76 76) u96 96),(R (R Z1446 u76 76) u96 96)⟩,⟨(R (R Z2461 u16 16) u44 44),Z6773,(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,⟨Z3283,(R Z7578 u85 85),Z3283,Z3283⟩⟩,⟨⟨Z644,Z4424,Z644,Z644⟩,⟨Z1755,(R (R (R Z5734 u56 56) u96 96) u112 112),Z1755,Z1755⟩,⟨(R (R Z2778 u22 22) u38 38),Z6948,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3512,(R Z7775 u99 99),Z3512,Z3512⟩⟩,⟨⟨Z935,Z4566,Z935,Z935⟩,⟨(R u37 Z1962 37),(R (R Z6155 u52 52) u116 116),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2933 121),(R (R Z7091 u52 52) u116 116),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4086 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1344,(R Z4949 u76 76),Z1344,Z1344⟩,⟨(R u101 Z2304 101),(R (R Z6659 u52 52) u116 116),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3194,(R (R (R Z7328 u52 52) u85 85) u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z4298 u56 56),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1504,(R (R Z5454 u22 22) u96 96),Z1504,Z1504⟩,⟨(R Z2563 u52 52),Z6829,(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3325,(R (R (R Z7608 u52 52) u85 85) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u78 Z716 78),Z4462,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1819,(R (R Z5848 u56 56) u112 112),Z1819,Z1819⟩,⟨Z2801,(R Z6969 u85 85),Z2801,Z2801⟩,⟨Z3568,Z7803,Z3568,Z3568⟩⟩,⟨⟨Z989,Z4600,Z989,Z989⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z6277 u52 52) u116 116),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 Z2952 57),(R (R (R Z7141 u52 52) u99 99) u116 116),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4118 u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u27 Z1371 27),(R (R Z5214 u22 22) u79 79),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R (R Z2351 u14 14) u38 38),Z6725,(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,⟨Z3210,Z7375,Z3210,Z3210⟩⟩,⟨⟨(R Z481 u14 14),(R Z4340 u22 22),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1553,(R (R Z5493 u22 22) u112 112),Z1553,Z1553⟩,⟨Z2606,(R (R Z6859 u52 52) u116 116),Z2606,Z2606⟩,⟨Z3382,(R Z7702 u99 99),Z3382,Z3382⟩⟩,⟨⟨Z852,(R Z4498 u56 56),Z852,Z852⟩,⟨(R u37 Z1883 37),Z5990,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2841,Z7010,Z2841,Z2841⟩,⟨Z3614,(R (R Z7838 u52 52) u116 116),Z3614,Z3614⟩⟩,⟨⟨(R Z1065 u22 22),(R Z4636 u56 56),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z2112,(R (R (R Z6433 u52 52) u85 85) u116 116),Z2112,Z2112⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7170,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3873,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1193,Z4676,Z1193,Z1193⟩,⟨Z2160,(R Z6572 u99 99),Z2160,Z2160⟩,⟨(R u57 Z3112 57),(R (R Z7244 u52 52) u116 116),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4236 u79 79),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u27 Z1396 27),Z5342,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R Z2430 u79 79) u112 112),Z6754,(R (R Z2430 u79 79) u112 112),(R (R Z2430 u79 79) u112 112)⟩,⟨Z3260,(R Z7534 u99 99),Z3260,Z3260⟩⟩,⟨⟨(R Z586 u16 16),(R Z4394 u112 112),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5648 u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u37 Z2720 37),(R Z6904 u85 85),(R u37 Z2720 37),(R u37 Z2720 37)⟩,⟨Z3447,(R (R Z7755 u52 52) u116 116),Z3447,Z3447⟩⟩,⟨⟨Z920,(R (R Z4539 u56 56) u96 96),Z920,Z920⟩,⟨(R u101 Z1934 101),(R Z6068 u99 99),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u57 Z2915 57),Z7052,(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4058 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4716 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R u108 Z2270 108) u112 112),(R (R Z6615 u52 52) u116 116),(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,⟨Z3175,(R (R Z7279 u52 52) u116 116),Z3175,Z3175⟩⟩,⟨⟨(R Z324 u8 8),(R Z4270 u96 96),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1461,Z5417,Z1461,Z1461⟩,⟨(R u57 Z2503 57),Z6798,(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3292,(R Z7589 u85 85),Z3292,Z3292⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),Z4432,(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨Z1762,(R (R Z5747 u56 56) u96 96),Z1762,Z1762⟩,⟨Z2784,Z6954,Z2784,Z2784⟩,⟨Z3519,(R Z7785 u99 99),Z3519,Z3519⟩⟩,⟨⟨(R u27 Z945 27),Z4580,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1972 37),(R Z6199 u99 99),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2939 121),(R (R (R Z7103 u52 52) u85 85) u116 116),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3743⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4094 u76 76) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1351,(R (R Z4975 u56 56) u76 76),Z1351,Z1351⟩,⟨(R u101 Z2313 101),(R (R Z6690 u52 52) u116 116),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3198,Z7356,Z3198,Z3198⟩⟩,⟨⟨Z429,Z4306,Z429,Z429⟩,⟨(R (R Z1524 u14 14) u22 22),(R (R Z5462 u22 22) u96 96),(R (R Z1524 u14 14) u22 22),(R (R Z1524 u14 14) u22 22)⟩,⟨Z2577,(R (R Z6844 u52 52) u116 116),Z2577,Z2577⟩,⟨Z3339,(R (R (R Z7619 u52 52) u85 85) u116 116),Z3339,Z3339⟩⟩,⟨⟨Z738,(R Z4470 u96 96),Z738,Z738⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5852 u112 112),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2805,Z6990,Z2805,Z2805⟩,⟨Z3574,Z7807,Z3574,Z3574⟩⟩,⟨⟨Z1003,Z4612,Z1003,Z1003⟩,⟨(R u72 Z2044 72),Z6362,(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨(R u57 Z2956 57),Z7146,(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4194 u22 22) u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z1378 91),(R (R Z5221 u22 22) u79 79),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2361,Z6729,Z2361,Z2361⟩,⟨Z3233,(R (R Z7392 u52 52) u116 116),Z3233,Z3233⟩⟩,⟨⟨Z495,(R Z4352 u22 22),Z495,Z495⟩,⟨(R u27 Z1560 27),(R Z5506 u22 22),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2619 u52 52),Z6869,(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3388,(R (R Z7723 u52 52) u116 116),Z3388,Z3388⟩⟩,⟨⟨Z883,Z4508,Z883,Z883⟩,⟨(R u101 Z1890 101),Z5997,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2852,Z7014,Z2852,Z2852⟩,⟨Z3620,(R (R Z7850 u52 52) u116 116),Z3620,Z3620⟩⟩,⟨⟨Z1139,Z4644,Z1139,Z1139⟩,⟨Z2134,Z6496,Z2134,Z2134⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7184 u52 52) u116 116),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3879,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1197 u85 85) u88 88),Z4686,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2181,(R Z6580 u99 99),Z2181,Z2181⟩,⟨(R u121 Z3136 121),(R Z7257 u99 99),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4248 u79 79),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z1400 27),(R (R Z5369 u56 56) u96 96),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2434 u79 79),Z6759,(R Z2434 u79 79),(R Z2434 u79 79)⟩,⟨Z3267,(R Z7538 u99 99),Z3267,Z3267⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4406 u56 56),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5671,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 Z2734 101),(R (R Z6913 u52 52) u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3467,(R (R Z7763 u52 52) u116 116),Z3467,Z3467⟩⟩,⟨⟨Z926,(R Z4546 u96 96),Z926,Z926⟩,⟨(R u101 Z1939 101),(R (R Z6085 u52 52) u116 116),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u57 Z2923 57),(R (R Z7064 u52 52) u116 116),(R u57 Z2923 57),(R u57 Z2923 57)⟩,Z3690⟩⟩,⟨⟨⟨Z35,(R Z4066 u76 76),Z35,Z35⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4726,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R u108 (R Z2274 u76 76) 108) u112 112),Z6622,(R (R u108 (R Z2274 u76 76) 108) u112 112),(R (R u108 (R Z2274 u76 76) 108) u112 112)⟩,⟨Z3181,(R (R Z7287 u52 52) u116 116),Z3181,Z3181⟩⟩,⟨⟨(R u72 Z380 72),Z4278,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1477,(R (R Z5432 u22 22) u96 96),Z1477,Z1477⟩,⟨(R u121 Z2529 121),(R Z6808 u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R (R Z3313 u96 96) u112 112),(R (R Z7599 u85 85) u99 99),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨(R u78 Z707 78),(R Z4442 u112 112),(R u78 Z707 78),(R u78 Z707 78)⟩,⟨Z1775,(R Z5771 u112 112),Z1775,Z1775⟩,⟨Z2793,(R Z6960 u85 85),Z2793,Z2793⟩,⟨Z3545,(R Z7789 u99 99),Z3545,Z3545⟩⟩,⟨⟨(R u91 Z967 91),Z4586,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1987 101),(R (R Z6218 u52 52) u116 116),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u121 Z2943 121),(R (R Z7124 u52 52) u116 116),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4102 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1356,(R Z5020 u76 76),Z1356,Z1356⟩,⟨(R u101 Z2322 101),(R (R Z6698 u52 52) u116 116),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3202,(R Z7365 u99 99),Z3202,Z3202⟩⟩,⟨⟨(R u65 Z443 65),(R Z4314 u22 22),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u78 Z1532 78),(R Z5470 u22 22),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2587,(R Z6850 u99 99),Z2587,Z2587⟩,⟨Z3353,(R Z7626 u85 85),Z3353,Z3353⟩⟩,⟨⟨(R Z746 u16 16),Z4480,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u108 Z1859 108),(R Z5871 u56 56),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2827 u56 56),(R (R Z6997 u52 52) u116 116),(R Z2827 u56 56),(R Z2827 u56 56)⟩,⟨Z3579,(R (R Z7812 u52 52) u116 116),Z3579,Z3579⟩⟩,⟨⟨Z1029,Z4620,Z1029,Z1029⟩,⟨(R u57 Z2067 57),Z6380,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2976 121),Z7151,(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z3792⟩⟩,⟨⟨⟨Z161,(R Z4204 u79 79),Z161,Z161⟩,⟨(R u91 Z1382 91),(R Z5313 u22 22),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2386,(R Z6735 u85 85),Z2386,Z2386⟩,⟨Z3239,(R Z7491 u85 85),Z3239,Z3239⟩⟩,⟨⟨(R u27 Z515 27),(R Z4360 u22 22),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u27 Z1570 27),(R (R Z5538 u56 56) u96 96),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R Z2644 u99 99) u116 116),(R (R Z6879 u52 52) u116 116),(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,⟨Z3415,(R Z7733 u99 99),Z3415,Z3415⟩⟩,⟨⟨Z898,(R Z4516 u96 96),Z898,Z898⟩,⟨(R u101 Z1894 101),(R (R Z6014 u52 52) u116 116),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2856,Z7025,Z2856,Z2856⟩,Z3637⟩,⟨⟨(R (R Z1143 u85 85) u88 88),(R Z4652 u112 112),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R Z2140 u44 44),(R Z6533 u99 99),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R (R Z3073 u44 44) u52 52),(R Z7206 u99 99),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3885,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1206 24),(R Z4696 u56 56),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u108 Z2197 108),(R (R (R Z6587 u52 52) u99 99) u116 116),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z3143 121),(R Z7263 u99 99),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R (R (R (R Z271 u8 8) u14 14) u22 22) u38 38),(R Z4256 u22 22),(R (R (R (R Z271 u8 8) u14 14) u22 22) u38 38),(R (R (R (R Z271 u8 8) u14 14) u22 22) u38 38)⟩,⟨(R u27 Z1404 27),Z5381,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2449,Z6763,Z2449,Z2449⟩,⟨Z3274,Z7545,Z3274,Z3274⟩⟩,⟨⟨(R Z639 u14 14),Z4412,(R Z639 u14 14),(R Z639 u14 14)⟩,⟨(R Z1734 u38 38),(R (R Z5713 u56 56) u96 96),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2753,(R Z6923 u99 99),Z2753,Z2753⟩,⟨Z3489,(R Z7771 u99 99),Z3489,Z3489⟩⟩,⟨⟨Z931,Z4554,Z931,Z931⟩,⟨Z1958,(R Z6134 u99 99),Z1958,Z1958⟩,⟨(R u57 Z2929 57),Z7084,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4076 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1326,(R (R Z4921 u76 76) u79 79),Z1326,Z1326⟩,⟨(R u37 Z2285 37),Z6626,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3187,Z7312,Z3187,Z3187⟩⟩,⟨⟨(R u72 Z386 72),(R Z4286 u112 112),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R Z1498 u85 85),(R Z5442 u22 22),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2558,(R (R (R Z6814 u52 52) u85 85) u116 116),Z2558,Z2558⟩,⟨Z3317,(R (R Z7603 u85 85) u99 99),Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4452,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1788,(R Z5785 u56 56),Z1788,Z1788⟩,⟨Z2797,(R Z6965 u85 85),Z2797,Z2797⟩,⟨Z3551,(R (R (R Z7793 u52 52) u99 99) u116 116),Z3551,Z3551⟩⟩,⟨⟨(R u91 Z979 91),Z4592,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z2000 101),(R Z6241 u85 85),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2948 57),(R (R Z7133 u52 52) u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4108 u56 56) u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u27 Z1364 27),(R Z5198 u79 79),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2332,(R Z6718 u85 85),Z2332,Z2332⟩,⟨Z3206,(R Z7369 u99 99),Z3206,Z3206⟩⟩,⟨⟨Z459,(R Z4324 u22 22),Z459,Z459⟩,⟨(R u78 Z1543 78),(R Z5487 u22 22),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R Z2591 u116 116),(R Z6854 u99 99),(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3375,(R Z7688 u99 99),Z3375,Z3375⟩⟩,⟨⟨Z830,(R Z4488 u112 112),Z830,Z830⟩,⟨(R u37 Z1879 37),Z5966,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2834,(R (R (R Z7005 u52 52) u99 99) u116 116),Z2834,Z2834⟩,⟨Z3598,Z7816,Z3598,Z3598⟩⟩,⟨⟨(R (R Z1040 u88 88) u116 116),Z4628,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u121 Z2100 121),(R Z6405 u85 85),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2980 121),(R (R Z7163 u52 52) u116 116),(R u121 Z2980 121),(R u121 Z2980 121)⟩,Z3813⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4218 u79 79),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u91 Z1387 91),(R Z5317 u22 22),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2394,(R (R Z6744 u52 52) u116 116),Z2394,Z2394⟩,⟨Z3246,Z7512,Z3246,Z3246⟩⟩,⟨⟨(R u27 Z528 27),Z4370,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1597 91),(R Z5591 u112 112),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u37 Z2703 37),Z6885,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3434,(R Z7739 u99 99),Z3434,Z3434⟩⟩,⟨⟨(R Z908 u22 22),(R Z4524 u96 96),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u101 Z1898 101),Z6038,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2888,(R (R Z7032 u52 52) u116 116),Z2888,Z2888⟩,Z3644⟩,⟨⟨(R Z1147 u88 88),(R (R Z4659 u56 56) u112 112),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u108 Z2147 108),Z6550,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u108 Z3090 108),(R (R Z7218 u85 85) u99 99),(R u108 Z3090 108),(R u108 Z3090 108)⟩,Z3859⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33228 ok33228)
