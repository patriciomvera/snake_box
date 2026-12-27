import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s36885 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3391779) (lf 155655) (lf 155655)) (node (lf 15704998062) (lf 9150593952646429409308) (lf 15704998062) (lf 15704998062)) (node (lf 15503909065) (lf 999906881429028932) (lf 15503909065) (lf 15503909065)) (node (lf 16040943843) (lf 882808886426894396) (lf 16040943843) (lf 16040943843))) (node (node (lf 14161207443) (lf 3293533) (lf 14161207443) (lf 14161207443)) (node (lf 417827) (lf 1080987068354265146) (lf 417827) (lf 417827)) (node (lf 5704933445) (lf 6936768480020026228744) (lf 5704933445) (lf 5704933445)) (lf 1007667)) (node (node (lf 4093878299) (lf 774702708455473176) (lf 4093878299) (lf 4093878299)) (node (lf 138001394393243) (lf 98415418146824) (lf 138001394393243) (lf 138001394393243)) (node (lf 14698569883) (lf 990895278289027086) (lf 14698569883) (lf 14698569883)) (lf 68727732019293)) (node (node (lf 123705863954585) (lf 1144019868133081152) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953575611) (lf 999883785980239898) (lf 12953575611) (lf 12953575611)) (node (lf 53332555735073) (lf 8781650062872800903194) (lf 53332555735073) (lf 53332555735073)) (lf 141304359002337))) (node (node (node (lf 1543626759) (lf 3424567) (lf 1543626759) (lf 1543626759)) (node (lf 15906349229) (lf 1080981569588084776) (lf 15906349229) (lf 15906349229)) (node (lf 1646729) (lf 130853897093200) (lf 1646729) (lf 1646729)) (node (lf 139104127639781) (lf 9445732868219250393148) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10268893331) (lf 3162479) (lf 10268893331) (lf 10268893331)) (node (lf 974887) (lf 9372081002112122585152) (lf 974887) (lf 974887)) (node (lf 1761491) (lf 8117450172732132589576) (lf 1761491) (lf 1761491)) (lf 9224480056518695862450)) (node (node (lf 121508719730843) (lf 131951865495580) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570860061) (lf 135800021008398) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053766869) (lf 999920069864292366) (lf 139103053766869) (lf 139103053766869)) (lf 139105067049149)) (node (node (lf 8265006124671624773784) (lf 131956697333860) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 70922862567457) (lf 990890335050367008) (lf 70922862567457) (lf 70922862567457)) (node (lf 1153045214564941984) (lf 8707709967489032486944) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 9482770506747171700928))) (node (node (node (lf 110512261111943) (lf 3547567) (lf 110512261111943) (lf 110512261111943)) (node (lf 16040452263) (lf 1080969475228434476) (lf 16040452263) (lf 16040452263)) (node (lf 15906611405) (lf 1153051258992459884) (lf 15906611405) (lf 15906611405)) (node (lf 1957999) (lf 9445795923012080205892) (lf 1957999) (lf 1957999))) (node (node (lf 88520954929289) (lf 3539321) (lf 88520954929289) (lf 88520954929289)) (node (lf 2023575) (lf 1117024664285020260) (lf 2023575) (lf 2023575)) (node (lf 15101239497) (lf 9445732839631948070920) (lf 15101239497) (lf 15101239497)) (lf 16443547829)) (node (node (lf 86441664369572614550798358) (lf 963862688898400296) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115557187757) (lf 12013142030) (lf 106115557187757) (lf 106115557187757)) (node (lf 69825498701915) (lf 8707583863400931000346) (lf 69825498701915) (lf 69825498701915)) (lf 9445872510601273245884)) (node (node (lf 125356406538372) (lf 1080987066072563736) (lf 125356406538372) (lf 125356406538372)) (node (lf 141300197728441) (lf 990890336124108848) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443613413) (lf 8781641058972081029152) (lf 16443613413) (lf 16443613413)) (lf 3326217))) (node (node (node (lf 1215997190170861574) (lf 3211601) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 132504104607919) (lf 1080966177230372916) (lf 132504104607919) (lf 132504104607919)) (node (lf 184724396580942) (lf 7231817306008113594376) (lf 184724396580942) (lf 184724396580942)) (node (lf 9372026984762365821102) (lf 9445804943405474496604) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 120407194837147) (lf 711654507528044572) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526425) (lf 74770213355528) (lf 12953526425) (lf 12953526425)) (node (lf 6376104027) (lf 87966299193358) (lf 6376104027) (lf 6376104027)) (lf 8523849851)) (node (node (lf 18144022470681) (lf 131953073455150) (lf 18144022470681) (lf 18144022470681)) (node (lf 7084401006900703232156) (lf 720660606197432346) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 140202699612375) (lf 882790194729222170) (lf 140202699612375) (lf 140202699612375)) (lf 9445881518900173848766)) (node (node (lf 3825606697) (lf 9150359765465805717532) (lf 3825606697) (lf 3825606697)) (node (lf 1613893) (lf 990895278289027123) (lf 1613893) (lf 1613893)) (node (lf 8121000009) (lf 8707746005082144538672) (lf 8121000009) (lf 8121000009)) (lf 3408153)))) (node (node (node (node (lf 1161964990027153414) (lf 3457325) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 7315267629) (lf 1117024659453181980) (lf 7315267629) (lf 7315267629)) (node (lf 117661570236550) (lf 1153029268759904324) (lf 117661570236550) (lf 117661570236550)) (node (lf 2056427) (lf 8781532987974186729532) (lf 2056427) (lf 2056427))) (node (node (lf 5704491027) (lf 3375457) (lf 5704491027) (lf 5704491027)) (node (lf 1466515) (lf 1080973874617188416) (lf 1466515) (lf 1466515)) (node (lf 14832804051) (lf 8191147077034557440008) (lf 14832804051) (lf 14832804051)) (lf 2007267)) (node (node (lf 270365) (lf 1134990678645768216) (lf 270365) (lf 270365)) (node (lf 16845856923) (lf 990890333439754248) (lf 16845856923) (lf 16845856923)) (node (lf 68725987057755) (lf 1153024867290284046) (lf 68725987057755) (lf 68725987057755)) (lf 68727329366109)) (node (node (lf 88521223381137) (lf 1117002668415320136) (lf 88521223381137) (lf 88521223381137)) (node (lf 12819325103) (lf 1071941381091909658) (lf 12819325103) (lf 12819325103)) (node (lf 12987084341976450596896) (lf 6936768493214165762080) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 141304358904033))) (node (node (node (lf 1122439) (lf 3359035) (lf 1122439) (lf 1122439)) (node (lf 34637904994319) (lf 1080990365681238056) (lf 34637904994319) (lf 34637904994319)) (node (lf 876611) (lf 140754065293392) (lf 876611) (lf 876611)) (node (lf 139104396091597) (lf 999906875724660804) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10671546515) (lf 3482023) (lf 10671546515) (lf 10671546515)) (node (lf 1564857) (lf 1080990367828721736) (lf 1564857) (lf 1564857)) (node (lf 14967038163) (lf 9445615746041636225032) (lf 14967038163) (lf 14967038163)) (lf 8389566565)) (node (node (lf 120958896808090) (lf 756691608480841758) (lf 120958896808090) (lf 120958896808090)) (node (lf 35738221912093) (lf 96760446189582) (lf 35738221912093) (lf 35738221912093)) (node (lf 123709890928797) (lf 1062971565098647566) (lf 123709890928797) (lf 123709890928797)) (lf 141304224653533)) (node (node (lf 1306097771362959395) (lf 1135043455203901560) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 96718788228421268288241712) (lf 1062947929088426016) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15772475619) (lf 8117450185926272122912) (lf 15772475619) (lf 15772475619)) (lf 9482761497348356702400))) (node (node (node (lf 6198790635083801870468) (lf 3260741) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26941189365801) (lf 1080973873275011116) (lf 26941189365801) (lf 26941189365801)) (node (lf 7449747535) (lf 720650709317566472) (lf 7449747535) (lf 7449747535)) (node (lf 13503516619794991923246) (lf 1153042459476590672) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10805780617) (lf 3391869) (lf 10805780617) (lf 10805780617)) (node (lf 3825639465) (lf 1135043461646352504) (lf 3825639465) (lf 3825639465)) (node (lf 14295834777) (lf 720660604922314766) (lf 14295834777) (lf 14295834777)) (lf 1040503)) (node (node (lf 122606352326811) (lf 1134999474738790440) (lf 122606352326811) (lf 122606352326811)) (node (lf 139100906021045) (lf 120958292295694) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825364451359) (lf 7231916395095520575514) (lf 69825364451359) (lf 69825364451359)) (lf 115457138711704186634616894)) (node (node (lf 3154436131) (lf 6862900449926877265948) (lf 3154436131) (lf 3154436131)) (node (lf 106115288670369) (lf 1112511165563125808) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892455) (lf 9445732852826087604256) (lf 1892455) (lf 1892455)) (lf 3260685))) (node (node (node (lf 9961593105864873598982) (lf 3342673) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 132503030833297) (lf 9298023803242437673012) (lf 132503030833297) (lf 132503030833297)) (node (lf 5704933395) (lf 8707556831907562078216) (lf 5704933395) (lf 5704933395)) (lf 132507192107185)) (node (node (lf 120409073901723) (lf 1026906483658874908) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622809) (lf 1112473779482869768) (lf 16711622809) (lf 16711622809)) (node (lf 8255168603) (lf 1071944679626637326) (lf 8255168603) (lf 8255168603)) (lf 17114833147)) (node (node (lf 53328528777241) (lf 131953476108340) (lf 53328528777241) (lf 53328528777241)) (node (lf 9298010295745849426076) (lf 1112485875318915098) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9371954918371161194654) (lf 8781532969282489057306) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 70927023841377)) (node (node (lf 11342766217) (lf 7379508363183486566428) (lf 11342766217) (lf 11342766217)) (node (lf 1459221260487139394) (lf 999902479355985980) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1621361843396968488) (lf 999895880608383024) (lf 1621361843396968488) (lf 1621361843396968488)) (lf 3162395)))) (node (node (node (node (lf 9798992004) (lf 3211569) (lf 9798992004) (lf 9798992004)) (node (lf 12685025453) (lf 1135039058096914462) (lf 12685025453) (lf 12685025453)) (node (lf 1646665) (lf 135804450734160) (lf 1646665) (lf 1646665)) (node (lf 68726792478765) (lf 1062952873400860732) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5704687645) (lf 3162467) (lf 5704687645) (lf 5704687645)) (node (lf 16443220149) (lf 9150593972437638709312) (lf 16443220149) (lf 16443220149)) (node (lf 16443482325) (lf 7231970428395444469768) (lf 16443482325) (lf 16443482325)) (lf 2023651)) (node (node (lf 6241394717) (lf 783712106733486108) (lf 6241394717) (lf 6241394717)) (node (lf 35738222026797) (lf 1062947927477813256) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332555767837) (lf 1062957271447273486) (lf 53332555767837) (lf 53332555767837)) (lf 114852675792889672658288700)) (node (node (lf 123705863938193) (lf 1135023663994601556) (lf 123705863938193) (lf 123705863938193)) (node (lf 17114325167) (lf 882793492458659872) (lf 17114325167) (lf 17114325167)) (node (lf 123710025212065) (lf 8191147090228696973344) (lf 123710025212065) (lf 123710025212065)) (lf 141304224751841))) (node (node (node (lf 40133852209159) (lf 3277117) (lf 40133852209159) (lf 40133852209159)) (node (lf 11142112670088899641358) (lf 9372080988917983051816) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1794253) (lf 1071977664975962163) (lf 1794253) (lf 1794253)) (node (lf 139104127590573) (lf 8191345268403510935620) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14429642887) (lf 3506547) (lf 14429642887) (lf 14429642887)) (node (lf 1564851) (lf 1117024663345496150) (lf 1564851) (lf 1564851)) (node (lf 16711868629) (lf 1071931485487497224) (lf 16711868629) (lf 16711868629)) (lf 16980582645)) (node (node (lf 52229017165851) (lf 963857191340261406) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570810925) (lf 103366105989134) (lf 68723570810925) (lf 68723570810925)) (node (lf 139103053652125) (lf 1153051255569743886) (lf 139103053652125) (lf 139103053652125)) (lf 139104664527037)) (node (node (lf 15369412777) (lf 1080949682676662296) (lf 15369412777) (lf 15369412777)) (node (lf 96718788228420168508112928) (lf 1153057305031344160) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 6778806341) (lf 9445615759235775758368) (lf 6778806341) (lf 6778806341)) (lf 3252619))) (node (node (node (lf 7379454317793767399558) (lf 3490121) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1369121227842879528) (lf 1080989266438029356) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 7449731087) (lf 990866690986328072) (lf 7449731087) (lf 7449731087)) (node (lf 132507192058031) (lf 1071986461069115472) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1269787) (lf 3359103) (lf 1269787) (lf 1269787)) (node (lf 4362543129) (lf 16576307214) (lf 4362543129) (lf 4362543129)) (node (lf 16711753881) (lf 84667764260878) (lf 16711753881) (lf 16711753881)) (lf 2089207)) (node (node (lf 122608365592731) (lf 864785696119324716) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115557138589) (lf 122053777408014) (lf 106115557138589) (lf 106115557138589)) (node (lf 105785658228184424664121374) (lf 8707655920994969059354) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304358887615)) (node (node (lf 11745419399) (lf 9297870667660967264284) (lf 11745419399) (lf 11745419399)) (node (lf 9445602264933595545776) (lf 1153019922709741616) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15504007335) (lf 846773492338098224) (lf 15504007335) (lf 15504007335)) (lf 3211535))) (node (node (node (lf 11812348040) (lf 3408215) (lf 11812348040) (lf 11812348040)) (node (lf 8855301943827497320616) (lf 9298059832039456702516) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14295916691) (lf 6936696422425988169736) (lf 14295916691) (lf 14295916691)) (lf 132507124990128)) (node (node (lf 981886983952629915) (lf 131951999082526) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11585104751533025091634) (lf 792708304630841352) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 104576584825608357357961242) (lf 96762392346638) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 17114816747)) (node (node (lf 10625756950164884652056) (lf 1008908580776837178) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4362592287) (lf 882803943590625306) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 1062934181703188506) (lf 1843297) (lf 1843297)) (lf 70927023611969)) (node (node (lf 12416524425) (lf 1080966175619760156) (lf 12416524425) (lf 12416524425)) (node (lf 1026937276964864197) (lf 1071960072789655603) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7449976939) (lf 8191345257408394657840) (lf 7449976939) (lf 7449976939)) (lf 3359007)))) (node (node (node (node (lf 1105927) (lf 3424565) (lf 1105927) (lf 1105927)) (node (lf 15906349229) (lf 9150449844055423057960) (lf 15906349229) (lf 15906349229)) (node (lf 5436416009) (lf 129754385449040) (lf 5436416009) (lf 5436416009)) (node (lf 1639378441399517228) (lf 8707854098070271393852) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 1237015) (lf 3178861) (lf 1237015) (lf 1237015)) (node (lf 466967) (lf 1135039060378615872) (lf 466967) (lf 466967)) (node (lf 1761367) (lf 8707709954294892953608) (lf 1761367) (lf 1761367)) (lf 2056371)) (node (node (lf 6241624093) (lf 900805697045331996) (lf 6241624093) (lf 6241624093)) (node (lf 33539064504349) (lf 1153019920025387016) (lf 33539064504349) (lf 33539064504349)) (node (lf 12839492374438441861148) (lf 122052099571726) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304224768221)) (node (node (lf 123708011454617) (lf 131956428898400) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738356162593) (lf 98417028759584) (lf 35738356162593) (lf 35738356162593)) (node (lf 17248821469) (lf 7231970441589584003104) (lf 17248821469) (lf 17248821469)) (lf 141303956250849))) (node (node (node (lf 1188989886728839174) (lf 3408193) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 12819243183) (lf 9297969755648862617644) (lf 12819243183) (lf 12819243183)) (node (lf 1925339) (lf 1071978764487606323) (lf 1925339) (lf 1925339)) (node (lf 8855504637150434525356) (lf 8707863109667572662340) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 18143619768329) (lf 3408249) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564823) (lf 1144046261780856928) (lf 1564823) (lf 1564823)) (node (lf 15101255833) (lf 8781641045777941495816) (lf 15101255833) (lf 15101255833)) (lf 16980549861)) (node (node (lf 17044242358287) (lf 774711504548495400) (lf 17044242358287) (lf 17044242358287)) (node (lf 95509714830349899919687708) (lf 107764152565774) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 9298167940976811278492) (lf 7231844337501482516506) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 9445872513900345131196)) (node (node (lf 15369412741) (lf 7379562404179991855128) (lf 15369412741) (lf 15369412741)) (node (lf 106115691323553) (lf 96762392371248) (lf 106115691323553) (lf 106115691323553)) (node (lf 130307497681093) (lf 1071944679627030560) (lf 130307497681093) (lf 130307497681093)) (lf 3383707))) (node (node (node (lf 17985536028) (lf 3244363) (lf 17985536028) (lf 17985536028)) (node (lf 106114751783081) (lf 9372062976718496792620) (lf 106114751783081) (lf 106114751783081)) (node (lf 53331750412361) (lf 1152996279987585032) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773452463) (lf 8781650099156684619868) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10404369013426501156891) (lf 3309953) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12416622761) (lf 98418102820912) (lf 12416622761) (lf 12416622761)) (node (lf 1117010369560772760) (lf 1153006175592333326) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 13872528070710259515448)) (node (node (lf 999903581619609754) (lf 1135001673762045996) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 139101174472861) (lf 130853897093134) (lf 139101174472861) (lf 139101174472861)) (node (lf 123710025195679) (lf 8117414153830718210074) (lf 123710025195679) (lf 123710025195679)) (lf 140203773386943)) (node (node (lf 1384489) (lf 6862963500321660567580) (lf 1384489) (lf 1384489)) (node (lf 9445602263833815416992) (lf 103359462211635) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 6913040425) (lf 9445579739234849751088) (lf 6913040425) (lf 6913040425)) (lf 3326223))) (node (node (node (lf 1204243) (lf 3490139) (lf 1204243) (lf 1204243)) (node (lf 8855301943827363070096) (lf 1135039059573309492) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 981902380739747986) (lf 8191075019440519381000) (lf 981902380739747986) (lf 981902380739747986)) (lf 1007733)) (node (node (lf 2214830107) (lf 131954817695811) (lf 2214830107) (lf 2214830107)) (node (lf 105016045559963) (lf 1112492471180820488) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832853147) (lf 1071953475719790606) (lf 14832853147) (lf 14832853147)) (lf 16846119099)) (node (node (lf 88521357631633) (lf 1008911879311720512) (lf 88521357631633) (lf 88521357631633)) (node (lf 8523341883) (lf 135800021450778) (lf 8523341883) (lf 8523341883)) (node (lf 70925010329681) (lf 8707854079378573721626) (lf 70925010329681) (lf 70925010329681)) (lf 70926620958785)) (node (node (lf 12483674284) (lf 1080973872201269276) (lf 12483674284) (lf 12483674284)) (node (lf 1026937276964839556) (lf 107764152664132) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16040960235) (lf 8707863098672456384560) (lf 16040960235) (lf 16040960235)) (lf 3211553))))) (node (node (node (node (node (lf 286727) (lf 3457315) (lf 286727) (lf 286727)) (node (lf 1417261) (lf 9371954881531346681884) (lf 1417261) (lf 1417261)) (node (lf 15503794311) (lf 1062957276212330564) (lf 15503794311) (lf 15503794311)) (node (lf 16846282987) (lf 8117450201319434911804) (lf 16846282987) (lf 16846282987))) (node (node (lf 14161240211) (lf 3342685) (lf 14161240211) (lf 14161240211)) (node (lf 417811) (lf 1080989267377553466) (lf 417811) (lf 417811)) (node (lf 6241820741) (lf 7231916385199915925512) (lf 6241820741) (lf 6241820741)) (lf 111830139851395718072385586)) (node (node (lf 6241361947) (lf 900803498022076440) (lf 6241361947) (lf 6241361947)) (node (lf 12819325083) (lf 74774777298952) (lf 12819325083) (lf 12819325083)) (node (lf 16846119067) (lf 999902477677985806) (lf 16846119067) (lf 16846119067)) (lf 70926889492573)) (node (node (lf 106113677910161) (lf 954873081829687368) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953575599) (lf 1112511164086730778) (lf 12953575599) (lf 12953575599)) (node (lf 70925010313249) (lf 9445732849527552720922) (lf 70925010313249) (lf 70925010313249)) (lf 141304359002305))) (node (node (node (lf 2617368583) (lf 3473719) (lf 2617368583) (lf 2617368583)) (node (lf 1433647) (lf 1080987067146305576) (lf 1433647) (lf 1433647)) (node (lf 13490495625) (lf 135805658841168) (lf 13490495625) (lf 13490495625)) (node (lf 139104396091621) (lf 9445795918614033694780) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10671562903) (lf 3211631) (lf 10671562903) (lf 10671562903)) (node (lf 974871) (lf 1080980472223924296) (lf 974871) (lf 974871)) (node (lf 1827031) (lf 8191237149027105013768) (lf 1827031) (lf 1827031)) (lf 8389599349)) (node (node (lf 121508719763613) (lf 1116978479159509020) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738221977645) (lf 87964353036302) (lf 35738221977645) (lf 35738221977645)) (node (lf 121510733455517) (lf 1062970465587003406) (lf 121510733455517) (lf 121510733455517)) (lf 141304224719085)) (node (node (lf 8265006124671624773776) (lf 136355549151352) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35737953509409) (lf 999887084515123232) (lf 35737953509409) (lf 35737953509409)) (node (lf 106993846205060452603936802) (lf 8781496943784004911136) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 9482770506747171569856))) (node (node (node (lf 92919001391241) (lf 3178821) (lf 92919001391241) (lf 92919001391241)) (node (lf 16040583343) (lf 9150449846254446313516) (lf 16040583343) (lf 16040583343)) (node (lf 129757137707204) (lf 1153057310131617900) (lf 129757137707204) (lf 129757137707204)) (node (lf 61029808201775) (lf 999920069864292432) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 10805780631) (lf 3187075) (lf 10805780631) (lf 10805780631)) (node (lf 9076653869361316282518) (lf 1135039062794535012) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16711950549) (lf 8781713103371979554824) (lf 16711950549) (lf 16711950549)) (lf 16443416757)) (node (node (lf 86441664369572064459407374) (lf 1008898685172187176) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115557187741) (lf 7986610190) (lf 106115557187741) (lf 106115557187741)) (node (lf 69825498701911) (lf 8781370839695903424538) (lf 69825498701911) (lf 69825498701911)) (lf 2089087)) (node (node (lf 125356406571140) (lf 1135039057694261272) (lf 125356406571140) (lf 125356406571140)) (node (lf 106115557105825) (lf 999895880608145456) (lf 106115557105825) (lf 106115557105825)) (node (lf 15906676933) (lf 9445723845626832846880) (lf 15906676933) (lf 15906676933)) (lf 3178765))) (node (node (node (lf 1216014782356905990) (lf 3244369) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 132503030849681) (lf 9297996781644673400884) (lf 132503030849681) (lf 132503030849681)) (node (lf 184724396580936) (lf 693629114774667272) (lf 184724396580936) (lf 184724396580936)) (node (lf 9372026984762097385646) (lf 8781713150650979549278) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 102814874558611) (lf 864776894858919964) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711688377) (lf 98415417606152) (lf 16711688377) (lf 16711688377)) (node (lf 6241869907) (lf 990879885126008846) (lf 6241869907) (lf 6241869907)) (lf 8389615707)) (node (node (lf 53328528793629) (lf 864790094165835828) (lf 53328528793629) (lf 53328528793629)) (node (lf 9298023808194401697964) (lf 806232304564568090) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 140202699579551) (lf 8117450182627737239578) (lf 140202699579551) (lf 140202699579551)) (lf 9408965512754617893054)) (node (node (lf 3288670217) (lf 9297933718055750565916) (lf 3288670217) (lf 3288670217)) (node (lf 11953940565910847266882) (lf 1112510066856788028) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 8120999977) (lf 8781532981377116962864) (lf 8120999977) (lf 8120999977)) (lf 3424537)))) (node (node (node (node (lf 1106053) (lf 3359023) (lf 1106053) (lf 1106053)) (node (lf 7315365933) (lf 1135039057962696732) (lf 7315365933) (lf 7315365933)) (node (lf 126457663258758) (lf 1153057307447263300) (lf 126457663258758) (lf 126457663258758)) (node (lf 1941613) (lf 9445615774628938547260) (lf 1941613) (lf 1941613))) (node (node (lf 3557007385) (lf 3440993) (lf 3557007385) (lf 3557007385)) (node (lf 1482805) (lf 9371900858127027437632) (lf 1482805) (lf 1482805)) (node (lf 14295916741) (lf 8707655911099364409352) (lf 14295916741) (lf 14295916741)) (lf 2007251)) (node (node (lf 4093911069) (lf 711654512695427100) (lf 4093911069) (lf 4093911069)) (node (lf 9224227824150620029082) (lf 1112510063367127048) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 51133398294557) (lf 107757508788238) (lf 51133398294557) (lf 51133398294557)) (lf 68726792364093)) (node (node (lf 106113677893785) (lf 1135017066924834888) (lf 106113677893785) (lf 106113677893785)) (node (lf 12819325087) (lf 806241101060374560) (lf 12819325087) (lf 12819325087)) (node (lf 12987084341976316379168) (lf 7231916398394055458848) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 141304358904001))) (node (node (node (lf 1237127) (lf 3391803) (lf 1237127) (lf 1237127)) (node (lf 61027123601455) (lf 1117024660258488360) (lf 61027123601455) (lf 61027123601455)) (node (lf 876635) (lf 999920069864292403) (lf 876635) (lf 876635)) (node (lf 139104396091565) (lf 1062957271447371844) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14429642899) (lf 3359091) (lf 14429642899) (lf 14429642899)) (node (lf 1515687) (lf 1117024662405972040) (lf 1515687) (lf 1515687)) (node (lf 14430134423) (lf 990866690986868744) (lf 14430134423) (lf 14430134423)) (lf 8389566549)) (node (node (lf 120958896832669) (lf 774706006990356510) (lf 120958896832669) (lf 120958896832669)) (node (lf 68723839311917) (lf 98418102239246) (lf 68723839311917) (lf 68723839311917)) (node (lf 139103322218701) (lf 1071978764487606286) (lf 139103322218701) (lf 139103322218701)) (lf 141304224653501)) (node (node (lf 12148121769) (lf 1144050654458658936) (lf 12148121769) (lf 12148121769)) (node (lf 96718788228421268288241696) (lf 1112518861070893088) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 128658297356515) (lf 8191237162221244547104) (lf 128658297356515) (lf 128658297356515)) (lf 3162371))) (node (node (node (lf 7379382255801213173892) (lf 3293509) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 35737416622125) (lf 1080987067414741036) (lf 35737416622125) (lf 35737416622125)) (node (lf 5436465167) (lf 792708304429236232) (lf 5436465167) (lf 5436465167)) (node (lf 13503584176538449985582) (lf 1062971565098647632) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 12416458905) (lf 3416479) (lf 12416458905) (lf 12416458905)) (node (lf 3825639449) (lf 1144050660901109880) (lf 3825639449) (lf 3825639449)) (node (lf 16711852185) (lf 792718200033984526) (lf 16711852185) (lf 16711852185)) (lf 974951)) (node (node (lf 122606352326807) (lf 783720902826508332) (lf 122606352326807) (lf 122606352326807)) (node (lf 139100906021037) (lf 135804450734094) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825364418591) (lf 792718202181648410) (lf 69825364418591) (lf 69825364418591)) (lf 141304358985967)) (node (node (lf 11745435815) (lf 8264852999531353325596) (lf 11745435815) (lf 11745435815)) (node (lf 141300197695649) (lf 1062947930162167856) (lf 141300197695649) (lf 141300197695649)) (node (lf 7449927779) (lf 8781713116566119088160) (lf 7449927779) (lf 7449927779)) (lf 3293453))) (node (node (node (lf 97317584773257) (lf 3342675) (lf 97317584773257) (lf 97317584773257)) (node (lf 106114751733905) (lf 9371810779537410097204) (lf 106114751733905) (lf 106114751733905)) (node (lf 102157552558725185994768402) (lf 8781343808202534502408) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 141303419363505)) (node (node (lf 120409073868947) (lf 1035913683047833628) (lf 120409073868947) (lf 120409073868947)) (node (lf 9150449853405299277976) (lf 720650710592782344) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6376087579) (lf 1153009474127265806) (lf 6376087579) (lf 6376087579)) (lf 16980599019)) (node (node (lf 53330676293661) (lf 1135006071808557108) (lf 53330676293661) (lf 53330676293661)) (node (lf 9298023808193998979228) (lf 846761396367941658) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9371954918371161129118) (lf 9445615755937240875034) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70927023841345)) (node (node (lf 97318121824393) (lf 1080962877084827676) (lf 97318121824393) (lf 97318121824393)) (node (lf 125908377215173) (lf 1112511166368432188) (lf 125908377215173) (lf 125908377215173)) (node (lf 1621351947657871400) (lf 1062946276331094064) (lf 1621351947657871400) (lf 1621351947657871400)) (lf 3195163)))) (node (node (node (node (lf 1122437) (lf 3309873) (lf 1122437) (lf 1122437)) (node (lf 15906250925) (lf 1080962877890134056) (lf 15906250925) (lf 15906250925)) (node (lf 5436416069) (lf 122052099571763) (lf 5436416069) (lf 5436416069)) (node (lf 68726792429613) (lf 1071960072789819452) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1243022086335823890) (lf 3408231) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 1098981675520925874) (lf 9298167925027583557696) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16443416773) (lf 846751502105542664) (lf 16443416773) (lf 16443416773)) (lf 2023635)) (node (node (lf 51131384602653) (lf 810733704497758236) (lf 51131384602653) (lf 51131384602653)) (node (lf 35738222026781) (lf 1112518859460280328) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725987057693) (lf 1071964470836232206) (lf 68725987057693) (lf 68725987057693)) (lf 114852675792889672121417788)) (node (node (lf 123708011454621) (lf 1008923973939626070) (lf 123708011454621) (lf 123708011454621)) (node (lf 17114325151) (lf 882803943993278496) (lf 17114325151) (lf 17114325151)) (node (lf 17248821471) (lf 8707655924293503942688) (lf 17248821471) (lf 17248821471)) (lf 141304224751809))) (node (node (node (lf 40134926082057) (lf 3309885) (lf 40134926082057) (lf 40134926082057)) (node (lf 11142328850567662002214) (lf 6862999537914772619308) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1925325) (lf 1071977669606621276) (lf 1925325) (lf 1925325)) (node (lf 139104127393965) (lf 8707854102468317904964) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7895918115861830975622) (lf 3539315) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466535) (lf 1080989269927690336) (lf 1466535) (lf 1466535)) (node (lf 14430150809) (lf 1152996279988125704) (lf 14430150809) (lf 14430150809)) (lf 16712114405)) (node (node (lf 18144022421519) (lf 1008893187614048286) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570810909) (lf 103362079457294) (lf 68723570810909) (lf 68723570810909)) (node (lf 9298167940976811344076) (lf 1153052355081388046) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 139104664395965)) (node (node (lf 15369314437) (lf 1080956279746527256) (lf 15369314437) (lf 15369314437)) (node (lf 106115691421873) (lf 846775148047990832) (lf 106115691421873) (lf 106115691421873)) (node (lf 59930162520133) (lf 990879885126402080) (lf 59930162520133) (lf 59930162520133)) (lf 3318163))) (node (node (node (lf 7379454317793767399556) (lf 3539273) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1369129474381430828) (lf 1117024660526923820) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1827023) (lf 999873890375286792) (lf 1827023) (lf 1827023)) (node (lf 140203907735727) (lf 1153051255569743952) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 50029859676187) (lf 3383707) (lf 50029859676187) (lf 50029859676187)) (node (lf 8120705081) (lf 135800021213210) (lf 8120705081) (lf 8120705081)) (node (lf 1117015867253227720) (lf 990876586591076366) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 2023655)) (node (node (lf 855771900802187414) (lf 1008900884195442732) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 139101174472885) (lf 129754385448974) (lf 139101174472885) (lf 139101174472885)) (node (lf 105785658228184424395685918) (lf 9445525683944693301274) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 141304358756543)) (node (node (lf 15503581351) (lf 8264898035527627112476) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933595545760) (lf 1153057306105086000) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040911015) (lf 8117414165925346115632) (lf 16040911015) (lf 16040911015)) (lf 3244303))) (node (node (node (lf 11812470929) (lf 3424599) (lf 11812470929) (lf 11812470929)) (node (lf 8855234388183685070992) (lf 1080987067951611956) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14698602707) (lf 7231844327605877866504) (lf 14698602707) (lf 14698602707)) (lf 1153054011731837104)) (node (node (lf 981886983818403986) (lf 864785690951942188) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 94905178124558541550665754) (lf 806241099449761800) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14967087323) (lf 990888681219162126) (lf 14967087323) (lf 14967087323)) (lf 17114816731)) (node (node (lf 10625756967207516225564) (lf 131953878761530) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8523358271) (lf 1112496870435356698) (lf 8523358271) (lf 8523358271)) (node (lf 53332690051153) (lf 1071941381092147226) (lf 53332690051153) (lf 53332690051153)) (lf 70926889590881)) (node (node (lf 101716705222793) (lf 9297996768450533867548) (lf 101716705222793) (lf 101716705222793)) (node (lf 954875284611965060) (lf 1153024870713393212) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7315742819) (lf 8707854091473201627184) (lf 7315742819) (lf 7315742819)) (lf 3440927)))) (node (node (node (node (lf 1006706695) (lf 3522869) (lf 1006706695) (lf 1006706695)) (node (lf 12685025453) (lf 9371810772940340330536) (lf 12685025453) (lf 12685025453)) (node (lf 1477224663142137864) (lf 129750358917200) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 13429788191944845590572) (lf 9445723861019995635772) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 2080579607) (lf 3244397) (lf 2080579607) (lf 2080579607)) (node (lf 417815) (lf 1144046259633373248) (lf 417815) (lf 417815)) (node (lf 1540295949585891350) (lf 8781496930589865377800) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 1859795)) (node (node (lf 6241624093) (lf 954848892573876252) (lf 6241624093) (lf 6241624093)) (node (lf 68723570860085) (lf 1153057303420731400) (lf 68723570860085) (lf 68723570860085)) (node (lf 12839492372788973043740) (lf 129749620490254) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304224768189)) (node (node (lf 123708011454609) (lf 1117015862554853472) (lf 123708011454609) (lf 123708011454609)) (node (lf 35738222010417) (lf 87968916832288) (lf 35738222010417) (lf 35738222010417)) (node (lf 15101304993) (lf 846764696245076000) (lf 15101304993) (lf 15101304993)) (lf 141303956250817))) (node (node (node (lf 1188989886728962057) (lf 3440961) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 16040468655) (lf 7084387488397454164012) (lf 16040468655) (lf 16040468655)) (node (lf 128657491869900) (lf 1153057309192093790) (lf 128657491869900) (lf 128657491869900)) (node (lf 9298240007368015970476) (lf 8781650085962545086532) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 2214797321) (lf 3424633) (lf 2214797321) (lf 2214797321)) (node (lf 2023615) (lf 9298276029010826690656) (lf 2023615) (lf 2023615)) (node (lf 16711868617) (lf 9445723832432693313544) (lf 16711868617) (lf 16711868617)) (lf 16980549845)) (node (node (lf 52228882915343) (lf 837761899331797032) (lf 52228882915343) (lf 52228882915343)) (node (lf 95509714830349899919622172) (lf 107760126033934) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9298154428528259072156) (lf 720660608143589402) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 9445872513900345000124)) (node (node (lf 98967590600836) (lf 8265042148516679974936) (lf 98967590600836) (lf 98967590600836)) (node (lf 141300197744801) (lf 98418102501424) (lf 141300197744801) (lf 141300197744801)) (node (lf 15906676963) (lf 1153009474127659040) (lf 15906676963) (lf 15906676963)) (lf 3178761))) (node (node (node (lf 17985536028) (lf 3260747) (lf 17985536028) (lf 17985536028)) (node (lf 97318524493969) (lf 9372080991117006307372) (lf 97318524493969) (lf 97318524493969)) (node (lf 1513262256791076936) (lf 5903651732698609958920) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 9372026984762366017742) (lf 9445732885811436437596) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10404369013426366930962) (lf 85771571191836) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12416622745) (lf 16576544819) (lf 12416622745) (lf 12416622745)) (node (lf 1117015867253129368) (lf 792721498568917006) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 17249018101)) (node (node (lf 999903581619609750) (lf 1144008873016803372) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 139100905971885) (lf 135805658841102) (lf 139100905971885) (lf 139100905971885)) (node (lf 140202833862863) (lf 8191201130125690634266) (lf 140202833862863) (lf 140202833862863)) (lf 9445881521099734106334)) (node (node (lf 26940786663433) (lf 7084324429206577840156) (lf 26940786663433) (lf 26940786663433)) (node (lf 565315) (lf 103366106153020) (lf 565315) (lf 565315)) (node (lf 8121016393) (lf 882802289357127728) (lf 8121016393) (lf 8121016393)) (lf 3227925))) (node (node (node (lf 221203) (lf 3178845) (lf 221203) (lf 221203)) (node (lf 1466419) (lf 1144046258828066868) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 8707583853505326350344) (lf 1744981) (lf 1744981)) (lf 958547)) (node (node (lf 2214830107) (lf 131956428505155) (lf 2214830107) (lf 2214830107)) (node (lf 138001528627387) (lf 882803942382665736) (lf 138001528627387) (lf 138001528627387)) (node (lf 14967070931) (lf 1153018270220419086) (lf 14967070931) (lf 14967070931)) (lf 9372081034554964132026)) (node (node (lf 106113677910173) (lf 131954281414720) (lf 106113677910173) (lf 106113677910173)) (node (lf 4228243487) (lf 990876586591281178) (lf 4228243487) (lf 4228243487)) (node (lf 53332689952801) (lf 8781641055673546145818) (lf 53332689952801) (lf 53332689952801)) (lf 14167680482238421270592)) (node (node (lf 15704899756) (lf 1080981568782778396) (lf 15704899756) (lf 15704899756)) (node (lf 14430101705) (lf 135802840023108) (lf 14430101705) (lf 14430101705)) (node (lf 15906726115) (lf 8781650074967428808752) (lf 15906726115) (lf 15906726115)) (lf 3277089))))) (node (node (node (node (node (lf 548871) (lf 3375405) (lf 548871) (lf 548871)) (node (lf 4094042157) (lf 1080989265364287516) (lf 4094042157) (lf 4094042157)) (node (lf 15503909071) (lf 1071964470836232243) (lf 15503909071) (lf 15503909071)) (node (lf 1958123) (lf 8191237177614407335996) (lf 1958123) (lf 1958123))) (node (node (lf 945853788618670227) (lf 3162463) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1482931) (lf 1117024661466447930) (lf 1482931) (lf 1482931)) (node (lf 7852433477) (lf 792708306576998408) (lf 7852433477) (lf 7852433477)) (lf 2023669)) (node (node (lf 4093878299) (lf 1008889889079164952) (lf 4093878299) (lf 4093878299)) (node (lf 16845889723) (lf 135798813491208) (lf 16845889723) (lf 16845889723)) (node (lf 9224371956933029675162) (lf 1062952873400696846) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 70926889492541)) (node (node (lf 123705863954577) (lf 1008916277358231624) (lf 123705863954577) (lf 123705863954577)) (node (lf 12953575583) (lf 1062947928685772826) (lf 12953575583) (lf 12953575583)) (node (lf 70925010214945) (lf 8781713113267584204826) (lf 70925010214945) (lf 70925010214945)) (lf 141304358969585))) (node (node (node (lf 10134560903) (lf 3506487) (lf 10134560903) (lf 10134560903)) (node (lf 26941189316623) (lf 9298167911833444024360) (lf 26941189316623) (lf 26941189316623)) (node (lf 745551) (lf 140746078945331) (lf 745551) (lf 745551)) (node (lf 132507057823949) (lf 9445804925813288452156) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10268893319) (lf 3285391) (lf 10268893319) (lf 10268893319)) (node (lf 93696104730989123072213014) (lf 1080987069293789256) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967038103) (lf 8707745983091911983112) (lf 14967038103) (lf 14967038103)) (lf 8121131093)) (node (node (lf 103364831715482) (lf 1134992877669023772) (lf 103364831715482) (lf 103364831715482)) (node (lf 35738221977629) (lf 98417028366350) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103053766813) (lf 1071977664975962126) (lf 139103053766813) (lf 139103053766813)) (lf 141304224719069)) (node (node (lf 8265006124671624741008) (lf 138554572406908) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 70922862469153) (lf 999897534305124384) (lf 70922862469153) (lf 70922862469153)) (node (lf 15504023779) (lf 9445579730438756728864) (lf 15504023779) (lf 15504023779)) (lf 9482770506746634698944))) (node (node (node (lf 110512261177481) (lf 3195205) (lf 110512261177481) (lf 110512261177481)) (node (lf 1071961176731410598) (lf 9298023798844391161900) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1695823) (lf 1153052355081388083) (lf 1695823) (lf 1695823)) (node (lf 13503584176538450182222) (lf 1062970465587003472) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10268893321) (lf 3219847) (lf 10268893321) (lf 10268893321)) (node (lf 1515577) (lf 1117024664419237990) (lf 1515577) (lf 1515577)) (node (lf 15101239449) (lf 9445795890026731372552) (lf 15101239449) (lf 15101239449)) (lf 9298276040562678857908)) (node (node (lf 88521357615255) (lf 131952670801960) (lf 88521357615255) (lf 88521357615255)) (node (lf 139101174472891) (lf 16576544782) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332690001951) (lf 9445453626350655242266) (lf 53332690001951) (lf 53332690001951)) (lf 70927023726687)) (node (node (lf 3154452519) (lf 1144046256949018648) (lf 3154452519) (lf 3154452519)) (node (lf 141300197728433) (lf 999897535378866224) (lf 141300197728433) (lf 141300197728433)) (node (lf 16443547845) (lf 8707863089876363362336) (lf 16443547845) (lf 16443547845)) (lf 3195149))) (node (node (node (lf 1216014783430647814) (lf 3260753) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 106114751766697) (lf 7379562419573154644020) (lf 106114751766697) (lf 106114751766697)) (node (lf 1728595) (lf 8117261021547782684680) (lf 1728595) (lf 1728595)) (node (lf 9372022478413690945710) (lf 9445795937305731367006) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 120409073885339) (lf 900805692213452828) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416524441) (lf 693629112828510216) (lf 12416524441) (lf 12416524441)) (node (lf 6241869851) (lf 999887084514967566) (lf 6241869851) (lf 6241869851)) (lf 8389615675)) (node (node (lf 53328528793625) (lf 900818891184865332) (lf 53328528793625) (lf 53328528793625)) (node (lf 9298023808194401697948) (lf 792718200235491354) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9371954918371161194702) (lf 8191237158922709663770) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 2105473)) (node (node (lf 3825541129) (lf 6862999529118679597084) (lf 3825541129) (lf 3825541129)) (node (lf 1459212463588810818) (lf 999902477677985843) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 6778593321) (lf 9445615768031868780592) (lf 6778593321) (lf 6778593321)) (lf 3473689)))) (node (node (node (node (lf 1204357) (lf 3440943) (lf 1204357) (lf 1204357)) (node (lf 1351139265865973805) (lf 1144046257217454108) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 126458200129670) (lf 120952453726259) (lf 126458200129670) (lf 126458200129670)) (node (lf 68726792478821) (lf 990895278289190972) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 5704491033) (lf 3514795) (lf 5704491033) (lf 5704491033)) (node (lf 11363716799950966136882) (lf 1080981571198697536) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 121510330785989) (lf 8781442887394336833544) (lf 121510330785989) (lf 121510330785989)) (lf 2007219)) (node (node (lf 6241394717) (lf 756690508969213980) (lf 6241394717) (lf 6241394717)) (node (lf 1548349) (lf 999873890375589896) (lf 1548349) (lf 1548349)) (node (lf 68725718605853) (lf 990899676335603726) (lf 68725718605853) (lf 68725718605853)) (lf 114852675792889672658419804)) (node (node (lf 123705863938201) (lf 1008922874427998292) (lf 123705863938201) (lf 123705863938201)) (node (lf 17114325179) (lf 846764694902824992) (lf 17114325179) (lf 17114325179)) (node (lf 15101321437) (lf 792721500716531744) (lf 15101321437) (lf 15101321437)) (lf 141304358772929))) (node (node (node (lf 1368199) (lf 3440955) (lf 1368199) (lf 1368199)) (node (lf 61026184060943) (lf 1144046258022760488) (lf 61026184060943) (lf 61026184060943)) (node (lf 1486246157188972610) (lf 1062970470351863900) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 132507057627309) (lf 1071964470836330564) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10671546503) (lf 3391859) (lf 10671546503) (lf 10671546503)) (node (lf 1515671) (lf 1135039060915486792) (lf 1515671) (lf 1515671)) (node (lf 15101255893) (lf 999873890375827464) (lf 15101255893) (lf 15101255893)) (lf 8389566517)) (node (node (lf 1302559) (lf 810734804009386014) (lf 1302559) (lf 1302559)) (node (lf 68723839311901) (lf 135801497583630) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103322218653) (lf 1153043558988234766) (lf 139103322218653) (lf 139103322218653)) (lf 141304224522429)) (node (node (lf 15369347241) (lf 1144052853481914492) (lf 15369347241) (lf 15369347241)) (node (lf 96718788228421268288176160) (lf 1071944679626792992) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1876069) (lf 8707745996286051516448) (lf 1876069) (lf 1876069)) (lf 3195139))) (node (node (node (lf 7379454313395251101828) (lf 3342661) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 35737416622121) (lf 9150593961442522431532) (lf 35737416622121) (lf 35737416622121)) (node (lf 7449862223) (lf 882780298318823432) (lf 7449862223) (lf 7449862223)) (node (lf 13503584176538181550126) (lf 1071978764487606352) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 12416393353) (lf 3441021) (lf 12416393353) (lf 12416393353)) (node (lf 8120639541) (lf 1144052859924365436) (lf 8120639541) (lf 8120639541)) (node (lf 16711950537) (lf 846761396367736846) (lf 16711950537) (lf 16711950537)) (lf 974935)) (node (node (lf 122608365609119) (lf 810742500590780460) (lf 122608365609119) (lf 122608365609119)) (node (lf 139100906021021) (lf 122052099334158) (lf 139100906021021) (lf 139100906021021)) (node (lf 105785658228184424664186958) (lf 8117360110635189665818) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304358985919)) (node (node (lf 11342766215) (lf 8412426952121298173980) (lf 11342766215) (lf 11342766215)) (node (lf 141300197630113) (lf 1071953475719815216) (lf 141300197630113) (lf 141300197630113)) (node (lf 13208400242012121219110) (lf 9445804910420125663264) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3326221))) (node (node (node (lf 96767761850504) (lf 3424597) (lf 96767761850504) (lf 96767761850504)) (node (lf 132504104607889) (lf 8265042163909842763828) (lf 132504104607889) (lf 132504104607889)) (node (lf 14430150867) (lf 9445426594857286320136) (lf 14430150867) (lf 14430150867)) (lf 141303419347121)) (node (node (lf 837756402579759250) (lf 131951864864796) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1531963) (lf 806232303356608520) (lf 1531963) (lf 1531963)) (node (lf 6107586587) (lf 846773490995822606) (lf 6107586587) (lf 6107586587)) (lf 16980599003)) (node (node (lf 53330676293657) (lf 864793392700719162) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592315) (lf 846775146571595802) (lf 4362592315) (lf 4362592315)) (node (lf 9371954918370892693662) (lf 990876586591518746) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70927023808609)) (node (node (lf 12416589993) (lf 9297969746852769595420) (lf 12416589993) (lf 12416589993)) (node (lf 125908377247941) (lf 1062952878165819452) (lf 125908377247941) (lf 125908377247941)) (node (lf 1621361843396739112) (lf 1071953475720052784) (lf 1621361843396739112) (lf 1621361843396739112)) (lf 3244315)))) (node (node (node (node (lf 13221568645) (lf 3375413) (lf 13221568645) (lf 13221568645)) (node (lf 1548461) (lf 8265006128515753967656) (lf 1548461) (lf 1548461)) (node (lf 44535120437257) (lf 122057803939920) (lf 44535120437257) (lf 44535120437257)) (node (lf 1639378441399517284) (lf 1153024867290447932) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1243039678521868306) (lf 3424615) (lf 1243039678521868306) (lf 1243039678521868306)) (node (lf 466995) (lf 9371954901322555981888) (lf 466995) (lf 466995)) (node (lf 134705007206597) (lf 8117414143935113560072) (lf 134705007206597) (lf 134705007206597)) (lf 2056419)) (node (node (lf 499741) (lf 837755302262030364) (lf 499741) (lf 499741)) (node (lf 68723839311931) (lf 1071931485487259656) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718556701) (lf 1153029265336860686) (lf 68725718556701) (lf 68725718556701)) (lf 114852675792886373586534460)) (node (node (lf 106113677861009) (lf 131955757809750) (lf 106113677861009) (lf 106113677861009)) (node (lf 9371810785588751483038) (lf 1112496870838009888) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15101321377) (lf 8781442900588476366880) (lf 15101321377) (lf 15101321377)) (lf 141304224686273))) (node (node (node (lf 1188972293469052934) (lf 3350935) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 11142328850567594819598) (lf 7084360466799689891884) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1794255) (lf 1153057309057876060) (lf 1794255) (lf 1794255)) (node (lf 9298240007368016167116) (lf 8781641078763290329156) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1253401) (lf 3252619) (lf 1253401) (lf 1253401)) (node (lf 1466519) (lf 1117024664016584800) (lf 1466519) (lf 1466519)) (node (lf 15101255881) (lf 8191345235418162102280) (lf 15101255881) (lf 15101255881)) (lf 16712114389)) (node (node (lf 52229017165847) (lf 131951999713310) (lf 52229017165847) (lf 52229017165847)) (node (lf 68723570745373) (lf 135802302988302) (lf 68723570745373) (lf 68723570745373)) (node (lf 8265136760400524181660) (lf 6493974574551758274586) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 139104127525053)) (node (node (lf 15369412781) (lf 1080958478769815576) (lf 15369412781) (lf 15369412781)) (node (lf 106115691421857) (lf 882803945067020336) (lf 106115691421857) (lf 106115691421857)) (node (lf 7315693637) (lf 999887084515360800) (lf 7315693637) (lf 7315693637)) (lf 3326211))) (node (node (node (lf 2195484) (lf 3162443) (lf 2195484) (lf 2195484)) (node (lf 1369129474381430824) (lf 1135039059036438572) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1958095) (lf 1062924286097997832) (lf 1958095) (lf 1958095)) (node (lf 132507191861423) (lf 1153052355081388112) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 10404224882845128286226) (lf 3408255) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3825541145) (lf 135800423866400) (lf 3825541145) (lf 3825541145)) (node (lf 1008923978503880856) (lf 1062934181702746126) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 2023639)) (node (node (lf 999887088878043286) (lf 131952939237420) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 106115557073053) (lf 135805524606990) (lf 106115557073053) (lf 106115557073053)) (node (lf 123710025195735) (lf 7231970438291049119770) (lf 123710025195735) (lf 123710025195735)) (lf 140204578824415)) (node (node (lf 15503515783) (lf 1080956280014962716) (lf 15503515783) (lf 15503515783)) (node (lf 9445602264933595480224) (lf 882808893070671932) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1108016365720846502) (lf 8191201142220318539824) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3260687))) (node (node (node (lf 96767761850504) (lf 3490135) (lf 96767761850504) (lf 96767761850504)) (node (lf 8855301943827497320592) (lf 1080989266974900276) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14430134419) (lf 720650712538939400) (lf 14430134419) (lf 14430134419)) (lf 140753663541424)) (node (node (lf 981886983952621714) (lf 1008911876090257472) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11585104750433446281242) (lf 846751500763291656) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 14832853203) (lf 999895880608120846) (lf 14832853203) (lf 14832853203)) (lf 17114816699)) (node (node (lf 10625756967207516209176) (lf 1135009370343440442) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4228341807) (lf 84667764465690) (lf 4228341807) (lf 4228341807)) (node (lf 70925010329693) (lf 1153006175592775706) (lf 70925010329693) (lf 70925010329693)) (lf 70926889590849)) (node (node (lf 828759099802173576) (lf 1080969474154692636) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1026932878649892996) (lf 1153057306910392380) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8255283307) (lf 8781641067768174051376) (lf 8255283307) (lf 8255283307)) (lf 3490079)))) (node (node (node (node (lf 1543577607) (lf 3359031) (lf 1543577607) (lf 1543577607)) (node (lf 15906250925) (lf 1080973873006575656) (lf 15906250925) (lf 15906250925)) (node (lf 1646789) (lf 135805524607056) (lf 1646789) (lf 1646789)) (node (lf 1639378441399468076) (lf 8707863105269526151228) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 1677910023) (lf 3309933) (lf 1677910023) (lf 1677910023)) (node (lf 516119) (lf 9298276011418640646208) (lf 516119) (lf 516119)) (node (lf 1540295950055694358) (lf 9445579717244617195528) (lf 1540295950055694358) (lf 1540295950055694358)) (lf 1859763)) (node (node (lf 103914654638235) (lf 1008892088102420508) (lf 103914654638235) (lf 103914654638235)) (node (lf 33539064438813) (lf 84665818103822) (lf 33539064438813) (lf 33539064438813)) (node (lf 12839492374438441811996) (lf 130849266335758) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 139105067180253)) (node (node (lf 7084274890716363292816) (lf 1135030261064368224) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 35738221944865) (lf 135800424103968) (lf 35738221944865) (lf 35738221944865)) (node (lf 141302345474209) (lf 8117414157129253093408) (lf 141302345474209) (lf 141302345474209)) (lf 141303419248833))) (node (node (node (lf 84122371432583) (lf 3473729) (lf 84122371432583) (lf 84122371432583)) (node (lf 131403519221927) (lf 9297996777246626889772) (lf 131403519221927) (lf 131403519221927)) (node (lf 14832738501) (lf 1071986461069115443) (lf 14832738501) (lf 14832738501)) (node (lf 9298226494919463764140) (lf 9445732872617296904260) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3825410057) (lf 3449251) (lf 3825410057) (lf 3825410057)) (node (lf 1368215) (lf 9372063005305799114848) (lf 1368215) (lf 1368215)) (node (lf 14430052505) (lf 8707863076682223829000) (lf 14430052505) (lf 14430052505)) (lf 16980549813)) (node (node (lf 52228882882575) (lf 864783497096069160) (lf 52228882882575) (lf 52228882882575)) (node (lf 95509714816837451367415836) (lf 135802839924750) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 9298167940976408625308) (lf 8117288053041151606810) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 9445872513899808129212)) (node (node (lf 125356406571176) (lf 1080973871932833816) (lf 125356406571176) (lf 125356406571176)) (node (lf 106115557171377) (lf 135801497845808) (lf 106115557171377) (lf 106115557171377)) (node (lf 15369789637) (lf 8191345248612301635616) (lf 15369789637) (lf 15369789637)) (lf 3211529))) (node (node (node (lf 25840603750407) (lf 3342667) (lf 25840603750407) (lf 25840603750407)) (node (lf 132503030849705) (lf 1117024660661141550) (lf 132503030849705) (lf 132503030849705)) (node (lf 1513262256791076936) (lf 6493947543058389352456) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 9372026984762366017710) (lf 8781713149551467921500) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10404369013426501148690) (lf 105562780491840) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 16711622837) (lf 135804450734131) (lf 16711622837) (lf 16711622837)) (node (lf 1117015867118911640) (lf 846764694902669326) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 17249018041)) (node (node (lf 999903581552459926) (lf 864786795630952494) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139100905971869) (lf 140749501890574) (lf 139100905971869) (lf 139100905971869)) (node (lf 123710025097375) (lf 8781496940485470027802) (lf 123710025097375) (lf 123710025097375)) (lf 9445881521099734106302)) (node (node (lf 2751782921) (lf 8264916049926136627228) (lf 2751782921) (lf 2751782921)) (node (lf 680003) (lf 103362079621180) (lf 680003) (lf 680003)) (node (lf 8121016361) (lf 8117450194722365145136) (lf 8121016361) (lf 8121016361)) (lf 3277077))) (node (node (node (lf 1812127763) (lf 3195229) (lf 1812127763) (lf 1812127763)) (node (lf 434227) (lf 1080969476167958586) (lf 434227) (lf 434227)) (node (lf 51132995625029) (lf 8781370829800298774536) (lf 51132995625029) (lf 51132995625029)) (lf 958515)) (node (node (lf 51129505521691) (lf 136355548954691) (lf 51129505521691) (lf 51129505521691)) (node (lf 12685107355) (lf 1112496869227397128) (lf 12685107355) (lf 12685107355)) (node (lf 16846151899) (lf 882808885621522446) (lf 16846151899) (lf 16846151899)) (lf 2072701)) (node (node (lf 123705863954589) (lf 1116998270368809024) (lf 123705863954589) (lf 123705863954589)) (node (lf 8523341871) (lf 990890334647713818) (lf 8523341871) (lf 8523341871)) (node (lf 70925010329633) (lf 9445723842328297963546) (lf 70925010329633) (lf 70925010329633)) (lf 141304359002361)) (node (node (lf 128655344124076) (lf 8412724189696705167388) (lf 128655344124076) (lf 128655344124076)) (node (lf 15503843529) (lf 990899682174271556) (lf 15503843529) (lf 15503843529)) (node (lf 16846266603) (lf 9445732861622180626480) (lf 16846266603) (lf 16846266603)) (lf 3326241))))) (node (node (node (node (node (lf 548883) (lf 3440941) (lf 548883) (lf 548883)) (node (lf 59927477755949) (lf 1080990364875931676) (lf 59927477755949) (lf 59927477755949)) (node (lf 126458200178888) (lf 1071964475467087940) (lf 126458200178888) (lf 126458200178888)) (node (lf 1925347) (lf 8707746011679214305340) (lf 1925347) (lf 1925347))) (node (node (lf 5704458259) (lf 3318163) (lf 5704458259) (lf 5704458259)) (node (lf 1532083) (lf 1135039059975962682) (lf 1532083) (lf 1532083)) (node (lf 12544308438262509879364) (lf 8117360100739585015816) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 2056437)) (node (node (lf 6241361947) (lf 131951597060120) (lf 6241361947) (lf 6241361947)) (node (lf 138001528610971) (lf 990866690986631176) (lf 138001528610971) (lf 138001528610971)) (node (lf 1810525) (lf 1071960072789655566) (lf 1810525) (lf 1810525)) (lf 70926889361469)) (node (node (lf 123708011454623) (lf 131954818285640) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114341567) (lf 1112518860668239898) (lf 17114341567) (lf 17114341567)) (node (lf 12987084341976450695200) (lf 9445804907121590779930) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 141304358969537))) (node (node (node (lf 11208302727) (lf 3522871) (lf 11208302727) (lf 11208302727)) (node (lf 61026184060967) (lf 1080989266169593896) (lf 61026184060967) (lf 61026184060967)) (node (lf 876623) (lf 140749501890640) (lf 876623) (lf 876623)) (node (lf 132507057823917) (lf 990899676335702084) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14429659287) (lf 3309935) (lf 14429659287) (lf 14429659287)) (node (lf 1515699) (lf 1080989268317077576) (lf 1515699) (lf 1515699)) (node (lf 1761431) (lf 8781532959386884407304) (lf 1761431) (lf 1761431)) (lf 8121131061)) (node (node (lf 120957017759898) (lf 1144000076923781148) (lf 120957017759898) (lf 120957017759898)) (node (lf 68723839311925) (lf 135800423710734) (lf 68723839311925) (lf 68723839311925)) (node (lf 139103322218709) (lf 1153042459476590606) (lf 139103322218709) (lf 139103322218709)) (lf 141304224719037)) (node (node (lf 8265006124671490523280) (lf 139654084034686) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 96716463925156082222497824) (lf 1112511164489383968) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15772459235) (lf 882793493264105504) (lf 15772459235) (lf 15772459235)) (lf 9482770504547611443392))) (node (node (node (lf 110512261243017) (lf 3227973) (lf 110512261243017) (lf 110512261243017)) (node (lf 1450033) (lf 9371810775139363586092) (lf 1450033) (lf 1450033)) (node (lf 6376005711) (lf 1153057310265835630) (lf 6376005711) (lf 6376005711)) (node (lf 13503584176538450182190) (lf 1071977664975962192) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 101715631349897) (lf 3375485) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362543157) (lf 1144046262183510118) (lf 4362543157) (lf 4362543157)) (node (lf 16711852233) (lf 9445804897225986129928) (lf 16711852233) (lf 16711852233)) (lf 991351)) (node (node (lf 105014166282395) (lf 1116985076229275688) (lf 105014166282395) (lf 105014166282395)) (node (lf 103916399665309) (lf 120952453488654) (lf 103916399665309) (lf 103916399665309)) (node (lf 69825498701855) (lf 6936768489915630878746) (lf 69825498701855) (lf 69825498701855)) (lf 115457138711704186634747966)) (node (node (lf 6912548903) (lf 6641539521041959993372) (lf 6912548903) (lf 6912548903)) (node (lf 141300197728417) (lf 999895882286219312) (lf 141300197728417) (lf 141300197728417)) (node (lf 1099008066820260036) (lf 8781650066171335786528) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3244301))) (node (node (node (lf 1216014783430770703) (lf 3293521) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 106114751766673) (lf 1080969475765305396) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839167571) (lf 8191047997842755108872) (lf 5839167571) (lf 5839167571)) (node (lf 141303419363565) (lf 9445804944504986124382) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 102815008776339) (lf 1008892084880957468) (lf 102815008776339) (lf 102815008776339)) (node (lf 16711622825) (lf 806229004821676040) (lf 16711622825) (lf 16711622825)) (node (lf 6376087635) (lf 1062937480237678606) (lf 6376087635) (lf 6376087635)) (lf 8523833403)) (node (node (lf 53330676293663) (lf 1008905282241953844) (lf 53330676293663) (lf 53330676293663)) (node (lf 9298023808194401632412) (lf 806241100657721370) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8265145767599913156766) (lf 8707745992987516633114) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70927023841401)) (node (node (lf 11879653543) (lf 7084360458003596869660) (lf 11879653543) (lf 11879653543)) (node (lf 1459221259681833026) (lf 999902483382517820) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 8120770601) (lf 990888681219424304) (lf 8120770601) (lf 8120770601)) (lf 3522841)))) (node (node (node (node (lf 1204359) (lf 3506479) (lf 1204359) (lf 1204359)) (node (lf 1450157) (lf 9372062967922403770396) (lf 1450157) (lf 1450157)) (node (lf 126458200178822) (lf 120958292295760) (lf 126458200178822) (lf 126458200178822)) (node (lf 59930565189677) (lf 999902477678149692) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 5704687641) (lf 3539297) (lf 5704687641) (lf 5704687641)) (node (lf 12685090997) (lf 1080987068756918336) (lf 12685090997) (lf 12685090997)) (node (lf 14832804037) (lf 9445525674049088651272) (lf 14832804037) (lf 14832804037)) (lf 2056439)) (node (node (lf 4093911069) (lf 774704907478728732) (lf 4093911069) (lf 4093911069)) (node (lf 35738222026805) (lf 999897532694511624) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725987057749) (lf 999906875724562446) (lf 68725987057749) (lf 68725987057749)) (lf 114852675792889672658419772)) (node (node (lf 106113677893777) (lf 131955623592020) (lf 106113677893777) (lf 106113677893777)) (node (lf 12819226783) (lf 1112492472791433248) (lf 12819226783) (lf 12819226783)) (node (lf 141302345490653) (lf 8117360113933724549152) (lf 141302345490653) (lf 141302345490653)) (lf 141304224751857))) (node (node (node (lf 1122313) (lf 3522875) (lf 1122313) (lf 1122313)) (node (lf 61027123585039) (lf 9298275998224501112872) (lf 61027123585039) (lf 61027123585039)) (node (lf 1695949) (lf 1112518865097424988) (lf 1695949) (lf 1695949)) (node (lf 139104127590605) (lf 1153029265336959044) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14429708439) (lf 3424627) (lf 14429708439) (lf 14429708439)) (node (lf 2023609) (lf 1144046260170244168) (lf 2023609) (lf 2023609)) (node (lf 14430150857) (lf 1062924286098538504) (lf 14430150857) (lf 14430150857)) (lf 7852433461)) (node (node (lf 18144022454287) (lf 900806796556959774) (lf 18144022454287) (lf 18144022454287)) (node (lf 33538661785629) (lf 103358119960590) (lf 33538661785629) (lf 33538661785629)) (node (lf 139103053717661) (lf 1071986461069115406) (lf 139103053717661) (lf 139103053717661)) (lf 139104664527069)) (node (node (lf 12148088965) (lf 7379400274593406222360) (lf 12148088965) (lf 12148088965)) (node (lf 96718788228421268019740704) (lf 1071955128343183392) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7315693667) (lf 8781532972581023940640) (lf 7315693667) (lf 7315693667)) (lf 3227907))) (node (node (node (lf 7379454317793297612932) (lf 3457353) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 35737416605737) (lf 9298167914032467279916) (lf 35737416605737) (lf 35737416605737)) (node (lf 6375989263) (lf 74772159512584) (lf 6375989263) (lf 6375989263)) (node (lf 140203907735783) (lf 1153043558988234832) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 828750302635278472) (lf 3539325) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4362543145) (lf 135798813253640) (lf 4362543145) (lf 4362543145)) (node (lf 16711950489) (lf 882790193923571726) (lf 16711950489) (lf 16711950489)) (lf 2040055)) (node (node (lf 122606218076311) (lf 837764098355052588) (lf 122606218076311) (lf 122606218076311)) (node (lf 106115557138605) (lf 122057803939854) (lf 106115557138605) (lf 106115557138605)) (node (lf 105784551419033653416149022) (lf 8191147086930162090010) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304358887647)) (node (node (lf 15503532199) (lf 1080950782456741916) (lf 15503532199) (lf 15503532199)) (node (lf 7121298999747529801888) (lf 1071955129416925232) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16040911075) (lf 7231970450385677025328) (lf 16040911075) (lf 16040911075)) (lf 3162383))) (node (node (node (lf 10738606216) (lf 3359063) (lf 10738606216) (lf 10738606216)) (node (lf 7084346957107568115856) (lf 1080973873811882036) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14698586323) (lf 6493974564656153624584) (lf 14698586323) (lf 14698586323)) (lf 140753663541484)) (node (node (lf 981871590655615122) (lf 1144000075715338268) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11584834534455804051482) (lf 1112477078017802248) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 8255135771) (lf 882802288551657486) (lf 8255135771) (lf 8255135771)) (lf 16980598971)) (node (node (lf 10625612834976808796184) (lf 900822189719748666) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4362592303) (lf 1112492472388780058) (lf 4362592303) (lf 4362592303)) (node (lf 9371950412022486253726) (lf 999883785980477466) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70927023808577)) (node (node (lf 11879653513) (lf 7084387479601361141788) (lf 11879653513) (lf 11879653513)) (node (lf 117111747289221) (lf 1112518862949941308) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925227) (lf 1153018270220681264) (lf 1925227) (lf 1925227)) (lf 3277083)))) (node (node (node (node (lf 1613957) (lf 3391797) (lf 1613957) (lf 1613957)) (node (lf 1941677) (lf 1080969474959999016) (lf 1941677) (lf 1941677)) (node (lf 4899512329) (lf 135804584968272) (lf 4899512329) (lf 4899512329)) (node (lf 1639370194860933164) (lf 8191345264005464424508) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1243039680132513810) (lf 3309929) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 516153) (lf 1117024661869101120) (lf 516153) (lf 516153)) (node (lf 1098999269653364932) (lf 8191201120230085984264) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2056403)) (node (node (lf 761885) (lf 864776900026302492) (lf 761885) (lf 761885)) (node (lf 33539064504365) (lf 1071955126732570632) (lf 33539064504365) (lf 33539064504365)) (node (lf 12839366271999406669852) (lf 120952453726222) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304224768237)) (node (node (lf 123705863905425) (lf 1144031962760986710) (lf 123705863905425) (lf 123705863905425)) (node (lf 1581121) (lf 87966299349024) (lf 1581121) (lf 1581121)) (node (lf 141302345490593) (lf 9445525687243228184608) (lf 141302345490593) (lf 141302345490593)) (lf 141304224555201))) (node (node (node (lf 1188989885655097350) (lf 3375425) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 11879702695) (lf 1080962878158569516) (lf 11879702695) (lf 11879702695)) (node (lf 1925327) (lf 1062971569863491678) (lf 1925327) (lf 1925327)) (node (lf 9298240007368016167084) (lf 9445723865418042146884) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1677910025) (lf 3375481) (lf 1677910025) (lf 1677910025)) (node (lf 1564839) (lf 1135039062526099552) (lf 1564839) (lf 1564839)) (node (lf 16711950551) (lf 8707854069482969071624) (lf 16711950551) (lf 16711950551)) (lf 16712114357)) (node (node (lf 52229017165839) (lf 1144001176435408926) (lf 52229017165839) (lf 52229017165839)) (node (lf 95507501207548606221221916) (lf 107756703342606) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9298167940976811344028) (lf 6936696432321592819738) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 9445872513900345131228)) (node (node (lf 15369347205) (lf 7379508360984463310872) (lf 15369347205) (lf 15369347205)) (node (lf 141300197744829) (lf 1112496871911751728) (lf 141300197744829) (lf 141300197744829)) (node (lf 7852564549) (lf 1062937480238071840) (lf 7852564549) (lf 7852564549)) (lf 3547567))) (node (node (node (lf 2195500) (lf 3195211) (lf 2195500) (lf 2195500)) (node (lf 1369129474381414440) (lf 9298276000423524368428) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 16040845519) (lf 1071931485486956552) (lf 16040845519) (lf 16040845519)) (node (lf 131407411994799) (lf 8707863122861712195676) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10404368998033204142098) (lf 3441023) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12953526453) (lf 135801497608240) (lf 12953526453) (lf 12953526453)) (node (lf 1117015867253227672) (lf 1071941381091704846) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 2039929)) (node (node (lf 8191210140627843104918) (lf 1116987275252531244) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139101174472877) (lf 130849266098190) (lf 139101174472877) (lf 139101174472877)) (node (lf 140202833862875) (lf 846761397710192666) (lf 140202833862875) (lf 140202833862875)) (lf 140204578824383)) (node (node (lf 1035923583082487942) (lf 6641602571436743295004) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 9445602264933327044768) (lf 1112496872717058108) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 6913040457) (lf 8707709976285125509168) (lf 6913040457) (lf 6913040457)) (lf 3293455))) (node (node (node (lf 96767761850504) (lf 3539287) (lf 96767761850504) (lf 96767761850504)) (node (lf 8855301943827497287824) (lf 1117024661063794740) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14698569875) (lf 8117288043145546956808) (lf 14698569875) (lf 14698569875)) (lf 140753663525040)) (node (node (lf 1286173) (lf 131954280783936) (lf 1286173) (lf 1286173)) (node (lf 12819341499) (lf 846775145363636232) (lf 12819341499) (lf 12819341499)) (node (lf 16846135515) (lf 1062946276330831886) (lf 16846135515) (lf 16846135515)) (lf 16846250171)) (node (node (lf 88521357631641) (lf 900825488254632000) (lf 88521357631641) (lf 88521357631641)) (node (lf 4228341791) (lf 98416626106394) (lf 4228341791) (lf 4228341791)) (node (lf 53332690051105) (lf 8191345245313766752282) (lf 53332690051105) (lf 53332690051105)) (lf 70926889394241)) (node (node (lf 12550791341) (lf 9371810766343270563868) (lf 12550791341) (lf 12550791341)) (node (lf 1026937276696404100) (lf 107757508788275) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 8255299691) (lf 9445723854422925869104) (lf 8255299691) (lf 8255299691)) (lf 3178785)))) (node (node (node (node (lf 2617319431) (lf 3408183) (lf 2617319431) (lf 2617319431)) (node (lf 130304812916909) (lf 1080980470076440616) (lf 130304812916909) (lf 130304812916909)) (node (lf 13490495625) (lf 130849266335795) (lf 13490495625) (lf 13490495625)) (node (lf 139104396091627) (lf 8781650081564498575420) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5838675991) (lf 3342701) (lf 5838675991) (lf 5838675991)) (node (lf 974911) (lf 9372062987713613070400) (lf 974911) (lf 974911)) (node (lf 14967038163) (lf 882780299124572168) (lf 14967038163) (lf 14967038163)) (lf 1728691)) (node (node (lf 121506840682651) (lf 1026906486611935260) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723570860077) (lf 98416625664014) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103322218715) (lf 140746078945294) (lf 139103322218715) (lf 139103322218715)) (lf 139105067180221)) (node (node (lf 8264866511433774596240) (lf 1144037460319125600) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 70922862567473) (lf 990879885126164512) (lf 70922862567473) (lf 70922862567473)) (node (lf 17248821409) (lf 8191201133424225517600) (lf 17248821409) (lf 17248821409)) (lf 9482770506747171700960))) (node (node (node (lf 92918464454791) (lf 3522881) (lf 92918464454791) (lf 92918464454791)) (node (lf 131404458762415) (lf 8265006130714777223212) (lf 131404458762415) (lf 131404458762415)) (node (lf 15906480325) (lf 1071986465699643500) (lf 15906480325) (lf 15906480325)) (node (lf 9298240007367613317292) (lf 8781713136357328388164) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10330428900450345598984) (lf 3506553) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 2023591) (lf 9372081019704308629600) (lf 2023591) (lf 2023591)) (node (lf 16711868569) (lf 8781650052977196253192) (lf 16711868569) (lf 16711868569)) (lf 16443547861)) (node (node (lf 52231030431759) (lf 900812294115098664) (lf 52231030431759) (lf 52231030431759)) (node (lf 106115557187765) (lf 5369126926) (lf 106115557187765) (lf 106115557187765)) (node (lf 1826911) (lf 8191075029336124031002) (lf 1826911) (lf 1826911)) (lf 9335178535360133824700)) (node (node (lf 125355869667460) (lf 9298059816646293913624) (lf 125355869667460) (lf 125355869667460)) (node (lf 106115557171361) (lf 990888681219186736) (lf 106115557171361) (lf 106115557171361)) (node (lf 134706081079493) (lf 8707854082677108604960) (lf 134706081079493) (lf 134706081079493)) (lf 3227913))) (node (node (node (lf 43432789794823) (lf 3178833) (lf 43432789794823) (lf 43432789794823)) (node (lf 106114751783057) (lf 7084387492795500675124) (lf 106114751783057) (lf 106114751783057)) (node (lf 184723389923400) (lf 6936669400828223897608) (lf 184723389923400) (lf 184723389923400)) (node (lf 8855513644349823500462) (lf 9445795936206219739228) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 102815008792731) (lf 16107307075) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526441) (lf 135805658841139) (lf 12953526441) (lf 12953526441)) (node (lf 1794139) (lf 882793492458504206) (lf 1794139) (lf 1794139)) (lf 1153058410315284664)) (node (node (lf 1318945) (lf 1008901983707070510) (lf 1318945) (lf 1318945)) (node (lf 139100905906333) (lf 140754065293326) (lf 139100905906333) (lf 139100905906333)) (node (lf 140202833862815) (lf 9445579727140221845530) (lf 140202833862815) (lf 140202833862815)) (lf 9445881521099733975230)) (node (node (lf 31339370061833) (lf 1080958479038251036) (lf 31339370061833) (lf 31339370061833)) (node (lf 811075) (lf 135802303152188) (lf 811075) (lf 811075)) (node (lf 6912811049) (lf 8191237171017337569328) (lf 6912811049) (lf 6912811049)) (lf 3375385))) (node (node (node (lf 10403111059) (lf 3277149) (lf 10403111059) (lf 10403111059)) (node (lf 483379) (lf 9298023806540972556346) (lf 483379) (lf 483379)) (node (lf 6241820755) (lf 9445453616455050592264) (lf 6241820755) (lf 6241820755)) (lf 1007699)) (node (node (lf 237595) (lf 702645114417414168) (lf 237595) (lf 237595)) (node (lf 16845873339) (lf 74772159815688) (lf 16845873339) (lf 16845873339)) (node (lf 14967070875) (lf 103359462211598) (lf 14967070875) (lf 14967070875)) (lf 70926889607277)) (node (node (lf 106113677910169) (lf 1135012668878323776) (lf 106113677910169) (lf 106113677910169)) (node (lf 8523341855) (lf 1112510064575086618) (lf 8523341855) (lf 8523341855)) (node (lf 70925010313297) (lf 8707863086577828479002) (lf 70925010313297) (lf 70925010313297)) (lf 141304359002353)) (node (node (lf 15704998060) (lf 1080987066340999196) (lf 15704998060) (lf 15704998060)) (node (lf 13893181575) (lf 1112510067393658948) (lf 13893181575) (lf 13893181575)) (node (lf 1941739) (lf 9445795912016963928112) (lf 1941739) (lf 1941739)) (lf 3359011))))))
set_option maxRecDepth 524288 in
private def p36885 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd27b8c2e1079d3dbe2ba85189edb0b7c1e84f6b9e7606927b4c223072e094a7b3c47b0a353d9627f80f4906322944184f63906a1f327b0c48f0a693bd62128ef48ff722943fd487d918a21f27afc1e300713d76302843a9eb7164c2b54f5989e61d3c2c7856a9eaf18140fd4f558832118a7a8c2ed1e9318141004f2989fe03ba792c4271e613366218842f0ea71b5436885648bd717ac1f3445980aa1f0c3e288c3118a1fa43de80d7000200e20eac44b03aa3364792843d08b2161469344599e523c9421e8cd908b211242258571086210bc3a98ce3094610742b38565080e3d24327898702f203fc4fc4f299e4a10f466c844708963482792ccd91e4a111c224844b084a3ca42c28f511a1d3d4e09181a69ea315c42198431085e1d4c6888cdf0946159c0968149199e3d3c101820903f608ec6774f4f80ae1f0c46187e91e9b03fc77a4f2983aa112c68a4cd983aa111c22c8449089615fc2c08f290ae210c42178d331a5a33ac251841d0ace159420381490c9e33644c3810702f227e27a5c2fd01e13d0e07d8f431e411fbe45287ee9e93338c0a48cd29e8b128c2b243058e9e15aa0eac3051e4a1124225857103aa3d12393c015009d1c6e38d87270d413d1e014841f08153d16218842f094615943a787529e871f0c46187e91de91d4e689843d1a490756224844b0ae210c421785070b02110c251841d0aca101c20486d10e9e1d4c0ea802b19d22d6416180cb1e831b7426d4f3d842a06fa79ac23b03f53cc679a8056860b3c9422384590892112c21384251e4e10f479883050016006420e802918a634a46908d2b1102340c79e811700aa1f2c3e68887106a227444186150a363cfe2d6847b07ed3cf621e8d210a1e144c02a87c5118a1ef401c81d903c633d4335821b15460fb40df4ead843609ba440c70b0416046c1f7c619053a0162182c43d0ae210bc20e840908161b5425084a7060a11ec1f784b1092634ac2e785d31e721a843a58f3b0f461e9c37e871b0cd6340c7568d291a4233d4103851b0c323c6c4404f3b87760f2c1614f398512004279ac29d0c310c162b883051a553cce1048f2e860b10bc20e8409094e128436a840b0b9e174c1828289002e0042182c433085e3ccc79a86dd0db60b0c35083051e6f090c3304305886610c43c783050df53cd626e80cb01920b0c1dd87a70cd63aa40388c5319ea078c49f4f338e961d4435082c30db6032c26e4f31888e112c798858119c93cc621e8d209e5f078c74d4f2d8dfa1862795c7a90ca61e8a792c447089610fc6878f2b09463c92795c441087e112c6868f29889615fc68a4813910e204a793c4470896343a792c43f0892112c2b88431085e15943a78d129e4721a4441845d084a145a745c4411d153c8608480549e3f16042314f1d80b60a7430b4f1b910e22722b6c01707ed15a62b684350ad13b0621b84390acd1d7e368838d1d811ce6368875e86970d2c37787389e33005421183f69e2f0b9c0fa4f15850a0b6c1494f13806e3c463e788c30f753c3e0838d8e9e1b0ab4154815c9e17164429c485d90ba10b2784cef110c13c1e02b8f0588ba3c0e3e6883510d11efe45a87be9e0311ec2994eff870e1e2c1eb4efd82223532179c27f05e5234646988d09d873b0c1d446df8d9e0b9c36f4efb89d604ec06b4ef985720f5a77bc19307a93bd603d80d69de73ba402b4ef1918a2112777c89b07cd3bb673a87c29dd701541f28ee98f9a20d44264ee7910a230c42f483f907e21044674819917a2062414c8d310513b9615c80ce9dc71b3c36f4ebf8d9e3afa770c4a30acd3b7e06481a09dbb12243504ed78d9e0b9c75f4ea18722197a437ced710dd206e0a082a51d421fca3dbc7b710353b6e36886e90eb53b66142835305ae1af41494ed791a622da76ac83b117722f445d4ed38d721cea768c28505ae0a4a0acc39302a505560aa82b902b13b3e0b88ecd8f8a23143fc4ecb8d7a1cea764c7b7107d3b1e2d285c68fc722f43f148ab8d9e1adc16e86de8f731ee445586829d8b3acc3ef4ec39072205e46588169d831bd43af4ebf8d621b7a75ec6e90d413aee36883910ebe1d8434c823d05853ae6064804e9d6f0a1c36886f50d410dd61ba8eb58dca0bc613f82f09d67234c4374eb18dd21d7250dc5ff03f5286604a88490fbb22943ee474189f203ba39ec7410d0e1cf240ec6bb0e7d0ebe1b783af07b30a9440e883687ab0f6415483d4942b286c50a876d14313abe54b8ac90ed62b2a756cd210236340a755c6bf0b8d3aa617281f4912f128c20445eb909617ac3d9c7b3112d226e44d8ea7916a211a752c2df03ea3a8e15b83d0893b1b3424e480d901a3a8645e88209d3f0b7c17281a49d3b074c2d285d49d37015c74cc2511d2f1f1446288109d2b0f6c2da83e68f63015c3e387b1108e0f9a749c5b50c2d3a4628c8e8f8f923a36452887e9d1717fc21d4e8989f61a82743c2f9028e03b2742c22d00c93a0e27f843a9d030b841eb4e7f851a0a9440a881d91a6207273ec1ef00991e061c986e90f0139ee3e18e7991861f3a73bc0c1058539d646187e89ce71fac46287d0853b227444387ca85330a6414e83aa8d57143c35587108f031b442af87810ebd073e36981cf058539c61c686f5061539be0d980109cdb073c2ea4e6b8056103a734c2c7061e0ea252ec24b14b9) (ReplayFast.packedGroup 6 0x228c80dcfc100ad40666ab8f9581ce22ca7bcc6650ba619dc7accf3b0586031c0d04e698f163b7a46cc7c31cf21f2c45388d38be208b4462806500ce15240028820919704ec77d88c98002018a462c5f1045a192a461c12d01a204ec4528e0f0b2213cc22b856a917b07ac0f982c29163006c3e18e7900c922be07b889700b622bc67f88b101ee225c02d87c31cea047c6ab807b1df6383c2c88d5700f603dc02d87c31ba239d477d8e0f1cf22284096806701aa088c11682ed116b3d2470948a188a62282459c029201122c607b889700b6091c3e288af99fe03dc3e18e75023e355c77a812d115311142278e0f0b2222862798ee0912f384410182091ba21f1479a8e1308a233fa448c2871f1117ae1ed85ea911b0f6c7ca488784123c92182c4570609221622b8f788db3114c44b45cd8d9617321f2c3db07c90fa61ed83e887c70f6c1f143e787b60f9a177c27f05dd1b1e36386d889371b3424d47498d921d223a3c6c90e8d0bd613f82f4851b09f4146486d86da39a2420c4571eb120be420882e8fcf21043f34855917a2152401c8bd100520d645e886c8f6b20d43da47d9906a1f62411c8c510450026462800889e322342784875911a21d2428c88d10a106a645481a8901322a4404484f9152213a406c8cb10191eb646587ac90f3232c464482b919620aa3ffc8d30ffd202e469880a8fe3234c3f8486b910e2362419c88710651ebe45a87ae8b47230c2d14821918620823d5c8c30f55216e46188a090b3230c442468391661a0a42bc8b10d05215645786828b4722442d144f190f213c2235c86b08d510b642d842c904b2164216482390ae10b2410c85508590a9641282a4903f208c152480390420a92400c81f054906a640181a88fff1ffc0d447ad900206a2004c7ad00111ed63da80088f5f1ebc00447ab8f56002280bc3db082e3bba80ac01507e93ac63688eb09d3b1b4c74e4e95882e3a523adc6d10eb51d8e36887628ebb1b443ae47618da21d82042c28901090a4e14282929cdb1b4c73645d58da61752803c21714351fa623d85348f8b37445ef8bdb19fe1fa407b87c501fe401c6ab4fed8ba6075a7f1c20f03f5211e210804a8f8b374467f87c51fc51f3e77887bc8f8b1fa407b8c932022380400d87cf00ae105c3e247cd841e06fa3e2c7c5118a1ef43e68835109a21161ed8fec8f9f166c6498e11082e0f6c649801b01ee211c0068741025a018c3e887cf118a230c42287bb1fdb3fb41f248478406324c00d8e95108e211445a88c50fa61ef40318037007204b405a81d90342404e0df81bb0d823b42808c4f92015403e00b843d092a40362e283f8a017166c7b04fe399fe37447f187e89fff115421d4fc989ee3f223f4cfff200a1fa2804c0130021401e03584210b360324028819f03e607ac0a3814505851fa664987e91aae401c27c859b1ec2105c7004f61887a3d82803c7e91aae324c00d80550f86230c3e78063025a1d0403f806506f61f1446287bd17b22f740af8037007202d405b80bd038a0a942cd88211fca401c0d088bd04da1fcc4ff89fb0a8a0502803cc93003601543e188c30f9e018c096806504461f1446287bd17be2f6c7f28037007202d40ec81a107720f2413682c313f200b420081d69fff40147ff500180d64002802c06b200700a421090018192004c0254fff823e355c3f4c07b1926015400d87c311861f3c3f480631df604b47078ffd89e616447fdc4531dc13fe621784350a69229e44388a69fef083c0de4ff5887a123c1fc4ff38e8a192a7e9c06b1fa53fc600a843d091e3fbe21183f29fdb023401b4fd388223f4a7f5c5911c1d3fa61e48fdc9fcf1bbc0ff4fe58f7a1f4401b8063016a04b40cf4fdd804a3f727f1c0ff1aad09de1dc823f04ed3f8600981ef037d3f7e0358fd29fbb009c1614fdb8be2192a7ecc5ad0c393f5e79a866e9fab226c30b4fd381923f460f780508f8320d43e04fcf823e1d02029c22303f50146028800b00a53f3621e848f002e0fca79ac6051e693f2e38585189f9313d43504827854a210441347eb918a1faa7e3c60704013f167e280fb022235627e2cd9d020e34da7e1c7bd1f8323143e24e71802e0fd2452c2871ce121fe43f88a510913efe16f81a69f7b1bcc39c4a3183c628be02b8e9704ad28965178a250eda28c27ddce9704a53ec61c28fb102b50c2e143838b06153ee6087811b020a34f27dbc98112f21db44be4fb58b0614627d9c28706153ec615683ce9f5f1c143858d269f5b10440254fab873a094a7d4c2231e913e9e06481a49f4b0e7c19d4895917a22527d1c60503f93e860d1819f05c20f427cfc00b03753e7605a80949f3710944564f99823e35d27cbc46d0d4122b603d80da901b22b434147f5911a1fd211ac2a5101a08d27c4cf890d413e562da87b09ed31e947b486609f2711ec29d4f8f887a3e3a7c8c0b503493bbe74985b51ddd3e3e2998495091a3e0a7c6c0970fb722d43ed4f8b8fd2230c4214873917a21ca7c4c60708753e1e30386a0913b01643e58887113a109c7494f8585d20b0a7adc74f1eb53c2e2798f0a8ffb20d43fe4f838876180630186010d413d7e20c8f5e9f03088c1004f7d9efa015a7bfc01508460fd27bec7cb110e22747494f7b85da07fa182c59706093de63ac856a9eef1a2434a873e9eeb02d401a4f738176)) (q (ReplayFast.packedGroup 6 0x41c02c437180d60f340ce4305879a04fe03581a481bb08e4161405d99fe03747068e1100ba1094228844f1c26383c1b8813f025a05246ab810700b21f0c73c8e7501b2035c17680011f52018209fc4511c260dc4134842708a2384c2278e0f027e37441b887cb0f8e3c6c3df86190c2e1c0c2d68e150b2e0c1447b84311aae041c44e8e01002e0fd420f882e827f0dc409f8619113e3d8c134413f8e0623c42cb8e1480bb03747068e11027e0dc402e8269025a1f0c73c8f951cea0374706811700ce088c7a482ed2052406202ece11027e0dc406e8e0d00ba09a21b8c2091186374202ec0dd1c1a045c02e41c78b9e16aa02ece110d06374410487c91d1a1f2c78d80dd1c1a01742b881c70c3210ac28c41c780ba384406e90251c1904f636b85e880bb1a0c6e88e1104121f2474687c70f7e1f2c78d80dd1c1a017430e86190b5a10ac28d847b0906380478c882e80bb1a0c6e88e1104121f1c75387bf0f8639d473c87cb102604fc06e8e0d02be2f645ee87031c2a071c21485f30c1a224c70088eb06e2088c7a482ed2052355c4778309060623dc7078229044a088c5ed8bdf1166003c03c807f010604f402e89cd1f4f16f42e286a0827b2f6c5ec8bdd17be018c3d7813d0f5a200416282c303d23fb247bc4ff06090dc6033806504a2094c011802106e20b3c1ecc3d9075523be09f8f4901c622ca475ce111ba20824417489389060fa2417cc9300e2006c51881e3072e3e4401a41c781ba383409f8e110e0638540e387090e021a0c6e887c70f7e1f0c73c8f630c822f645ee885d07be00141ee806300ca203411182250452235444985cd105e1d1c7a48d5711ee23b4475864f11dd23de0028dd117b22f7407280e3060a383c09e88011166078464980bd00691a0e09f80dd0d063842478c6fd0e0638541e6866b11b31d3c3d246839c1a230c34185ef04763f8a448c0c111791a0e12387cb1e363d8c0af8bd917ba185c30c86a90e061c0470a83cd0cd6071c42e83df07ba23c447b868306e23b241d641c789be13841828e0e827f03747068e111c2604fc08b8055025a17c45ec8bdd0f86071c73c8dd11f2a22446ab81070c9522460358bdb17be05240a381451c1e22f4270882107b6380437bc0150052107c026464b9cea139444880d6827f384470980dd1c1a2f645ee813f1ba208240e38269822e01620e3c22d041217c43e587c311b23c6c40988a71cf218641288253118a192403280670e061c040e38371059e1d24010880311ad04fe7088e1301ba38341348fa72046091c2f8815f17b22f743e587c31e36192c30b86190d521c0c3808e15079a165c70784e110420f7c1ee86831d92045c47088e3027e0eb2325c7cb114e17c437b82230c9616547078745204123a673a84e501b6224600388208def080c0fc82ed03f61bdc21c8433086e1f2474687c31cea15c45ef81172052355c07780831122165470784e1104214641ed86131c021714474502989ca22b27d3c0f71f4e0152813c02900913e9e7088e130be2037470687cb1e363e9c30c90258e0640862cf8e149f4f06440c68fa7202700a4479c01311e53e9e10187c31cf206440c98c9300360194111827511cf167c337426981ba383470882692046384c2f887cb0f861f1c78d87bf11ce185c30c87031c2a0f340d181a100d602d4649801b006a179401b4ee18b921d0c32248e7822e080c8098c93003639e4032822303f207ec37b8439086e3e5470985f11dc2383c270813b1042355c47383030a8e1d8c477426981ee09a402a48f383de0122134ce131c2217c406e8e0d0f961f0c78d90210c2e186435487030e0238541e6826900d63e9a134ce15079a39e41238e0d02be2f645ee8c930036019411790251c1e138441083df07ba1a0c76483ad11ee237413488f2905f39d4272882107be001c1ee80db0d0620bc178502588a604a427f8ee0a0431f0c73c8e111c2617c406e8e0d17b62f7c101902119263e5400d8065044607ec0fc86f7204a383c270813b1042355c1ed80e3060638043b18017002200ac01682c3079207b40df81bb04e2171416e866f0e7e1e8a812c4a31d81408e08b8054a02701ac00981ef2026068a810c06b17b62f7c101801303de06ec0df86c11e2a06940248fe987723fa2454c7250c01225e74a8c9281bb33fc454812d112e0374212844f1c1e05247a78d56915333fc45480dca03f13ac7a74feb846e0b0a7cacc931f1f006c0314f799fd201227acc20900ad230e1018f34915f115420448a38036019206ec0dd19fd1f1641f871081bb225c02b88a3025a1f1444b8e110f961f0c78d8e791cea018c03380010036088c1168c931c263d244578d5701ba230c7f548af9f2a3d2206ec2ed08aa04b45ed8bdf1aae0c2c06e86f90dde10ac7c786170b6a3802451c59b112e407444b80572042225c3e288af0f96204c45182531cd30e5c76f48a38f8639d470888970f8a228c707901f1c26088c7a488c31cd2355a461c2ed118613ac031800101b939a63e282470446384444b88a31c1e407c7098f490c0a40844578741060601fc22a8bdb17be39a47bc86609cd32f6c5ef875f1cd2197c2e98f58a043225c3e28247115e324c03881a3072e28c280fc8d900ad407680d87d0914716442798e11112e1f144518e1308ae3b82451c4f30b22114c2b58743118a) (ReplayFast.packedGroup 6 0x44409580ef017604b40b88f950ae2160c22885651c2a1d3c70948b588a2088c45a4dd1816a43a244bc255112e04246cd4897912e435c12a8d9b00aa1f0c73a8e790882422c00c80010db2383c22781371df6019c6ab822309f2429c709822d213a374273fc12d00c5384609b81709c03437c0b887fb0fa9225e12a8d9b0212435c7088e01112e006436c8e0f000209546cd80550f86113c09b8e7900ce006c6498021004609546cd80550f8e3a9c2da83e90f921fec3ed8bd917ba121487480b502de024c1b782c71cfd43a6009804b009e439e0f78072a1cb00b4161489784aa366c79082551b361f0c73c90df1c1e1f1c75386d90052225a86fc44f21bd438e0978ef59dea018a870c07b0129380686b8fcd1c01437e09b8062a1bb127c23c50d980c639ec02a50d7a1b2435a86dc5f91d05435e86b8e1104aa366c79087c31cf2422a86cc01b0842324a852d05d00cd422e220908b2149435e12a8d9b0212104420e90d31c01435600d8036a1a716d4865d0cb00a943363028e82a12b02ec01b505783f607fc0e59027871209127e8cee911253a6e02a8e698fba1f223f6c7db0fd9211609d8f4e84ab2114064825497bf08dc0fd4bdb889e04ec033425599fe3f446e890571c020f6c8668845204e01745ed8e0d022e120c84680550f961f0c3e387c9102639e47538e8d00521b644498e0f0bca113c270851720ba15c40338255025a39a25edcfd1219a211402e801320ba00a402781d903e23744813805d17b62f7c2cd909121a6124424490c91d361104101909508aa42ca869c4410a7a13743948ebe9fa32114866806b1fa143462ce8538a19f032447950cd88422112865cee907cd43262fe85fb0d4142ce22090b2a18f03fc02a50c580f603fc77d50c3837606fc2e08292a18319b4394863aa17f03242cd81a707720f247ee88f2a17b17f42fd9052a1773f2435085fd087542e61ed8417211942de2d683e6a16b10fc21d50b38c7218f43948674a16311ec857c4a108f1426e22788a2908b33fc84d8844a15b084c31c4845992601748558e01082e2112855c43f1ce142a626581a6a11713cc27c8e0f1aae113c84550a5a14a384c853c5f91ffd429622890a3a0ba0192738c5c31ce1428610b81bea13f015c7e18038a13b17fc10981faa137104420e8e01108a33fa82cc0cb034d21161ed8845211a3832422cc930036409c02e84410b3621146e881e30f9e417401c847b0f7614d473c84f300ca113c70748458b3601742208c930036409c5ed8bdf212241b4709845120ba228c82c87d10fa63bc43df8844a12311042e085bb212142667e48e8aa12f14043505095840618f42908e8aa1271cbc7e4843aa1233f2429c85350e3a3b72847cfc300a941b62fc821d20d9423608b84831dd5422e09d8062a11317fc31c507b802e170c7fa503187ea0fcc83d843aa04f40c481380f700ba016c3e18e750bfe03dc10b9007116607fc03c80e305da0e246ab8fb301b61be427584e51c1e413c706505780ba085c82b50879f82016a823c015208d421639186a0a1071ca431a5081887e107c2e19014a0ff00540649046a0fb120c1f24277843a09da83dc4fd0b72414a818c05d042e40c283bc59f0f51413600b85c307f140c683b8cff00ba324c81380f700b611542ff87c31cf23f0400d9031089e383c2ca84a3200e088c0ff8061025a413283cc7a90f4e1ba43b150779c26017481380f71926016c3e18e7919fe41d62289073a0ba228a838c38d0dea1d8a837c5a50ba941b633486388d071144341442d8fde10b2835c5ad0c711f3e0f1841700721f3c1f25027a04e33fa82bc0170b8617fc82b81c3037e0b6414950538916124c3505027a04e01742fc820301ee41ac02a87c31cea07fc17688b320a601e40718e0d1aae3de627280da84ef004c334806b03de09cc13b8279047a39dc7bc506b80ba17e410180f71926015400d87c31cf2401c11181ff20b20184222844f025a383c2ca84a3209b159c2b480e51149409e8269026a0d3138428b4e77818e39da833c84d20cb3d8c02a505381ee017408f8d5700f63bec8295063894e02ca813ce1308a2380410180f700ba409c0c480550f861f1c2ff90071cf23a9c11181ff20b201941c4806b0026006412281cb037e013c2d6841107cd409e7098451040603dc02e85ff200e088c0ff90590712409c0f7905f83d20912813c013037e06ec2e08f15204d413602e904d20bd418637783b9079a3ecc08f873aa09b17e421f8203002e170c82690570c7a18e43338fe70e75417e02e80f71c26114421f80170b860fd420f905920bb088c803505b87123eca82ccc931162015282bc43f0b7e18f435d83f8a0ab1aec39d504d8bfe4132829ce0f20a313cc827c4531d154136101843f002e170c31e852f07f1412e8129042a09316d44495047883e00a402550458e9e1592821c07b2083040c06b503f8df20c2a81ec2c3207702a40568010a07339e40315037883e012a81ac7ef0faa018a819c59b0a7140c600d87d100a60192817c6bf092d40b6449860d8c1a146a308c4830c22183c815c51b10fe224a812cf8b11254086007804a9d07115c74150199ce601a27bdc7030c312736259840891e3128c20348ef9ef640a2475c7cf07cd230e0648050913b11ec1f9482f9fba012236bc89b11251a0e00d8e848853))) (q (q (ReplayFast.packedGroup 6 0xeec0ae82c1056a14867e485cf1cd50fae290853709220faa8ebce290276342a8eac44b08bd4716784845ea307460c22f4a27944e47128e6c4390862199c31a43eb8a4210c41f58667042e45923dbc7b7119d281e2ee8a06965b108420549c99de60f924e3c439086a1e2e36986d10cb50fae0d083c7079a0eec1e58439086a27241f5878b0cca088c0d084f909ee45c41cb819f138e47345968070a3a3006c01c51cfa39e47445ed87d10fd643128e8d1c919ed473e8e48df8965b13cc26f843923a22cb47e48fdd0b56473c0ff4b2da3922cb25e4c10500b12cb65e488451659474621c820303fd473627c8439239a3f242d591d103fd474e015840aa3a301c47ee91cf802606b4210804ea39b2da45b78b87040e47228e5c419238f006c8b349c7938e067a4e8cc1508322c3a4e3c289116601c21f5c1a11392274429084f909ee0f1c8b883cd0796067c27984df087210c421a879f0cbe1b4412091c703fe080c1f585ab1f92271c14291cb002e07041fa804503e9472e26d8411111a300459c884516e10fae0d089d1086a0f2c1dd879f0da214dc1f58e6b058547267dd80569d570f6c08a8eea8f630f6c3d843eb89b61a741f58eaa938f271c5c251c7887210d432f824113a21e7c3688537078e0f341e584a7091e12bc79d829308161a7400580290b8e07d40e049d1887210d43c3879b0cb527262908537034213e427b83c722e23d2456084b103420f1c1e684f909ee45c42908f490b9e14dc56084c7048214dc24785c70da63f2414284350812002c0148f170381271e1428b5317da30dc09d810113a2271c18d89c895072b0c541831b14e93bee5ed8e731df52b0632c86510f3d14860d08439086a14843c987830f2a196c8df84d6944f289c51585e51581289e2f385e1144d471650e8aa70bc62aaa8e1c00d001602ca8e0c5cf1f9146fe20084dca37b1b5427c84f3015e057481f82b1071e3f1c7e451bb8be2112441051b9803646de81c87c2a36b118c30b84110b5a0fda8d9c12d034946c608b9023235f3a3c28b51ad90c23bc483e51ab89c2111c41151a9894641128d1c3cd0192468a8d3c4b1081146963e38fc11d4e21841f2845d08f615c429b51a380d6069a29bc537086214f2871c0f921c5468607d820900b1467e05680a30095467627f81490acd466e77184daa33340a404b831b0a35465e385851aa087139482151958bfe07fa8c9c87f0a3546462cf83c7034d463e0a681a4a31b0f9443f8516a3173c0c23051898f96015a8c3c433230b0bf40ff51839e120f928c0c10700a940b61ed8483022e01543e187c70f9220847538e8d205945fe17e80f2a2fb1084027888f897e102231fc8ab037518de31b84330c7d1f9e0e985d48b1302fc2c487e7111d45ee04d8165017d45e637586ed087545de00581c2a2eb10f421d517387b610543d8517187023eca8b7c029081212e4025516d8dde3ecc1c490068d4b0d7478a43a98d4a1dbc1d486c68617037c185516b888e116c773854ca2d3218c22f51678896117c3ec8064a2cb17e431d51638dd21ce28b0c00b08153dbe2708f6ea2bf13cc22b843aa2bb115c7ae515ba266218c3df9094a2b3109c30b51578892117a8aac57308b5454e2cd811f0a66229421a8664a2a3083c21c84f909ee07ec0ff82391f65453e1c98762a25b1664896514d8a1218528a5c4390c71452608f84f90a693b5621c853487533b541d451478b1e41128a2c489092243228a1d1411e0644ca8a0c11100a944fe898845ca27b032c06182c2a08b115c822513ba0721eea89cc7af0f8d44de1e68278a26b40e442f47d98fb221a2899c58108b944c63e08868a25f1d3c2b4512d8e5214ca895c5c3043a0fe485e8638a253117c893cf0300a9449630b829d853a015a891cf0300ad4486227813700cd3bbe1ed8eeea23f003c027511d89fe056a88dc7d11de20f9288cc5f90cc1445e73c90f8a22b076413951138f8200e2878c4fd21e143ce27e84fb21e5444625384088a9f153c24c84089f0711547c1510f845a019a886c02908421b62885c4551eb93a162288e84a213120c83e887f19fd441e38185830a39441625185d5081d4406424884d0fba1f048808094a20714e429a86bb0dd61a82880c001006d43fe3da884d07cd1bd603d88b4871b1bd41c6875ca1fb104436c50fb882e00da87cc12d1f1d43de2ea8406a1eb04dc2bb8e00a1e716e42df86a0a1e3182421d50ef914e1f5a871c01b212a1ef43dd87eb1cf2438a876c48f083a0fca875c58d0a65435e2208638a11717c430b5069819a03141614f959f823c82709c5ff2061383e18182009c1b13cc7454d9b889a20826abc58d0a6933fe2bb90689927000404a4bdd82622f662758f42916b04c427580d6912f17c478e48778212423c84a446787b642321bec4a70585095667f88971c1a09546cd811100aa1f2474687fb0f86216473c846717b22f74210837c88cf09546cd8c930036225c706811100aa1f0c73c90df1c1e1f243fd87c70f7e119c70982551b36006c208909488cf09546cd8c930036225c706811100aa1f0c73c8e751aae139409780d91f2a018417688b486fb00a436c8e0f089e04dc2bb84e121be153c2a8806702e205cc28b802300420df41688467104e21dc24d4e1388a6128c36c800f04aa366c649801b21be383c27f88971c1a) (ReplayFast.packedGroup 6 0x2cb295ac251059e094a959c2051c0d4ac6102811b00b14abe225801b03c649ca8bfc4f922fd4a663929298a55b1ccc3504f4b89f204847a5407d80fa026c06b52ab803a00d2954c4a70ba60b0a953ce7923ed479622791e4a54b112c95052a39cf2217c950c41908bd4a7e2c08460a53b02ec1ce8174a537072c0fa52998e321a8294bd28108c54a5622392938af64a469408460a51f109c22f528d88a623c2945c4a31ed9230e03588c2a5130c0c0fc4133804204cc0315287a502117a89dd13b006d4a1600d845f10c2217c4318fc11cf21efc02a8063006e03dc09680b503414a0e00d9094a5033e54430527f85d23afa93ec00b037d49ee00987cca4f300a42055277a4da218293ac44b003644c2939c4192263117c8988038a4e308b474c8058a4df1f44936cfc120453d4e1e18f52a4d701fc0a280ee9eb7115c7ad526983d206ea933ce8f00b149960f7806b04f1498e11085ff230949862e085bb0d41497e110863d069206f292ed18b2045496e2b99259888e11820eac45f03aa118a92bc3c7078619d292ac449088e38ea8a5c4312295494e00a83f6a4a31c2c2f883eea49f0d5c39e4a33826e28ca926c44908c1492e17e81fca49349241c491e6a49322f4122524791ae1d22922c413238a47ba921c4e501fa035a920c1130aee13847e5523f821e016a91ec41507c90fc624783f08a9f138442c8e790aee437c09b80190a9d187e22084390c3e14ea3f4c0f70fd148ee37e8f92a4730b7c0fa523790963c6c30a50658a324194441523589fe12a40418478a467107436c52319dda0152917c72b0c6d48b608891afa35e0162915c4f3245311048965227859a1b1a912c07f244747840ad50e580564392910c2bd03e9487e46587c2a43b443469451698036112c01b87bf22d1486e65284191c55486608a81091b413db627984530ac909ae1358f6ca42f0414465513f8036112c89f803690cb219422e4f059e0a01524e8c01b08963e3c78889d0a42b03ec02a52138b1a3712908c923123e178c486520f882a1172906c00b03813b961708ee507a50fe621e83f8a417112c9025209825e035247fc8ff1226023c48d52079f822184902c41308bd480e225845ca3cb04ec7c751c1822a01521f8c43d07e1028605080849e57157c1c9876095833e9c51ec01707f10c66194832f063a297a060c0c10626275c18789da862703041898319146928ee10e91649467006c89d8038818701ec3f780da818327645198325147502b6091836680bb01745228a39061e28f202ec05d14760c6c51a405d862a0c9c519403d81861c9402e8439086a00f43c18795138e470432d403d815a030c39680c11e56149427a84f9034600f403840c189f213cc81f91e5158100f6060803d010a4022795c4f9087210d411d866b1e9222943304ac181460572061c0c308722b041e38f2b22e308540fd4ac1818613e427b91711e922b040568435240612cc2648406814b02940508010a40747f406180ad09ee13e429b917103163cac7a4405d80ba47c620e8fcc80bb1a34143843903fe1a74291805ca2a70f9c784845c93a3105401b405d850e3d2411d82b3015a01740648ea8836f112c032405d836e10e414381ff04063d241118285015a02d427c84f309be08548f8805d0f1e2c0420b8bf880bb454c901805d168230545bb810513a1480e8fc8b4f2403015c22391f4a3f3112c789c01b1e2601928a9cb0f15c62114573478f8826106457d40c38d9e1b6c05682e909f210e421a80c3099647e47e491fd23fe3f1c45286610f1e47f47e38439086214dc2e79152a3ff090412182c2a3fb048c8fdc72d0a6d47e636d869d08720a1c0ff80ad0192134425f8fcd0a463d24159823b1d520a1421a81c100161022291c2170b8d06de39491cc815b06dc27c84f7015a048c29285230d1a1a1436d84d722e23d241208f2b094e3cea8fbc85f08bd232e73a8e79089e232a8facfc110c2117a8b8c8a522e21e8a8f9c969120e023c4c751ef8b6a104c1f351ed8cce4592290c30b22e206920dbc439015a148c8f68521036e479e10b81fe93a32f6c84387d08a431b5436784d6836f47b47a4823b036e148403841b7887247b40ff8f4913a206dc8f381a5048247bc21890eca3df10d42e3869d0b4a3cec015840f239f02ac00849d1a3da3d2411d80ad024610e40ff82030a4a47bc121852123e6070400b81c7044603dc27c84f31f920ad40ae84f309f2016c3e18e79239e27448fa844f17b6228c57351f59682104c59c51cf89f213cc03881a5072e47d48e78b84a3eb22348e48bb4a3e708ec120843923e63f2415381f4a3e708ec12085ab1e2e2b028f8c013038147be768829305ba3caa290c01309ea13e421a802911663ce404280ab0a4147b621a843909f213dc0568123050e22947d982bb04863f242e78664a3d7173c20747ef8fde1f2402d51e98da61b4433251e789f213cc8f2903b02b946f67e48725092214da735c01b00c10fae2488fc8815b13cc27c83eb1cd614dc3968725207e46f48f2815d015a02a47a4823b0022135c3c991d9034d22264688888a3cb0e3c7a44e6b87d613e42798e6b23c705748f0c38f07163d22735c3eb1cd6069c05680a90022004c8efc07123bb083c79a43af849a07141d751db8896019a8ecc01300e139ae24883eb078e46f421a84f309f2)) (q (ReplayFast.packedGroup 6 0x30c456f8c0523aa3fc420c8b149713015407b80ff20222e2256fc44b082647dc56f8bcd18722eb41ed8a751862112c14182810f56006c58a806b240a21847e091c117e2166c97ac0c91ea530e653a8c311e4204243e38fc10fb6218497a8b151fe230148868c3924db104c977525f89e6164429a4a7594ea3014622c28304fa408c2419316987b3f448114a75988a29d4141827f04fa49b443080172046045c3e187c71cea1f6c8148097171211ec8268c3d04162fc48c2843307e610448ea501b8afe1182622d01b188944b637e861c988b2fd49878bf510c2112c20c8461162a44347f88c390ae630c256fc44b188a462c9868c3d14ea015c1238adf04f608145f892630bfe401c8f38b8907120bfc12281cb230230c4220873524be18ec93084f5091244b433a4c45a61a30f422585712622311461c93151862408c98ccfc117e94c5e08b8f8d9f1a1f1a98ac44109e6117c4308fc11de21fa483d8c048fd30f943f48054a6270f6c7754c45a62215c49868c3d0ae615e46188c4517ea1fac778931308f6123c1f28c04a6271ca4220828304fe44b429b84df09f203dc06d8b88a62315c49868c3d26224c4c61c85730af215ec6188c45175a11048fe912d17e2137c27c8205108a2e22989c411261a4c4c61e531188224c3461e931118724c4e98990ab18094c4e3da910d16294c462b98c31091e4c3a986cf591f8221848ea930d261f104c602530d88963d647e0886108c215c48ea84110f8e1f6c9868c3124b630e4141827d022e024c04b80b508f64baa986c4111f991ed622583db05060a0400d841508be1ed44345309882a117a97ac28304fa4b1605d809294eb29d41078bcc94eb080c53a8b15003646241018833042a085c5f88c3d258a4bd461883db23e2301253aca75042a2fc2962c27f04fa046c385833c94eb080c96280292612301400a841f009e107c00a8029048e09f410b81ad035619c41fa83f714de29d421785e1081212c453b52c5850609f405a811525894c2660f820300ae1f1c753821723de30f28d6c27f04fa043c8d652f585060a0489c8f58a35b0e7419b4e9b850609f474d5133a35a44ca875c4f321d5442627c81210a753ba608691089d0f047474348919dd2012c448804c9dd3009c0128e7d9cee22f40284e2182923882711c21105ee08e40fc4e2189fe04740774e1b8bfe0bdc0fe4e158aee382e27091b09107220c700cf632045376647c8e14993b004c73e4bf39dd209a247ccdd91f8221845f988f9193a104c7058ff1221a386c92d8e209bb32fcc47c8c9d0826382c7f890231c353696834804e9a134a7c78192b897e734245f98bf590c247525f9d26d1c363bc47e092f51b4a4c246ec8bf31c1610f447c8c9d083e380402b4bf391f232740098bf517e601541f38f5900ae03dc2d68e230406110480385ff03fe06fc31e916d071207c40f484f9261749ac16153099de23f049848e0b07ce015c10185ad11f23f8464e530991f232749368ff11c354c1e0148846a60b042486952f59f2a218497a8462a5ff4a9c03152f591f232742bd910d1c41357e229843a91f323e470584171abd4bce11188a29abf357c70a508d9cf647927f2c01b1fc9357e47c8e0b25e6218477883e725fe23e470592f310c23bc491e847b1f82015407b92f51b4a0f6c07f908d1abe386c27c859b088214d2981c51f087545562239154a1af17fc86b53018212432a97ac8f91c16095420a92f510ed4bfe2da8e22a5fb006c86f451989c2146297dc7b9118e1c4297cc41725ef08244465035882e078c81a8e94a5eb006c68446f581f21bd24dbc091136d438607c90e09c2710644c348f99c26388c12a88f91bb24bd47ac4e258b5a422a47cc2551c26388c97b805523ba38943378419089217c48ab885f083a3f3447c8e1b0e7a20842868aaca5ef095497ac41925e923c622984a311e23b842b452f59f822184979d1d51a1144561119114a5e313e408f900aa5df15ec23152ed89c2146a709d07b1c360954709844508a638842b992ed20f649dc70d48658a2e111c74688649c27095483d8e1b1c261074978800b20463f0443092eea5e310fc5fa8bf307e611ec85e843b09be46c2709c43f17ea2fcc2b98e21083a48cc0058e12a5df09549198e21088e4bb620c845ca1db113c2a7504d887e41327f7c0151fdd40fe21e90ec81d303a481f52eb89461352913c44b2265444e2278062a06b444c4264e71a06a410a6cdc4e11b3538061048e711c4521be09b8e008cc7027c913886f0939197633184370cb94ba608b811519294b9e2528566a5cb0fb42e38441092d4b8e3b0875f070e0d9a7e2c6e50e213ee67dc8fc4907f0b4c35183150dca0eac41f870ea5c31a9c14652df81fe335296ec0ff1ad94b6e3bc92d98d4e489a96bc3910ec14b563b586e10e914b4e22591b9a3720152820c7d917b51fbe27287ef20814b462d6847b07d14b3e39685388dcf1b9c3a4508f8036423c01c4a3b8cd228ea966c5ad21954b2696480d6804300840118802813b0b74149407d813a01f2965c33d106320c43e4407d813601f4964c42500c54b1e336872b0c754b160498e699cd2016a961c7350c753a6e74d8092904b3a9c4124e9784ae3a5c02c52c183a6091295fc6b30dbd4af61aa83d4a57716540d252b98222016295bc013051e07c40dd4b2d8052) (q (ReplayFast.packedGroup 6 0x2e3602f8b46970316b437e863691233c0c94f46a780d622421d7c20b24a10b3e16783ae87530b4c1d446638d4e198a5bdcedb25c51fbe08387ee907f1dd441f4a33889e28ca18cd22502a90c4e18c831296d700a48be484589d62112061c0ff01852d96210916e96af0f0c8304b0788a64412308c42b0c21168e1058bc8807b167401e428187be168a0d4c28103511ffe14087fe8f5b0a043d6446b87ba11aa578c2191c350b3616692e08dcf0dcc96a437986f21b9a575c21523092b962ce91fc95bb0d248b64adb89f6437247bc14911ed2b4e0819028959f3f541f34a758bfe479a352c6bd0d491eee53a8b568f5f10dc31d43379e12475209fc0f71f25017e02f8c450bfe086409f87af0f76110439a863d0b5a0f6c14182810b8216ec569844104f62b3c57f8fc91ef20cda3ddc3db05060a045df87bb160d1ebe09f805f043217fc1ed828305021ebc22087350c7a18ec2d6866914ea3de457f8ad38036105c87f413f80be08642ff827b027e2b4c22087350c7618f40148adb0026401c8f388b30b8216ec17f82f7048a0afc93492611f920d1c238853a95b711042ff827b08aa3ffc27a84f7200e498432886d5081d2b4e09f805f043217fc622827b15ba00a4009900723ce22cc95b82f715a629d412281e9037e303456bc5ad1ef12b4e2ff91e705fe401c10c845523fe02ac04091eb24c20ce63508291038504fe02f82190bfe0ce422087350c7618f433686690b5a29d45698adb027e3de45cb8c2500d60f0c0918f0b06d6304c97188ab0e8a2b564d589810eea26b2569c12105fa492c13083668f6b104c33ecad508bd0ce602f82190bfe311413d8add005246145bd813f173e01ac80388f3046e08e473b429588824b0a09fc28304fe03ec33e405f86720a542208aeb027e017c1ed82830502401c11187b5040a015c3e18fc10f56218400d8ae509f2429c53a8c3115fd1ed65b28af109f2006c74584450f691eee00d841703c61eac3dd80388673085c14a8aeb027e017c13d8339040a015c7e0886115a6482c5ba4ad3a00e17fc8f38389088213e456990a720bd0ce645990070bfe110413d8b6515ae13e419c807f214e07a49244b618822455a586c29303790a56575813f00be31141ed828305022efc10280570f863f043d5886100362c1c14a841123aa3032575d00723ba088c53a8aeb08a204fc1ed87b500362bfc57ac70d18611ebe62283db05060a04583801b0f5e1f4c61c4aeb8426017c0f7801304f647740df8a750b5a2b4c56dcf7916e92b5678483e695a7004c19c88f9855e430a3dac28305021ebc3e980648e1b2184340cfc123810ce600985ff1166479c04181bf0612498219bd0a714e904fe6228be100be2dac27c84410bfe04fc8538a7504aa104c8ab8861042e3bc485b90b2827f31145f0805f16d613e42208213214e29d412a841322ae218477883e70b5a3f843da8af480bf03fc19b8c4507b60a0c13f8b8900aa006c3e18fc11cea232c43080d500be1a046158be50882304c19c813f0ae2118219cc47b177104fe02a87c31196311461583db1712006c586828304fe39d406d84df01aa04b43e5883304fa14cc37e833d06723a6c1028397016a04fc5e14681988a41448868b068cfb04bc29ec0551dda035219bc3db050609fc07f8b8900aa006c3e18e75119603540978aeb221a2e8a14acadb052a0cdc29e8109022a2e3229ec29500520a0c13e80550f8e1f6c6e88092866f311419b8b9f221a3c846158fc10af621842099202866f0cdc07b812100aa2d847e0910d10c249b45c043378e6a112c19b8f210826469219bc7350882112c13d8ad516c213e4884853908f612442448571219211844308fc11de2015c1f4829b840616b431e429595b600a48678029005e311413d910d052a498c5698b7b0882166c39a81230a7a14e42488435087208647e4840b0b4a18f214ac15f0c16311414d829505061a0433e827f04fa1c3447c8be1066e2efa47cc4410b3623e43f0c4f9023e14e2386c29b052a0a0c340867d04fe09f45b28b6b066f470408a82050f961f1c41987db066e0cf4049839f017e1c3443c87e091f309fc13e86fd11f22d945b591c1022a081496548f98e52166c22084f9023e429c29a8a751db611ec5dc811517ca23e42bc87450cea2ae28fbc1471e95433e03590ce9f1b047c27c847b0b3614d25dcc28304fa3e3402a4adba3ee2ee46228c0d15b641446094adb95b62dd48628e7d81fe48c256dcc45181a2b6c13d84f9200e088c11b823924761f447e080551e4203dc5cb926b00d639f291dc44f15b609ec033812d026e3d2c5cb825500d6047c7e781151222003411c8890a3ef31146068441050609fc13e930d088a10d42298455182629d48fb822d0fa2019c5ed812d026e2dd45cb811f1e9609548e08115040a1f2c3e388330fb60cf491d8096a61b31146068e0d1d16304c27c905d23ee2dd43e88bdaa3ef3f043f591c1218a09549318b74a35b0e0c12251398e6a4422808c44b24893de620983e71e12455a773c4410e6a3a862ff863a987341d48ee8a749863104c8ab4c1f90b21542602cee70aa12eb60838bac97e308148d64bcd8476492a5d6c28304fe3de25c4c283050244e402a4b159d42196a53aca75183d2b7e2d28e6c94eb29d46188c39175a2b7c6028b1510c23f045c44b1594ea) (ReplayFast.packedGroup 6 0x212c78d884307b64e6c8ee8cb10be21144410861509ca14242868c63023a27fa7edc88d0406082c12a859f0b6a0f9c42588a7079a4e6c655872d23ba1e940568cb10e8641c42288fdb09e6088c9bd539b8b6a0f9c42687c1108639e400d803721a600e405a80f703b206849cd8270a77f17c48ee8cb0a77b167c39680ad0f521e9436e90712777439436c53b9a29a4ee4233914d277222341058203079a434c12a8d1701ee1cb41b382fd2739028e05181a299af17bc2f88d0715d6335a80bc5f1202d4ee620b8c4ea29b40448a653b784463bea9cfc327129945ce279937aa29b453420983cd23ba45cc101820b23de21347538f6310c601548ab939ea29b104c8ee91ef1d4e218c23393b4968f17c45a3914d23754ed68ab8d24a2e716d420991732596315a9d9cc21184608dc73b53b18b2e16746588cad268a32aa9d7c14911e14eb681480f4a75705249ae53a988f6460a9d3ce77105d4e9610d8278875f046c1d753a3841e49929d0c12d1ff540e60969038a73f341c39680ad05fa03fc66b539d81fe33429cdc12d044639aa9ccc12d03414e5e7e08ef10fd14e562998edd89223b729c9c1111f694e4607d813125853ed63818fb4a71f1b243658644a71b13e40908538a717120c65c538988924182373c5d90dce191a28cc5770a314e1e2198aeaa70b07649c1c28b03794e062cf87a4a6ff047c9245197890613848cb537d8be23a4a9bdc215024607ec2198538a6f3045c38183eea6b7048c9ad9372a4630d5c0d04087810e00da44fd08b113e3d8c7ac51c381f648c43a4512f8b2644ba274c5f709d22082502c5e31409222627c80f48e9303ec45a44a5894a470a2a0c5f100ae1f2c3e18fc1114e46ec43086450a8211822c3c7491112161a9bbc28f05d53a6674c8f58a6b311249ac537588ce37ca9b9c1230a6d4dc630481faa6df0b5c161536d821231ea9b5d28122ad4da62c28462a6cf0a1c7a45207a40e015a825c4e520951fb63f68096a6cb113458e53638b2213cc44253619e36422a9afc8431d294d7657582fd023a10e4078535b9db206829acc5f10c914d5e14986871fa94d5689e8f6aa6a7139424181030a2d3dae2cf8f6aa6a31b543688568a693081c9a4534f8afe118a9a6c38307a14d2e36784daa6931c2c30e53478be23bba9a2c5f11b354d0e1cf8dbaa6831bf429b533f85fe1a8299ec2ed01b5440605d907d09060434880533b870e1d8299cc8611e3d4cde2e9840ea66b111c922449f893e4112999c4df0ad54cc63b38a9aa65f1c94299532d90c6455a995c57318f14ca6251840ea64f081c38593258be21862991c7550df5021e04387aaa6431124922531f8172200298ec215051e070a98dcef124794c5e78d861ca62b16d44d0531180fe0042987c28503812a9e0d68aa6a61b16046f852e38b6a1872970c2850d1a1a742e381c0a5ab07c40f482c29f57081c7d552cb8be22b3a961c3a50afa05ca8fdc1210b3247ea936c28f037549a603f80f4a4b30bf4928c21503f133fe086848319fd492627c80f0a47716641f5522585fa0d9a8fec5c70d8206ea8f5c3a504ad479e1f585350e663f221f5c53907d614da8d2c10f02e546161d08172a2fb03fc08481171a7945be0dc8010a2db00340df5105850a070a87fc3c306d5437621884390c75433e22086370c3e18f285dc117022a367285bc4832319361e6c085791b0d42b627284e118cd3e2e83e8f8b2085425e22484471cb133062b9857f1981422610f87350c6d2fce5f9907ca0c3448c22f4f8d98fe15fc63b4f0b8bfe42b2780c55f0ac6135a6e6cdcd0af2371a6e4c5730afe3722734c6d3081d311610f82949773110485d4b4d888218d421c85328f5f10bc3d74b478892116a594cc630dea32b2591c447163b13ac41047b5882e32b229ec0bb212a0004049428383da30e213ec4e509c235ba13bc289050e03ca09fc57b0b0a396a02fc217027e017c594853d165e081413b828304fe015c3e18e75188a2d1c220827d163a041406d84eb20a22d3213ecc45168e2ca4102827c8a7b017c59f805f04ee31145a387350882048c7858b4d088e17fc31e85ad0f6909de09f805f16522c8c13b8b2f188a2d1c59f844100be0a0c13f873517722c7407d853d00aa04c43e187c71f822d3473a8ea710c213cc06d84250bfe18f42d6846107d215c47804bb9a21211ec5dc427d850609f47c681151cd2025a82fc1f10091416e3608f14a053140c84b4ff38e3a3f560ff905b03f53e4e0e18add0c793c262bd92589ddb0f9474dcf0908c52ee60848bb897e310c4570c4390c7920c6430925a8f7715ec223918a84ef08145f8883100ad04fe02f813f165e09dc33487bb15ea2cfa13bc05f167e017c09f8b2f04ee2b8420a8e9b0b5a04548654e9b80be311486b8b469c37462c02a4dd189421a8229ec28304fe03ec29e4c39851e06f2615c42f086e18f2612c4890a75303636a80af05852f861b180df06d52f26220873502463c2a5dfc0ff01a92e8e2268ff284ef017c13b86690f762cfc5c6cf7915a316b47f0427780be2cfc02f8b8d027e2cbc220841304ee1eec7bc85ad211109de02f8ad104f641b413b85ad1646043c865413f971a110402f8735174619a43dd8b3f1862104c7bc88610b5a3f04778863d00aa0f9421c813e97473b9c5c6cc4517192e7e1f38f0922a9))))) (q (q (q (ReplayFast.packedGroup 6 0x388c95b81bb050a0a442e386910d36169c4178fdd00222bac05053c781a64c0693d85ad26014f1611f82c2a6334c6402a53c3a44e4dbe7819140a2ff04848bf4b27911a082c10190d301ee16d40348cdd164e119c07f91dd046e08e46718cc919d20bf427c93af01e61bf403f836726de0da29e0c2fd03f14dbe142936ea77308ec7a440d380d24ee4069930518e9034e74a884d1ec64ee4869888d1e42082c12a8e95108601a41ed91dd1b7217c46708e790036114441088a300c6088c06992591a7514f608480bb0a794ee69dc80690b6a4c148ee8f7918f94efe2c99044a77b015c7e088610f8639e42258acf1f1e05949015385821202ec79090cb0f8e16b43df87db0a7b00ec9c2853ca7734ee4982806923ba3f8c2f78433087216d474a90d31ef2212c75380f71e36218c30a84630dfa144c2b885391b814ee60348223238e4c148ee932119d14ed610d812122da1d020b0c44b10c2217c4318fc11cf21efc02a8f8f02c243529d8c7431f6e1dbc3b8899aa74b105c659536184de0f343375331816a3daa971c28704013f462f786149e6b1c14992428384360a0a756c3c31d59116e2bc845a9ddf3f441344cd782923fea528c29d25c52266227882090b71c0c9924069a3ba01a2284c21b04e103561088f3480d3335c20893a500d23f7c20b8cb080d34e9466b841100d24cc47ef8cb319ae4e94034860b0cde4cc42f880d508223bbc2da937d0786086c9b08a511132142413a885b15be088c5d1928d0f693bbe2f882551dde32ca9d2c41319ad4c5e98b87caa6c301ac02b8cb126c21f2a998c41719ad03568ee820b19ae104c12a83c3082e16d410180690c1619bc93293bf189e32c42288b01160a10441ed8c3d1956035499887b50c0e10b45758c62a7373a3428d40d5960a2c0465884512756318c2cd81231c460f0c07f807b00aa1f0c73c8e7501aa088c11b8067227a4e6206ac1fb03f210dc06a442d89d610b4862533f80521032999c22324b14cc62cd812307864aa487f935b06ce1b0c244933ea5531c843998fc90d4212242508ff908f2003c204528f869207fa66bccd7111949ee0f7927aa2e71bf49ad4cd799ae45cc10593b0a2e701a466b8e2323ba0f0c101860b0cde49949d2860b0cde16d41f38ea710c647544258f1b266245cc9d7928f25514cc6305866f0b6a0f9c753886323aa212c78d83c326624ebc947939b19654cc62da83e71d4e218c8ea939b19614a3e1e186fd21fe4cc41b34d338b3603240358f5299af082c66b82550416335c2da91dd1ef2341a66bc0690b6a0f9c753886319ae477468f91571a65335e94785b507ce210c73a884b1e36082c10180690c16335c9d293b481ab0bb417f80d501b61d740969332a76b1bf48ee83c321fe0d9c45582fd0cde4e744fa87751411335e8ee8615085617bc66b8fd301fe4cf603d933ca51f01a410185b507ce212c78d8ea710c60f0c30591dd1c464a3c33786fd0e064ed409180ad21fe4cc617f88ab0eba3abc3ba9330a767079c11b826ea76316d41f38ea710c6475412a53af8be21852947d28f0c294e9e08a8254a74b03dc869513b803644ea32ec6d10cb94e6e2cd939aa74716b423d916d037a4d6c1a480f2a6b7166c9b952f58b364d6a965c57124054aa62338e48a2e7119c723514d850a0a1c1b05013889647543ec80669fa7083c0ff4f7d8be23bbe382811507dd2d6e2d68f3c968f045402d4acf80ae3f0c86a4825844609ba284c3c3274901a60348fd30a110c1636786d10f4d01a6412866b0a1201ac1e6860b07c2004c0f78b4700d2080c105826f159e09541828239046e3cf40dd82850d8239dc34885c6860b01ac0f783cd04de004c479927d03764adc14286c10b3e171c1828691071e3f72567c20306e347544308ef115a20f9a034c06b169616d41f38acf1086213421385ef0be239e47b1805b041e07ec11c80f704464ecc4798371003204b40344b4b889641825a3c50903de004c412806b079a3bbc101820b04de2d1c5a08b451efa09525a3c50900d607bc1e6826f0b6a004c33583db23de212c4218ea71e36218c809914d16962d1c5ac8b5b1ef94536035859d25e9404e0358b35166208e411b8e7720252d2e0f7801300d62d245a58d011efb08e411b92b7274d3bbe412866b1dde4d1c68e4eef8cd6142403583cd23de16d4777884d1d4e4b2c21385ef1ec6218c5ac8b5b00b6116c10781fb047203dc2b882371cee069a412c509079a4e8a284d3b9229a0f6c284866b22e610442cf93b116022c149df8cb10b6a11447be820b04aa209465588931096210c45388211b3613943da93af18c520961ed8ae50e5a11ec95483e909be20929d8c41722e719ac1ed85b507ce212c4218f1b22e62c0458293bf276232c4567861508a2082c37e882104aa137c9548cab1b36139465693ab18c54aa6711937b04c608dc89e8f52a2e716d41f3884d0f823d8c4218e7910963c6c00d8057006e434c10580b501ee0954233801b0cd60f342cf81a1034e04b41318063084e114422786151c8e393437e91728a1345342da8509082e4aa461e8caaa553105c2088b0516020f349548203041609548ee8e2327794aa620b91dd196217c47be4fdb88aa1ea43d286dd0ea2143687284092552102a051c0a3034d14268a693b9079a3f6c4468203041609542cf85b507ce) (ReplayFast.packedGroup 6 0x2ecc143828512da258c4bc85850b0215ec5e88bc10e5a25fc37286ad0e22233446388bb11a24b641bc897d13021e144bd4525971601cc1438285021e24149fa896d12c625e418b831b0b0a16042bd805912fe2f445e08bc50f961ca429885251e362f2c992915d179d4fd65c5810f00e64fd42bd8167178a2cac969910d15e54fd6143828512e20c3c4b3492d82a624b2482c287050a2454489830f122d033e0398b8b054e0ad457980cf017624129f2c0291e714f8e27c8276916b03ec45a53e18826328a9dac00523754e8e20a80d2a6cb016c3e58f1b26f922d673a9365000e22d29c6c20b1e6916a62d485d4a70b39242bb8e4ea6db104c069536b88324daa98ccfc110c24a82980c41701a523ce25088f2a5eb16b48a952ad8dde1cea479c08311e5492e82983f2a3f319b48fc4b4d8cda16643948441169a451431a453d888214f290ec861241d480621f8f0aa3f31ca431b511b8b02497286ac21127813cae4d38f2b1269433e108924aa18343249e24eeb802a3ce2756c58508c138864309156983700542118c1a98bf10dc21790c0983741a40254bbf80261a42568c42b0aa12aa607f8d5893c30dac5f0812693bb045c9f1481f8e6a110440f49db9f823bc402a83e707ca03dc867481fa212130429e47ff824e243a2eec07b177d14f639a938c86e309cc13783c50cdd0cf639092ac827f160409f422f8b06390a0e4d18b00ad06a65558aa90bba2872050c11501fe317a004c0090352022605080890012034c11780d300ae1f1c3df81c9169632bc9418db68393034c02b81c9022a27243e18e751cf21f2c419847b169632bc00d8acf0b36023c1b88d71023e13e429b85350dfa10cc19e82ed1fa50dc64228ef527f2392a0e4cb4b04a906a602b87c71d4e2c9c1f340a181a6002468d93f500ad02260d480890142086c069837115a1028605080898012034c0e489c9035214f40448b4b195d14f69b6808d159d07260d4800901a60724117cbf3169639120e4c0d31392086c02b87c71d4e0f9c2d6828308f60f0c0918ae50b364d6c75f822f0392276c4ee89e10ef23312117c12301a6086c4e480ff011a2b3c3ff41a981a608bc29e81a919cd14f611780a184360f8403580a0845f086c00480d318aa08bc67380570f8e1efc3ed8ea707ce16b429e422f81a6002468d80570f8639d45f98d230b36418490084251a5213cc7fd812d02923d3466a41e584724a22004c009045e207c60d81e495a32b448654c1b81a6080c1b8c10906e236da479c48908f1207e004820300d6207c86585ad019223ca40fc22f001203dc08a881f04aa002411780f7022a207c23380d31c8a34cc004481f88ce01ac10180d3002607bc348881f1c322fbc85f4b89a0b606ea40fc1ef00d60f0c7568223202604b4064819c845f002406993e52602339a0f2cb27219506a668d80879e423f0443092ef243900260699385010e00240d4808980aa3f0443080d30036475443b8db680134e1404380d3001204246db400981a64e14043800926d9021e0698089010e06a698c8cae810f022402a8fc110c21f1c3df87c31cf2432c2d883db1dd6034c00d908f21aa2e240f281dd23aa021c05b8c1b23ba06a4728881f08a208bc45141c980aa3f0443091d501a6119c72283db1dd6034c02a87c31cf2423c0ec8fc110c21f1c3df90cb003647542d681bd21aa02d473a847b024607246b88ef5025a4bd2044c20301a603dc04493e1022a03fc64c87ff98d232bc0698b11162647dc27c926b25120cdc27c83e727460f92044c089274e034c004c247022a0cdc1ed80088113034c04487ff08ce39123ffc0f704060f0c8a680d301fe35c460e8f868393006c27c926b23ee0f0c8a68c1d0b364a240de916d276a3884079812d1c960d24227937300c611ec88d408987860c3407b80d307b6091c3e0800987ce0f942d8801b011202348fc90d50f7a00240e4820d0ffe20129c2c20301a631549f2938519cd4f9606993e527ed4fe609688a0a7cb034c2338d2316aa2d4c101811501fe34149f28cd4a51307b40f382c2a48708e494448c9825e232492153f780aa3f048ee88611a5e30c468d53f59f8247744308c311a5d4fce1a180f491e707bc93e88f2a19f16b423d90cea7e3020c07953ef8022074416153ed85fa0d829f5c109022a31c29f4c22303b24f629f3c12f00cd4f961e18f86a7c7045470c53e188ce32da9e3c12d1e951f0600d8843109a3a9c73c87c110c64f1a9efc08d07c93e1e27c812305fa02b407987210e66020c7c381fea7bb041c46553db8052108402786df09b93f9e7f38fd4a7b309c40cd82729983330465a857919754f5e109863aa7ab046c93393d38e0e3dba975c59525d54f460988cd08a7710e429d53cf889234aa9e6c7070a394f2e227913aa79308e45784e9b9d360f9a0b4c5851975058e0b1816922754f1e86a844b2406018c05a857127314f1639a84410c7944568e8911511454bce22792f304e14cb611181d904e14c1673c88a29b471cd48674b278b5a49ea069c88d01a6082c12a930501a601a48f791dd1d4e4cb46d1484b870e198211ec23d278920be084805a81a7034c4464691850a06ea069d3c70406434c06981ef002616d41f38ea710c6212c78d80690c160f8493d81bb0522171c2d381fb15d62c9c8ea80ff1a7502860f7801324f6)) (q (ReplayFast.packedGroup 6 0x1074218889d0f0903b64b680170512004400c804108960a1c07693e3025a30b44b7d26f00c51c3e15982a70e1e298410e81f492c725bc4b2830f12ed010600b897116a6258c57190ab14c20104775496388322cac144896303c6033c84f4a61850a170c0e048c785660a9c14288c692e31b945a9488984464d9a417c5e51695204614382850e6a048c1b447858ae6382a0b5c24705660a9c1428203002e231a049c96d012620445928b53041205ac4308fc100b2468407b8785163d05ae0b58811164a3c245a7888908c63c7c41784f316912226886841915c520be2b8858523522d720b5c09312da20445a98209164a05ac111828916b24b8c2248433087220bc3e58fc11e362184992929f08be118437e8b490ae214cc2478b39082a22cc571482f812625b44088b53041220bc592481182d6088c4b68093050e08b43eb82091e924b8c5d785ef086610e402b844b05121f2c7e08f1b10c218648ea929f08c21bf461985710a66123c603841511662c5a3ebc2871e9230fa0b5c96d0126091c3e282030fae2ea40b58b528faf024c12387c5040601cc4b682b305621f5c592844b1696448c2308811048a19c44b048118fae20445d08573174a443420c8aec902318143eb8b250126091c3e2820305620ad44088ba502b622244228b6290231154279917508262e4a3ebc093048e1f14101816b0fae091c3e28fab042a2cc23ebcf95102105ae225816b00ae019c3e58fc110262184129816708c105ae3e887d71cf23f04409885f00b2094c0b5846092db0a1c53a49679f7601624b1c203120924be2c09133090610948c6492d843224161439194918f07d40dd47c585660ac414381f903fe1814122461b864e0c5453040d78856146a049c0930c361f1434c80d685df104c00440d781ae2d4c463844905dd231e57180e109dd20d62c0924c89df106483042ef90322d62070d3a316720a141018819002e06ec5ac8f3903b2112400c927281af038446380d71e41038607080fb00b2035c225812f0f8639e4031801900263ce206bc0e1025e03ec3e18e75089639e4031800101ae137c00c8fc110c2232c96982b1056a03440a9806f161e43f4225845d001224bc20e84ee81c3112c41d80e1170a2b9c9d18b71083a3f3488d8b7c81c320ec225869d05660ac415a878501ee3c843e18fc11cf22184496890512c60bbc00c896702b6038441a8b0909461b64583858d208a10449b48b1892cf222494f8b0885df0a1c14482ee92c710649de492d9622006c96990df025a21ca482c2030896082c4968121120a446c584490588960a1c482492d850e2bdc482c8a3119b088c0fc48c784061492444c2870512222243cc20f03f121ce1438289170a3d9461b486d89e616347fd483b80264f9241ac44b253d20a642f924c90330a1c9dc47c58dca024a3c2c2b1056a0a1c14480ed223a09da388c21d0a491c3e14285c303850bbe86f806305de2c3a30dc0930d32186a372c2870d57084c8ca4699841e149230dcaed08322bb459280930c362e4c34c81d924e91a6600b869104062d2a30dc2890c3610544598aec8c370a1c53a80088a4b07bc5df44ef8d3a0acc2b885851812128c8228b0689db1104853448791ae21cc24d437988323c121b2c4191611024e5c58093178a111c79087c31f8239d443086f525de2d9c2088bc517160ac415a828705122cac0ad80f5086a13e42a78bc085e73c8478192ee812744345958b8b15e6024c2b880bb083244fa177c12d1ec909ee0148eea819f0064008409397160ac415382b5050a01cc06783cf04f616045e081091e421f1c3ed82ef122604845b3807b0126059449642ef97160ac415380cf079e01cc13d8581178215ec5e284f31e421f0c73a8109050e0bbc48a812116ce4e842ee42ef971601cc067827b0b022f0415882a707ae0f3c3968765061a0bbc45b88c725b20bcc4d4879b13490bbe5c582b1054e033c1e7807304f60f5c2c08bc10e5a15ec3b2830d105223441bc82ef119a0bcc4d68eff13490bce3568fc485df1d9440c88bb25b21cb4179830d05dd0bce4d6878713510bbe37286ad05e20a5c146427b85620a9c1eb8765079e0c341cb8b8b050e0a144b8896704f6267437286ad06ca03dc1aa82ef0c161c3c46688c7117620a446884871e42049c3e480d10ff60bcc1bb8172890f0d941428967050e25c43b2812116ce01ec8e18379133e1e1c96c899a86cb247408880fb17824f8c5b342ef850e26640ff86050ce109ee39683591782044448e40cf971601cc14382850a4a2ecc388827b17821604088897112ce24741b68487133a0d7c06784ed10da20dc414836505dd13b634c868d050e1d9439b862103fd033e5c5827b178216040398111123a14945d98711090e26741af82850386004c0674487850a259c143897106da2e2c5e08111123a1a3415384ed090e21b2276c6e5106e20a4179836581a2049a13dcb8b00e614943888bb3050e0a14283827b12e2259c1b286e50d5a13b43e2886c89db1a3415384878eca1dd4771899a86cb267439687350cee266213dc50717662b6413d8287050a16142bd816702da05ac5e88bc50e5a13cc1b283630242080c5b380591e9e01ec3e587c30f8e10ac27684ef1e3639d43ed85dd012a024c436847b0d5e20ec41c9229106a215443c8bcb090e16cc355861a8e23) (q (ReplayFast.packedGroup 6 0x340e2b98bef888e49725f6c0891c32340c01c8e0717de2fb481187c31cf210742ca9233251a0064682844b00c604b47fd8b85886213f41f98b8507e9340e01c8e07001648ca044c03923e2381a01ccd031932105404480389bab443409e4d9f825a03ba681cd0310c23f0402a89dd1a0621847e0801300ae3bc420983e70b5a080c0e181bf05b20f9423d805524320a4c06484210b361adc26e4d03a41634125f5c44b003644d490740399bae095468284152416006c430885f10c63f0473c87bf036e00e4124805697cf113c73c8821000a437a325c3cb20b116e60838451025e192c3e19140853b46bc3e58fc108f63c6c43091b4838b0f349c0413da1ea385c09e8e1d20fe38140e2842317d62f9c00a843f07ea16e41f9905304aa340c225829d1c3e49742b8857f1bb200a422a86670e2e1d2c598879e827b41fc70281c50846071487a8e1704aa340c225910f1f82218494f8d9f019241fc702904700d63754104829d1c3e115401484610afe37642b887cb0f66204c00a8beb17ce102c204804f0b92174c2e784a1094e076479d825104463d2409e849320a62cc475b86ef0f4504f61fb84dd0b5a04f2887d0f52046385a87ac1c520fe3fc4702507f9a060954209907f038a095420991d510c23bc400983e70b5a0a7470f844b248a38742fc8b4b04062fac5f389db0e3a401c7ea81c304862c7a83fc4671c2d356e035907e853b356c0e2829d200a37526adc2550892367c94382551ab6104c7024d5b9b3e095422481c51fe2446c70b429d838a356c7029081038a356c702841f0052387410490f50e4e0a7484585ad206d43d670e820921ea16b414e908aa1eb07140ec8d5b1c0a3874104841f07e2385c08b92711a0540de7bf9253139b10bc4e64d5b84aa11246ad92451c39356e12a8247089219040e28beb17ce004c20992051ef2418443085ad04063f042ff900714ea42cc0e183891c2e2c7c8c08d5aa043112c209913291932184464885e838b07146814c97883a42aa5f4c5cf0b552f967e09338903719b439490dd1765071664b903704aa112c0e28d5b23ea431a0e2cc97206e4084037815f04aa112c5f28be901a2117c00d885f10c639e43df88a300c600e401b837b05aa071405b881a80a7080c02950d19f82218495250a3882a119a833d18120633f044308c30a043325c810903704aa340c225801b254e428a810c2552042375464b90311c3e112481b915710be218c73c87bf2712080c68192752396058488a81d904464d846cf503788320952818d02123ba3752810c255192e4abc6814fdd8906147258ac65b162a3ef27e8c3a51bb13f1621b86349f77122c1f94f9d8822119a7bdc0e91e913d96228910e979b08445e64f1f802a40da781c00d20413b3e10a81fe9d83120c08b91ae9d23045c74882689abf35246ef813b19dd355e104884498833abc6208c3f8ede30fa620c767153130fe3ba8acc986f1da45484a938ece1db45494c3384b20b7c9a643a986e60ea2616d06707d130267868e9e84d70e041354c07821a43d2601c13722752f5601685a8979f04dc0768bcb9f2a1f425e2c5ad2789195e32b81d30b512f0673e8f4c977f04247678f2097671ca48684baf8232465a5d2c3a102e92e8610581151e392e4e2cf8f3b1fb52e2e279848f1aad16962d2840a970b16948294b67801640c25b1c4ff1abd23263f58e7911912d760a48fce96b348cc005903e91b3165c46c49ef8e5647b24f3c20925721f2c3e48f1b1d1a3dec215939286271e6c77140c181820c4c4f789e50622279a4f7c323062e27ba5a9c76712fd2d269d8899e8b5717ec2d54b31898e469a2adc43d22bd155e2ad855708752c962e18017037d2c7e00981bf05b24b547ee93109633110439491ec96230414102805a95ef11d405580848a4b166496740ed8036444a070c0cf0126010403480e115ee14943e88fc100ae015410580f701da2f52292caf701260104034852515f6112c58888a295ef010414380170a4a106481f8b0916322bdc44085ef1fa52c660208093050e0a141e1821b06c6070c37e85ad20461f2c78d8fd11fa51a6623d856c8a4b10447ef809281c3033c208809308323f7c57140cf808220640678b590d322b8c0709388819f475442f8e790896024c0208069019e083c58385250446228c57d40cf819e2c461118b07850e21e2067c01723aa217c73c844b0512033c0324aed8896228a56cc73526e52046110881094c310548ab87d90d0525c608f93e2913b015c7e0886124151e162fc844122bd01064b6804118060bbc0208c0316a6112c3eb920681db0a1c14283c304360d82020c96d002e01049f28b10808325b48f88c2d008203b45e58785089621ce00d926f00c91f5e10187c48f0b088c11687d681db005c81f896d01da2e140208017012630b4272810320461f0c73a88cb1e9a30dc096878508f610742ca83f308623fea3c2c96d185a03b45c290230f8e1f6c081807b1f3a01044b68785208e2c4400d80ed170a30b4272844b0126408c8d887c30ae215fc73c8c4100c60f348d9478592da47c4616896d01da2e140208093020e01ac58880550f86232c61b844b003639e4031812d00ca088c143859509463b0410040ed81da25b400b82890022006406880410896024c14380f7023e30b402a87c31cf2018c09680f510e6) (ReplayFast.packedGroup 6 0x1454289898c92331e6c48e850f12351e6e49289910a22267236dc20925650de6102820b1bf107ae0e68010820707ac6e78103027a26fc640879b1b120de46e992f11a8e2e14676437984aa26fc6408103027a33b4227857306f107ae36d8dd303d6095236dcced04aa1b6c01c8103027a111c7b646db937e320412a8415020604f4223879b1b121b6c6a384f9023e2ecc6ec857920c249d45f58e9b0406076409685ad114345b47e746db937e32040818b850279040e12a8ced089626fc640801b0f3636242ca81031b9e10540f58dd3114204b497f41eb99da112c4df81eb1901040e5ac8dd308a61e6c6c48595094646746a38103083a09544df8c810db610640948918937f004c3cd8d890db626ee01480c9108d21be27085731d5d1e6e4378dd304aa1e6c6e78ff116b2320409e857b01762efc09b8cec8f371e6c4dd8c808f3733b412a841501761e6c89d913f21c604b409b85711a8e323c09e49bb84aa443409e857b0f3604242098f0490df095467689bb244e218c3df886f003200a484a8c80937721bc0148419190121be08690211b9e16044dd8c81003602ec4379233027926ee8108dcf0db6411c05a8dd50b0226e609b8bbe8db71b6c6e992770db6374c12a89b924b604f24dcd10d00e1233e3818f6e83d7120c0f546db80e23fc46e78255221a04f43cd86db19d91e6e2258cec8db71b6c92280388db7112c20986db1b1204dc977885f1cf2429236dc4210826112c0af80c90b361b6c9d484dc8db7104c305850713761d9439486db0dba0a4c5328a6d137e1c4c4678ec9052e26e43cd89bc94cb1ca43b284130c16141c5388713119e3b2414b8a650f3629ba536c08f01164c4a4ddc4131bb222ac2bc8a6d1dda023c4dd454f889e153a816c1372795407673d90de9ffb407486f4be597ca45027f4c57b02793db692282549eab17fc10b8a750c7218ec2e085bb1fce1bbc350850108753b5609b8f648de31bc43ad4eb5888213cc394922b0a7211ec07b931296cf114c919841d16ce00b42d4928c9d5f120c8d848c38396091245ec0171fc6083c9b884330c0e1b0e7d38ac10d421b0c0e143f19a2e0fc468544a5a4b202120f9cff11bcd07ae20a91c5247905662c684f309461b647fd8f6d00560562025c0c9118607cc0f5804b029a052c606934b1179012e46180c900d64d440d28fe90772012c25288bc9ce7002422093969c3310cc76a41fd8bfe07f26fec6f91fa937de00d90349bdf105c9894de59f8221840ea4d9f8bf2115c85a4d978b023d526a9c6050ab5335e22781110a9d298e07d8a62905346ec4144a6391961f0c90a49e9870a0f424dbc9b71bca27a466b8a6299f73f048634cd793d23abc6818dee970b431473991e493d32e146fb89b71bca27a47e64c8f89fe3fea5e8c1171e092e165c28d9717a237f45e9c59509fe335a5e8cdef17a237bc2b98c8f06f3045c1bc4bd1889633ea5c2cd531bde33ec4f48c8f0036112c7388d97136e37945e88bd3025a04ec6fe85950db23fec946800b1709365e4f489b71bca3ad46f78d97191e26dc6f28f210f8639e470c8dfd1b3e16045ac8df69b3f365c03981091e421f0c73c8e191bfa367c20c8919130a16340954e19a5fa33ea6cfcd97021226dc6f28e191bee10f46f78f210f861f2473a87fb13d23ff46fe857b0dea354c27c81211fe2123c64783f3017600346cf81709ffb38646fb89b716b2379275aca631c3337bc6cb8cfb1bff112c88d4a639fe237da4f4c9b7083a37924dbc9b7191e33ec00d8a631bee38644f48d5300f603fc02a87c31cf239d446592c91bfa04b47fe49e99c3226dc6478cfb14c637dc08f89e908f6166c8a480711bde10542258fe51f82015c8e08203230e37624f4ca631bee386408f89b7191e33ec2cd8def00e210541f2844b1de23f924dbcdff1c3126be4d7808d136d26be4d7808f13d137fe67d8def0826298c6fb8def1d6a354c2cd90111bfe110429e91491bb211ec7554eb581fe33ec02a87c311963abe8868dfc9c3f105c8804e1d89c2113c8164a6394c6119a70ccd971c32323c5318877003633ea70ccd97221a37f4531810900aa3f0443092ef1bdd385e2418e1494c7104c6f74a39892243aa51ac5ff1fa91c56028804d004e41a2196c47108de03ca192c325065a0cd41978a68865b0c94522833314690c96194832d064a28e2389c7130cf21c524f9c1b106d527b614282d905850ec61c2818702b50dde1bb8eb4875b1df476d429787620a5c1d649e593ca0c5c198832f13e527964f689e5066a298a4f6c31f063a27b252fc331063e297a188c31106560c8c5314c3f98823abc61f8a9a9c0f00a420f8015208e01342598adf267d381697787d921bd375e86f87d91e11372600a841f0052013a325c59f0c9531063a18c4095271dbc5494bb388822eca387c0170e1d368610793b2907f16046e4436d86da20fa462c45111892fa62dd8be886270b8c18948f38a0223ca682c14d26c52f363028bcc9733024c5cc4c198082306264cc43f2255300e21c9102807300e412a4bed8de210ea448c417001102267668054807300e47038bed1932005481f8e19011236845f68c99221a04f4223889101123c846d0454f8a9e1f0c02a4bed9a0a106400d844b0112368401c8e0717da456c70c4bed96b204f405d8c028113022470c8bed027a)))) (q (q (ReplayFast.packedGroup 6 0x283e5078b250bfe16b412a8aeb178a338407f805521961f0c20b88cb18ea44346da4b258bfe16b42098f7907ce432c7538863240a47542238cdd19d23394575878522f9283e48285ff1b4e36645ca8a750b8216ec57582ff05da2f149308a0f164a01e407f90c70f8639d406d8ad309d636a48278daa964b337c95788b318e5283e5ca84fb1f9236ac6818da8940711cc93047ed840608146648b250bfe091c0fd8a7524c645f41768bc5024e1fb40de81c300262e3c3958d390c5234ea500ca03141e1dc45004a038ede1de45014d4198fe36c485c8dc29a7719d402a86551eba1f0c26f8e75115934e61238d3580ee24825c7c1cb24720daa3f6c203040a332459292631f262f148be828b14ea0bb45c78db31b4e2b4c03d84830fd92e3e5c78da91cfa2b4a5c7c0550f863f0473a88611f364812592c9050bfe091c6ce8b8f03f629d41c48b250c7a10fc12a8d991a6a06fc0e182d925362c7c9ab4b258bfe36745c782471fce2c946cc82551a6a06fc0e182d91a6f1af41494d358026428c6384b258bfe07ec53a8389120a005c59281c305b2072c58f81f4999311042ff863d278a18e40fd8fe709f23a2c32a8729048e19d262dc58f1d692f1662d8d431a6a2f141048d40978b316c1018f931a722f142098d3a978b332469d8d431a6a316c1028d3704063e4c69c85ff23aa21847e08ef100aa0f9c5e2917c9f2717fc21f8a750b86005c7c948eb91d64742889caf71165316e62d8d3a9a7f0aa41224d3d805a174c2054c5b9a8634d48898d41225634e462d80571f8221848868ff11a7a34fa895c41325ed444e62d90811a72104c83084472225316e6a18d3518b64abc664511d803647447888e849a7b496c69e4d458b5a227a6a1d11d18b6350c69c8ff11a7a408c7e08861223a316c7f88d3d1a76496c8894d43a23a316c69d912b1a7a443469f8413199234ec22580091a861ca439a8d451a6e15e408a8f049a870024220821d1a7628ec4ed8e211a8532760148421193944ae88e8c5b1a7621bc8895125882a4a9a88ecd3b23ba350c88e8d41199241d620c915710be39e483a511d9a7610648ee8d4322ae21847e0805522fa4e8c8f88d38a22b17e43348c44a227443469f510f8e3e1a821bfc76906fd14ae2959302a2070b8c771503d870e3ef2427c38f20791f96356832705191f7e27e85648a5314a42d044658fbe1f94759884f0936106c23283e1092d406e04f80be8d6f0644095409d8d6e0272058c0b1239d356e3788edb0c752b1e20c91568bbf112480d45db8c821d943a28edb155e2b1c2ed85df15961b7c51640cf9ab603845fc90a5019e1a3285ac5ad14c9356e85a8d5b0d19440687687c2a1eb05740cf485d8be2114442e50e3a2fa248285ad0a5216a2c04980868ca16b1a340348092a14b0384346871103de004c97040e18d1a15240704d5b8dca30625ddc47b1e3115266ad8ff101262e645a08c0f22821f0c2a4910d1829152673c854921bd2ed6270857320c92ce673d80ec9657063c54c40e181c21a32439c74f1033164c7a240e1a3e22c1c40c822301c230845808c0f168211444394af3898e13043d44a25a24e4a823ebc0f5024d1a365dd80410c160a9c159883b03ea1a341018af2850f1f1c75391ee84f70a1c3eb827a8d1b1a743468285037606f400b85c6850f1b9413d82030d3a1a341438285144a171c59581bc944b09ec1018287002e2ce2458c8b100ad09ee13d8287050a083c58386e51fa6097460c85ef144a06f259cc691165709740fc4a258b5a449250aca15144a1dac3ba877715792c3e0ae819c8dc3105493a454980323baa010c4490be24e3c73c822d118a3a140338253256a1b841b993b50a920084923496d873e094a13dc27b12da19c23c7c7751bb109ee41d827b0f1e42944448f2e8f1f09ec3c788891e5e2c023c7c27b054e0acc12381f5050e2cac5718b4b224610443c78f490ca23f349468b0924b62c3a595c4191eb24abc3e5906116723c6c8ac427b84f620645dd8af396562bcc22584ee819f1e3c067427ba16a306440c8bbb1656112c922827b17692ce62d685b51672005c98750b58c1619a40208bbaa14b010458050958f96299478d847b2682187283fc41522d141662bf85831b4d15862b08fbc933b266c4ce8767133d408608b8c86940f36445038d8e9de704246d64a659de60fa2488c91114ca243a7b6c5031f4d14ee29d82949ddb0e0c13083d69bab0e1c39c4dd38de63a226e7c1171c612b860098ae09b1310c42178385070e15ba676c4151d35323e08b81091b5132061c188c2977f03fc6bc4ae183d206fa562c33f14e910b6227842c95532bdc042847109a52466289891894e330ac4988ae10ad5161e20a906086ff1b842a3837f0b0d29b649289270ece248a532c249121928a63b98769141d281e2bb85731b1927f648e890b0a8e249a4e9cda90af6389a3cdca0113fa178c4e9451381ee144c3cd4937822a3402499c11b020524c621784310ad515164998545126e150c49849979bb204f42bc82548a8b15142a38996937f00b422a9336931b045408b8aa892eb045c701453b886614ea190c90f122a0c7c492431d864225d418e895886430cd4190894e9267267c4c9854b1265145636786d10f3d06a628a81a90bb6179c514491b9412281c4ea451583522b142ef8a2a8a27) (ReplayFast.packedGroup 6 0x332c225924516f91956353810901fe2f1408a80f70fd219547f88d548cab03dc08a80ff02122f1435387e90c16010422087351fe22dcc10c8b7f1ad217e48b293c503f617042dd865521312dfe7f8864116e6182c02085ff19924f1414a92610cea13d45d94b7d9fe235223f4c9c90fd12b7623d90b49393104c4e447e98826166c3f4813d088e460c830847b040638647f985368fd31fa45fa8ccc8f9f11ec4d7809d09b91a9e07f811702122f144c682ff18ca10843e78d630d4e2b748558d7895bb35346b182091eb21f2c4098cd3019237240ec8251044608b45c18d7a8d4f045c17f80ff18ca04245e2898d0f9e358c00a842116fe2df471186a68f9f045c17f80ff18ca00a46b6841301ee04245e2898d084203248868d77088e117c4308ef107ca0f9c8f789af0b5a35e40098221002229d457b8add185610221fcce790be220840028e8485ff0fe417f939c87f3239c17f802f021203fc5e2811501ee006c12a859b07f2352c0388bbf1ae23d6410487c31cf23a146b987cf26b61bf4792806300ca04b411181a3068a0d5c7d14bbf8b361cd49b987cf88f6123c3e78d6087f3166c5bc8b7704362efc6b880691ac210f400b848f175216f41fc4bbf88821cd48488bf10a711f3e00d87ce97530fac8f3848906792e1e1118b83842a3d5a5b6c5ff1643086414a4abf8daa1b4c2034a5b80d200e252ccf591cf63a12473c11725ba0bfe47382ff022e03fc52c8c971ac5296607f811705fe105455f8cd291cf106407f82ff022e2efc4c68109178a03dc52c83c319a62d2c69d820314b647744734a5985fe03fc08b8d4d04122d2c66942ff821203fc5e2811501ee0bfc590803916da355420a93a3199a29646a34b6d96da2dbc5b4c43d16d12c8607b811501fe04245e282ff16da2dbc2208b211aaa2da6805848f09ea13dc5604b21822a03fc0848bc505fe2da409e84f316412da608a82ff082a03fc2239183011a45a46664b21882a11042cd939710c22ea48ab813d0f0a357217fc10901fe2f1417f848f26b61cd437e80f7201613dc27a84f3083210f45c18b21041201045c38ac0964303fc20c80f702122f1417f900b091e13dc27a843d019e2c845b48ac0970741842238f251afd2c862cd83c31a76123c80584f709ea10f45908ac085ff106408480ff178a03dc17f860b0e6a2f2402089c91aca166c2239061088214e45b9820321222fc24e4c60b00822f2439a84410b364dcc29c847b1392080c5f89183088e2e0c8484b8f90c2080c4ed42ff821203fc5e2859b05fd29661048b4a85ff0bfc07f8109178a03dc52c8b8f1a9235448088cca971f03fc1048d6719aa2afe5c7923d011a45a252cc02f00e2015c7e08d39199e223466a42ff821203fc5e280f7048e033c1088a5905fe1cb47eb8abe9a77112c00d916923aa02d442f903903412afe52c83c3083200246678a5b8036459c996927485ff296420c91dd14b60bfc2cd84f326f6333c11191c694b7034c6c2844927524d6a17fc3c3015a2dcc6b4925526b61244244915710be39e417f86a10c0e07ec11188a3199d29661e18441043e1cd45e4881b21fe02b43af8a5b1156106452c915710c2276c6b28d6b0b3615e43a28abd957a2afc3ba8a9494b719a48b24a599ad236046c389db088e48723f4cef11f8211042c884f30fd1295e15682a902b5291617282e709b5290e310862f087523464688a450ece290a468c76f0ed6295a45bca5b148e1dd452c453b8e6a14ea3eed0f31b3d1d1e28092608cff01ec272848320fa210c4248e750fba3a348cc467b8bfe2bac7c94679856e0aa40fa45eb8bf2078c330865b0446172479785eb040641aa24dc21d0cda09c2243c49b116e1b1c33c867b090e1d1a24dc8d11d661d1c33f849a8a9b1d145d1864d085617242a68499267d34e62258fe498bf138444c404b8846165402548658ae61384432489f8412227a2a8c55104461d0c3304bab8426317c7454ba9888e4c22450c1d911412e3e22584152389283e7f3863a93d727ac04789b08fdb0bec1b045c7839634fc0fa4339802e3e9c19c428ba04a2b4a0e6c203041208143f68bab00722ea466485c7039a004c57092b703860a441458bc515d60bf492c8607109e1a8404193ac851703fc068801303860a2c6d68f7f005222cc20f842f15ee1022145c07b051601543e187c71f8239d43ed8861012e11ec2418dbf141e3b3c1768347069222b429b84eb2425283e3028dcb186236da0e6c7ed0412081401c85c7040631ec12381e3141e18140e64a0f98f62bac0fd8bc501fe283c6d68017263a4a6c79e4a0f882e423c67341cd98f633245d48bab086e10e430381cd001a002c00b8dad082e119c6df8a0f0d420cf414881bd1cda102c207849109761b12507ca0f21624c4a0e6c607086e332498e8f3d038607d4736829103d607343508475081d283e07b80ff178a0bf49f845c784121fb46db8b8f141e36b43f68b8f0d361a2c1f085c6971f08243f68db70b5a081401c8cc917522eac1238fa71b5a01cc67392af18f62e3c3028f791b952e3e5758bc5171e34e400680ff010a432c0528fac9a7322cc63d80ff082a432a5c7c00f171d332630482ff1d9d283e8f88a0f171f22cc63d92af19cd283e6df800f01062f148638fc110c2496c9198dc48fdb081410187ed0b86283a592c57324b9)) (q (ReplayFast.packedGroup 6 0x38ea34fc4190d3d176e2ae80330026002c2e186fd0bb6104c36c87b799461abe08b8bb48bb700cc2ae80130b8616b42ed869fa4ee455a2edcc3d194d157601980af0efa06e400981b3001616ec2e186310d72188c2d685db0db215746508f791971157620c869f0fce2a9420c9097143a078c33e8e311bba15744e98271079a38da34fc1a9081a2a943db84b116ba2a8c3578a6e8bb7182c01980410a4f1df431086230d3e1b4c2ed40338efa1884311852700661a7e22a865a8067149c01980af0da6303c2edc6210c5e280c7ff86ed24c1149e01980af0b76391c29380af00161b647218c11181e1ae4311840d0bb61284724871724c100ce05785c30c4218bc35c8b35092e11bc21d8033017e114c71440bf8b5a30f2019c0330b862cd431185ad09c211ec37e8aa50aea02fc395825502320b26441851a817f38bc4498117232500ce31786b90b8602bc59a84970d3e1a5c236877d0372004c0d9800b0b76188c20683fb14061f9c83782ab0f6a00cc76487b71d7e099c0388998806715dc51085e71562150c5658a7b09960b244e28033017d2ac655887b71d7e099c0388994944328b42a18a208f6b1ed47144b5d94de292450e8aaf15120b24127877106460dcc761828c966b004c00586230dfa16b459a8483112621247468aa30906105c36c8cad022e4bb259ac00b0b862fe45fd81170db238a45ab92610e2e2cd25abc00b001a128423c843508112cd627086fd1c5e2be62ba9064880b11e421a8f5487f71b4c310862f08a610ec8bc84fb24c10ba627e9260815f188c31783fb015e06cc17481a90da61c742dd86210c621ae44828fc908763b7420284d28abb15e4552452b920a3f22293c7e7200d0ba605783fb0e3a1ca42dd86cf1d7e0a9c17492611dba128426a451f88f24982057c52d0c4214ac39a800d0c6202bc2ae87411fcd02be39a86210c623f9c006859b0c62188428f852d03f603cc1c480ef0a4e2be40ad80af08f12be6296851f0e3a188431893e301e603bc93081fb07120b040ad4a2b8d9e134a50fc6cf03511f766ec8205136d0fee00686230c6218bc31085c30026241450f8735036616ec3ee83fb09f23f9a1fdca2b08221c74394873508761114038806f07fa0fec5ab8eb31dba2cd45ae891b20e6045457c4b5d8fa239e4739885f23aa2fea59aca2316692d5e29a818909ad28ae2cd806e8fbb18bc31085c300261f7421a8fff0b76401c3f3800d0b5a188c35c8631120a287c38e87290e6a06cc51592611dba42ba515c2af05760afc1228fe703fe09e41e98b5716ba288c6ec813d15f22f5c12a857919d9288e08a891a8fbb1ae4318862f0c42241400585bb08761f747348fc8943f1c742dd86b90d9e131c9308fc9142712ec23c477d8c6224140d985bb0c4218bc31886b90c46284c3be8fff086a287c3af9194943f1b443958f548efb1ba4368800d0efa3b6c8a7876320e21cac39493ad1f1204a44c6891a94271b44509477d8efa3afc1548eb09427114c6e9843a9407002c22a840908e6429a048c62303c606cc50e86310372284c5018a1f0122275450bc34d2329280e26384c9098228ac4d98a2301161de44ea8359142d1f7636a86ed1405126e3ee843f07e9099e284849b0e7d0996133826500a13e2615b87510ba93b2651185e715693a66104822d1d313ad680e8f209d6714bc82a4e97832a3dc273ec215256d372e377873e9b3f0b740dd4d87821242ea232c025262102fe04f8465017d1a8e35187730d8d36161c1825907ad1ede3c991028e271c4c3db828c8fcb0b1c3f24d7f9d920a5a6bbc59f1155358e16f826507a10d2e1e88213069535760c58f709a8f4afc31b43138d660c4a6a1c48f0a6d34ee8fa80589a73439420742a58d9a0a9443a849c9a6715d42b98d7483a7196c0e9866099ab10fc2e1863899a743c47c44ccd887e0fca464c44b11921182636c58327992fd61028038969b1ca4220866d043a2d3431d90dd0b824324244922893af0e740878e9691a30c6c4eb48b791a222da5dfc6d526952ece820925a96e7171c8034b6f8be23cc25b4c22121812ba622581c8939333249304655956a2adc3ba8a8e8ba3123c9ad42ff85fe03fc2e880a10d4e04245e280f70caa1cd4631935b091e2724630465598c6195463447e98b3a4b3a32acae915ce195462e806916d2318232ad12b18c2402c24784f315ca319c5bf8c6c8ba31a9c08480ff178a045432a82550fd2352c7f88d610ba235c45b782090b6a1f2c3e38f1b1d4e18745b983e88ba3195407f80f702122f14353811504aa1fa42cd8b7916ee110439a8539175210d42e88b718842173c93c45d18e6a4d6c2cd84410a7210e421a8b7916ee2ea4014842124f22cc42e8906f0c6a19d492b87a317920f1c3969071044202b25b7cd4b1eb235c232ac6550fd3091c067810901fe2f14353811501ee01ac6998b6f217d19563f48b712256042407f8bc50caa2dc408a86a7019200e466a8bb30826112c23d808d0cfa2b942d6867700263cf44de8045120d2ece66a84130896460a5b9c47b22e52dc63f486550d4e042407f8bc5022a03dc5d98ff10b3a359c6aa8f5915ca1cb41e387c31cf200a45b88b7308423b7c0968ccf1eca35a422a8fdb166249e432787a297673fc46b38d6b221a35945bfc4470af22df68c58f588fd3195435380ff1aa2) (q (ReplayFast.packedGroup 6 0x2f126a0c85f24b50bde17b824324a134f627f93f31e5133b641f8dc29933088c8b840f5815e03d2601d23b237a1c6476e853497ff104c8c145178906145a5f6c8cb10bd2f8e23b9260941f17fc507465d8da619725ebcce50af233aa5dac4f3228d2dc61cf825696df170c31b4b5d9f162f1259ac11b1f951c5e38b9084963f3f044308ac6956304ec2278e709557073402b45038a063e0a513c6bf1f2d203e2728f428fb321846cb479388264d3a1c0c76b0ede26a21a5c7d91da90cce893880e865f0ccc197895885c71e4c17186b107020d2a0d4c1a91d3a289a551cfbd17da1ce2359c6b30926494a53dc2ff00b5075e0eb80fb1df9075e7878bc4804f009c0eb4a6f8052115452fc421081128ae17e820094430f1c3d44a1f842e18f250ec10f142f082c02c4a038daa28aa32fc1cb0cbd1ade296835f0d6d2716435877a935f082c5b749758c4e06ea0ccc1991d0124de156922090970e2453a47118e22212a3f4c1230fd124be10f92c682d70cac52f40e182d6038233dc45516e10dd6110867a863f0c7c1ba47118e221c3a48dc4551a7923fe1428b1e91cf0c147ed48c989ea309243ec9711f0d212e00b8c98909310cc601481b8882206a086c10d125d203e2248eac8feb082c7be44e9889a13a23e0c6bf25c91ede09d8bc487a3052c97342d787020b5c19f83d08f6b1fd440747979156070a3c8c3831095157e2af875e8efb1aec24b435b86b64a3a3a3c3931d611bb653a86ef1d951ae661990068d5f0aac751467f80822fe22f5c653200d176e82c8e270b0a36a22aec2df1b0915569a990e102ca410a293ce491dd2393a280c5811191125643092028203040433f448d840a46dc02b445b855a3be2222c43d091e28f2202c4f909d90fee2798495091a334a144c30914e9099e2dd85c10b86148c7504197a57e18fa057c28901064982048c14524d100de6c384ce8067024439580af0026188c0198d87025601bc4904033832e0fec13380910e5600cc20880af0366170c310862f0c62188c20291370a4e046c22d8055019e33bc5db87c30f8e006c73c87bf006e02d4280843b088a41ca280c0910e2e498439580af03721404237812911fd1016009840500e1149e4ba8cfd0206078c847440581221c5c39580330efa00343178623048e0f34067859f060a1e9c93084c7097610120cbc3fb04ce004c2e186fd032e1edc64f43fb84ce3e740194267815e170c048872b07f6380c08a8717002632840d986310d72188c686801b0a4e155403883cd04ce389c11180551cf606da2aac01300dd149e701845b1bba44dc267c12b1241116e0f1820512710fee01984110b5a432c2d6803308220f9c4218e790c621884057890501221cac009862f0d4e04549748be30a0210ec0fd84450446228c49b409187f602bc2e186fd032e024422d8e2f0d5e38da22dc1970b8602bc37e845b1c52389c2ba852688b7065c31885c30066104448280af08b621841fe934f1c61116e311862f0b8602bc3be86211f8221f426785791572116c3a28bff1c6a01547ff86a70a031bb43a344cf9b9e015222dc6fd022e3dba1fec44708b5024601984110b5a02bc1f3884d1ec6210c73c81970c62170c009877d03661884317862307fa14048118cab1c92432c8e084cf0121140620883e7187a33047538863158e21347b184112382155495792050a0217ac84b455599823a9c431813f0aaa15e48ea8d208aab21347b1805501ee26dc6a08dd907861f04693450188aa34921fec033082216b48658117006610442d690cb015e0f9c4218e790c62004c0d986210c5e188c1fe8e9b099f32ac08a810905fe09546d98b630786390c9798d1687fb00cc20885ad219602bc00981151d3632ac72480919bce024412a43fb8066104405786210c5e18c42d6890507f61b4c1fe843b22f2498428084cf07ce21347b186a700a9133e318862f0c42170c0578033032e24141fd83fd22f210ec36992610a02137c2b884110dfa1a9c83285271e0a111c71843fb806602bc00584b5081e10d41fd86a701ee003405786210d7203cc3778aeb0e750fee01984b5001a002c2078435099a02bc0cb85a103661ae4311891b02fa0fec08e92ad01e90fee31880af142e04a20cbc00b0c6224141fd8453265100ce00586210c5e00cc0cb8453087615542044197899e065c0198571015e004c2e186fd0b5a1ed429384170aba32aa267c197006615c405785c30dfa133c293ce27110638a2267c033037206cc31886230b5a432c48280f70a4e06a426184cf135e2a8a293c527200d065e0198571015e1df40dc80130b86188c37e85ad0bb6212420c89870f2233b40cb47918c4618c40d980330b5a170c00985db109210644c3860b00821e5c3c881a90a4e09c42cf80768a4f16ec29387e6832f16840cd81970d5e29bc5578a89137a239c3b78aaa91cf130c0478aa28d5f1abc71e48498ae21bf43db841307ce212474681171fb9176e0198571015e004c2e185ad0bb632d465084470826454a2edc60b0082188c0d985db006615c4057800d0b8610644e28e31088e3c1407b8c8f11ce0454701871f24c214044c3818501dd271601985710b5a33b2441c4e1022e41922aec1170906138481540338066182c02085270ab9176e3698a1e8abb00cc2ae800b0b861bf42d685db0d3e30f408b8bb50db2) (ReplayFast.packedGroup 6 0x3c5492941018c16293c3338783006e11542fc878b239a18d421f81010b3e1ea40518f85097e26fa3c1ca4f24761e0c0098029246201223c1d23b08aa17e43338a4f23ba491c928878324de04a42cf92688f071e0c1e581d303e949be9238a4f0b3e069a928d247247649442cf92550252293c934ca8703494946923923b149e49440d392559db2494e10b81bca4a3167c923c667149e00da91dc66716a5299e53e8a6706362a6291cc91b19d9040613b81009f0b1e943d487511f0948ae0728a748e1f00340e1467f8c161c3c020867f160242e460749d993b20952527d22b149e477c009923183e234dc6b1518b8c5618a48c581bca45f0b5c53a4a4f96a611548ef922b008b01145279278a457477c913c0132141421e0098d6297e7051c6764b53842e18da56acaf7115d24f67178bf31c9124ee79193a51c5d0406020867f16022ddc12a8101181d0db649d836d12792af625a8a4f8ca2401a1c0cad507022d4c4be49e9833e27a40d34a4d922a248c492836d122d12d620784b5081528fe5278a4d0eea28fa55dc455095213ec207864f0add13f627e932295232764231908710c1158622a864f0ac2103a2b1c4550c9e158a514c925145224723b5cabd15262aec3b58a909cd31b547344f8b83ea072c80349438b4201dc4a18979049e254a4afd3b115a9092e4bc895f0496254a542cf8b136d29de53b8ac906362a128decd590f160c0c9d641c18556197c0e04ebd934626941b6897a950f037c53a461b88aa196435d846d081d0c3e30d8a79061e2a1a6b1c2170385197e49b865f03e935661c9838f0cc135563c58d6307963cec32fc1cf0cbd1aee35d8ebc97db392461e8e2e84f305e40bd827894ff432c61e8417195529a68658e271b4e38547144a0580de09e24f2d02901dd276620c8413192121965f68865090635521bed0e50822246c1be88ae91a327944f188d113b1275664a8b851ab1116666089d50ae635f4275845893ab360c8de8e5a862f2ae455a876f151d0c464ea8a05141105ae22a865b080215ba02ec31100ba05ac534831714fd44668658e3d1fe638da791c419082632a2434c8690af215cc8658e3690d321a48658e3090d315fc61e8e3c8ffb340461e8cfc8ff319a411f911887c71fe4223886508ba21844348ef10ffa0f8c0b98da88ff3489c3fc817286230e5c188805c8ff31fe43fe8ef11e460f8c7185227a19636aa910c57b18ed446688c838704e133b660690e5115d04fe09f8ceca43f105c83e4101882e0402788c01b089e47447888064a43b16047c64c078176006c60352138826320a2b4c14d0eb215a2901c581265547d61c99162a3db40a485351e78b9e196a8e7c5ad05fe432a8b9c137021e45ca8e3cc4d18c2485c64851c59f9213b284fd183011a386a5e8c57f17a120be00d84150f6220bc84f4c05888e301422e4f91825a3e422b1c563081d1c5e25084a70e2d46f608384e508b1250e03b85a11285126e919841d0016126a08cc11927a546de08291b5a43e01528d9c59911cd46ae00090d8a35325ec4aa92bd1241469e15583ce8a3b120c28e8c3ca34713848cfc5751d5d4666449887f0a2d465e10293d49ddf3bbc68b429b8896104c44e829b0cf942de08b90b6a32726fc161471788aa2afc48d86670b3e3cec38b88e6a16f15d427090b6a31b3c340d24c39844230e28c5d1791d9546166658cf30202040a28ecb810a3945ce2be9184a2d7085c7f386368f6f04dc3db515d9c52475c80f5159840608148ac4add888218d456e8532a2b7110439a907315ba18d28acc29504a930de0a68884953f1204242880c953b22dc1278a9d186e2a7a1afc35f246145563af8a74a2a7095473993431b19451e9778cbc9a8716646a1513984160824081513790fa0bfa89ac5fd1db944ce2bc8ca892db08144b6511f86063d22879c43d219943c617d86fa9777082402c87c91d1a1f2c78d8bbb01ad438609183b503413e963828fa4a18316b486b50bf822a0bfc7a58038a177045c69150b587aa25ea858c943049e25e269dc205021e34ea84cd3c105fd421617f859b22913d5e11182031ead420e18480aea0e7110489c506b970604f2366c6c90d9a45aa80ec2212039416685584c12099413e82987550fbd410e4b9819115013b2622086671d912eee5dd9348a08316548ce5039848a230c1558b0ca05b085c8038a7515c2409a4d9c9b3008a26f2815c43f1efd1ed6082813c846708cc3da8140a04b167c8d1501d8cce48ba6a1c72d1a853fce93b91549fbb119c6924f1f80d6032478f4fdb82462ea27ebd3ab05fd3b9e7738c909fa30bfc70d4831a35620c27e5d26305fd3eb697882fe81af1c2c06b88809f47047c9d58fa09f371f0c8114f978b3e04aa7c9c20920c13e2e2bc8dde9f0f00f43f44f838bfe0a545074f7d85da07f25f6cbed22a93dbe8ee8c569e1f18145754efd89fe4efa77cc5ff1dd308649e24ec98bf2420a761c58513313ace3ca879d0a7139ce73989b70742040a758c2c10576054c9a84eada28a14ca733c5850af6399a51cc72f14712eee2d68bba9d47104438a4e7188ae43c473849c788ae271c3a94e89817640b2740c00d223d31b60898c6c9ce70e747e84e7188ae1e2c744843a9ba7467c8f092d50e29373e2098466853b0a7402c4dc38cd2087c38f91649b2f15fc70d4d85820e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x124021897508aa0112021c18100260304021821703750c8600981ba81830c8422a8181005239a400980490b82170c5f485f9084222bc02784a7094206b481789050e2e4b5493092bf27b61d5c0c88661071203046ec8c3f0c5e45e2198c455005239a4009804f115e02c496a432b80260f3c7b8905e8643477403942db8b822fa42fc8e70848311540148e6927ca47b20c0c0490b8247745f485f9030209ec33386270c4a188c19091ed0252263412083131d4a3b4403890a71bfa23440818dd912222494491865305b50c8622a82af057e39a414981f51f3d090602481810c46189431386670b824774190809d0526416c15682a900e209040d3819d214e15640ae4321931a01240c086230c4a189c33391dd0bf2182c8ef90a71bfa01740818dd9122e243c1d2824f149a4afc486431d863a0c82120cfb90656249448b878f1245060602485c10b8616b48ee8be908aa17e43c58181042e0cc43c88d5d0cfe04ac0948ed1097205ec0c99029058e4eb45219007061206ec120926100161ab479d91030a8a12a42b345458c5604ac0bd819308aa1e446ae80f71baa151420884a109b5151625085450e2626744348e4308ce38a2389d11917d91ab625580b28c6712e40dd462b831e01da198c0490662416c0c081290256477c3158149257518ae024833123be170414982ab055a416c04e84550bf21e2c33f8181025204ac07b85c30b5a29d406f8f6b0ebe07ac2b0cbed1e464462198c5610092477c22a8be90bf21e2c33f85c1030204a48148a430256085c2e185ad00ba037c0718939237a401c184824124c20cc42549040866344f425081a508f2167c26184c10ebe07ac19885e39e462fb2198c9650662262a2b0cbe90092170422a85f90f16477433f81810252477c8148a43042e04047cb87a50e96178c05785608bc72bcc473456188aa17e43c587a50e9642bc930451390d2195488c4181842e01242e081811da217e422a91dd0cfe12e416391df0f162fa4289432f8ac20cbc4b5833512991586489890f06622492289ced11242361c4c689e502fe0c8e4b4808b120d0b1e00681ba830319fc22a85f90f1601241918049030202748ee91df042e18cc08089210f52167c6c34181a3ba477c33f821708aa17e43c580490b86182c191818113b204043b289211b0e25ec4b489a5130e1ab41638af30e26167c28944b98cf20b7c32f43238c5e3d520c0c3251272245c19189128203040c2f192bf12f62554127894481df1d9c55c40e9828e4b52024c0e90052004c0808a4f23ba060407784b9009204a400880e314e90126014804905261a1c2fc92271faa00a40248d3717e2027422a8e6911fe17ac0d782d7070a03c225cc029002606ac210804c85b71d9c49341af87021e0a0c0c0e90052293c07780491a6e2d4a024c01303e20b6c02440efa10e03a60d780ef0c52429c074922b025103a607791dd030219e452781af0c52429c080862b08aa45e476591770ac21dd4752878101d2263448b89230ede249a074ca4f020247740c08ea5035e03bc31584550c5245e476587810cf2429c8bb85610eea17e474180e9123e06747d08ea9097226fa48fcd870b42280448b40e981d229d23c0cdd9022a245c4898323121d03be8ee81810cf206bc2fc84550cfe197c52780ef020204a416c8a750612415417291f28c5b0c8c4b440ef830217e422a91dd0cfe19e432f82d905ca06bc08087751d4a293c10b916b1ac6452c006892101de361c0d387810d8a07ae4bd89a30ede269a0d7cb5323ba04040c087751d4a293c2fc891f025229d407285eb01c63ffc1c0862d127a0b640d781eb03e924f66ec87dd127325449cf8958923f2d4c8ee810103021dd47528a4f0f0624562f583808f07376408a86a5122e24940d5832712251dd678b89bf0976246a352cdd90c670454195c917124a0cac48745e39bb2157e4d289a30eea25ea0c0d1dd02021154352855f23160604170934d200d0606080855f0c6611548ee8a4f0d4a178c2fc8181031a05dc10b863d087e17ac53883810fba254c3c189388c67027425f84d1241a22ba0c0c55f08aa477452781010d4a178c10b8bf1037a45b404e9211131a03bc0c08149022a18ca3c1c9b71276078c660893c8abf157c8ee8101245e494a2afc45523ba293c08086a50bc6157c3c181a5042e49f4352845515790db61b689488f072a1c094472392a21dd44ac4633820637644cb90b1147d157e22a81010d4a462c8ee8455149e040435285e3034e0674319809d0e462fc48b69211131a03cc2af87828e47477422a8a4f02021a942f1862d0e4626340a48147214e3ef43c1c3810d8b04546ec463388aa477452781010d4a178c0d3819d0cfe2fa40de920d0c5a39a4391898d028e429c3199029098213343624723840615c45278917124a1e0c12a8c971521178e1ea8d870256245c486891f1ce61c8c8c58925064e244c04e85e312451e0e2fc83150656245448780e90c5a3ffa391c10303c631c2376c4550f16356425ec2c3247212f44df46a596a6040410b86ed037918ce22a84b50ba622bc67684b705d504060808783149e199c064803682031e0c33391dd08aa17e40808ea905ca19e4159865e8203040492a923a8203199c3c184550bf21e2c5f48101025219fc91d87230d4a40a40de86331ffd04063c181010e46) (ReplayFast.packedGroup 6 0x1c3c23c40f5886245b493e847909821022040c0470086088405987310c5e1cac04c8629087e020403b81eb127611b204cc8ab0dbe06f2040c04301661cc422a85f90c521e2c38f8be9008e19fc350862f0862088404081cb037a45b493e835d0942102423c84c900e2069a040c04301661cc422a85f90c521e2c38f8be9008e19fc35081d30e5618bc21f8c391dae3aa404c81a701ee128452284d7082211ec0f580808133011c038408183324c4c71740478bf202cc31484550cc2074c3c580430e5618bc38f8731087e10c45f48641048e0a0c11f80cf1d7e43941be82c30d4202642558081081211e426084c920c603d403781eb008e25e44cd899f13260b4c1b9848681eb051407a80a304b60bfc18840f5825a088407b827902f207640f581d508b22662059c04301ea2b1405985eb02f90716391895682fb02cc33380f51156010c14786250cd209ec218822108aa17e40e5916d24fa39a40e285a100e212d42e9865102fa484417f8e87261505f61a3818d02fa418c1ca82c2838b02cc02182210bf2115413d866901ea0a3c0e58667115610fc14289b7038a250c023813f039e36ec0888e48838b010c11080b30cd2199c07a88ab0bf2115413d828f0396189493e8e69087e07141b3807104790a1645b876b142a065454e824f15261dcc550423d8346069c051838b0979071607b811d00e2257c0ea8f230333449c0e240f5816618943348043044206f407a82df1f1503d60598625008608840de866706d60d8c3af80f5047a168207ac5f908aa02cc13d86690c4a010c11081bd0cce0d8c3af81cb06d603d40cc41cf88aa10447918dbb1c9e39242a78d1e839719e449b81f5039e072c332423d8086047407b80b30cce19a43ba843f0ae206441c081d51e46449c23141d59aea32cc7278b851a3d03d602180b30cd21894110836b037a047407a41c583aa117c22384671cb506560ca85750afe37a207ac071181102ce02180b3158a03d20cacdf10af2379a07ac043044218dc05981b903620a3c14285ad08aa17e43c5843f0862071411e83230ebe22ac0ca836701ee049c1c8837d1ab21d5c07a43918b421c4c2ac865486471d2c3a8926121ca00440408475232506562fc8043044210c421f86370b5a02cc14781b10372071411e828517d2182c3af88ab06ce03dc08e81950ae206440af8ebd208506562d684550f160c8c1c8807106d226dc32a81950a26149a1b4c9450bb625520cac1950a890c8e872873900221a5c57b87c1010a029426b423d850a11543c581d30cc2213c11e83230f4a1e8426684b7030210241c4800f0fae0d9a191c8ab187e26dc5f6813f128508f611e87a51aee1e8211ec285115606bc07b836707120b0c93586a6838b010c1108637016606e40d8828f050a16b422a85f90f1610fc3fc8a050a1243941be823d002202c403f8d390cb207144558c3f058f1a9c38940b38086088431b85ad08aa17e421f91dd0cfe02cc25c86790cbe0dac1b182e701ee06bc3af9077033106be3d086268167477433f8043044218dc2e085ad08aa17e43c5843f08622fa416380b300ee10041cb87910a3e06bc1e0874b21ca0df49308369094226fc69c84790586196423d84c920c604b41918a6907c6255428689450bb709244b0450d940e15ec986432380ee0c8a1b4c4550a1906be1eb875f06d2295c0d74559a196176a28fc5f908aa10043c891dd016601dc0218221058e19fc31b85ad0f1610fc21881d30a3e0f0416185e30302129c26085588bc719fc1e082c321ca01dc11082c70c6e1e7c59884a70ab311e493086fb06020d0c871451f80ee168414485e308db011c4cc44018166010c11085f906d6066657581268167010c11082c723ba19fc31b85ad0bf210fc23683b5077e0f1c8aa84550f1643940e9865b058602cc0c3819920c502ce28f82c321ca1564200913d016605140c182890e2603fc4cc8d831a6635f2144c289133118ae4d189a70ece26922acc4550301147e22a8411030111b60218221058e18dc2e0843117d20d8c236851f15e6167c3d287a914263ada28fc43f08da1044021822106d603dc1b186370b8216b422a85f90f1610c43af81d30cc2196c2008713187e3b8c33f822106c60e2489e82c70c6e0bac263851e88db010c110845508da4e0480381bb0cb24582236c91b008608841b580f706c618dc2e085ad08aa17e43c5843f08621d7c330846d0ab23b8c313cc3f0ac111b6817846d1f3e22ba2acc22106d60b1c33f86370ab2063417584b70a3f332428f455984420d8c1c4867f0c6e44f426a84a11391151664284171bb5149e53f8dda8513269c3b489a4835f049c1a193ac832b10642bc93e08303439488882c2809311cc23784d6808f04fc6dd85271c5d010e22a91dd0092060400980430a8a0a248018be90b82004c31282410252188c313866708aa0f540ca905b0642011c93c864f035d06560148194851306040219003051115160149307097e297a144c043006d065600988468087060402485c323ba010c144866706260f540ca819b00890a2602181810026477422a85f90f223a5c21093e50661030622a80291cd2004c9f2801117c6429a022c02908421374457846d205d010e0c08049008600a42e08293055a06d42fc916f008a11540148e69051202ba022c0850d2e3f52021c1810026)) (q (ReplayFast.packedGroup 6 0x17e402191dd077e072a0a7c4550c4a18bc21885c10092011c0cb84a30b2a21cc02191dd0cfe11542fc878b008e0a6c69c89bf058601dc0fa82211dc6157c4db83692776066432c814f02d50a6e6ac87590add065e22a8047032e1d3c2188818832f47740bf80430c5e0884147836b08aa17e4312878b0cfe170c0248047139201dc0939235098613042af893b130d05fe0248595008d01268ee8047008608845f484550bf201240bf86390c7a09ec398871f032e09e612786a1057e39a40fa800b1e79093e27d8ffe832f09ec22a82af051e1a848bb84a909f6093c55d417f8086088402489ef23ba011c33f8197050a05fc1eb82bb070a0544442417f8086011c024867f032e0b6c142822113de170488185c304f21b54349935102fe125c26b4197832e011c02490db0cfe3ac42fc818c832f17042e185ad0086088402489ef23ba011c2fc867f050a3b8c16d862300e209e4368819717da302c14d8b5e84f3054461b8278850b17e4157818d9ffe054627d82e88093477402380430862012480e818d02a208f41eb8385110908f616f8c3882a3063402480430cfe011c66c8431044208f4314828504f222140a8838b024e0d9a142c455055a0aa414791772652193c4988be102a508f68ee818d00ee010c11080490cfe011c66c843117d211542fc86370e621c7c35084a9137e159c6ac823d0586053c0cc423d808e10c422a8cd90086477433f8049044218dc3988be90e3e1a842548565137e40740e98c39051e3aa48bb84d70c36401a0c6c04323ba012433f804719b210c40c68071186e08f413cc45521ca128c2b3824f8ac6159211ec22108aa30e41478e9f22ee158c7a241d391561dd40de418d8086012480e91dd0cfe011c66c84310a7e08845f484550c6e1cc438f80990d4212a44df85670ad215940a58071058630e414783bf1d5245dc207865903a626dc0c6897d14ba255a0e9c99913461de44bd4049808647742fc86250092072e03b81c595d606668be8127124105de005926c8093010c33f804719b210c422a80490eb21d5493084a9137e159c0a582c3077e010c02391dd0cfe01243ac8cd90eaa498425489bf08aa10c42b3814b05860a3c038862f0c4a14fc110836b02ee401c32c840f080e003c23c84c70abe268c0c6c90712d2198c4ca404999b210c422a856509522722023c0430092011c059c34514e9011e02480430442011c4f780b30b420ed482c819b0326074c22a85f90c7a45942d68313031a2a8c17f8a6c82fb115448d8abf030104fe22a8411157e0df2059c0b30092010c110804713de11542fc867f027e18f438f83531baa072c0de413f808602cc33f8049044211542fc813f0066188c1a98632827f010c110804713de01242e091030166074c038819902aa05f4853903d038a45f409f41cb85be072a09fca2913fa04fc72741c5a2fa24720ccc0b300e2010c110804713de01242e091030b8616b40e98455076a05f4551818d05fe28a20bec04900860d0c53a40b38092010c110804713de2fa422a85f9048e19a46e1906d14760f0c067878b1baa17041ac91ed0cc2097c87140498086088402389ef0bf247740e980490b4202cc31e871f00e2429c2828473137e29d41a68349037a19e449b8ea9161d02ce02480430442011c4f7905903a616b40c685c1008647740248221008e27bc33f905903a62fa422a85f901661c7c01986230f16429c35084df162a11dc239846f0b5a15c4038817d130e133420181eb1cde45bc3a1875f0cb20d841b480f7047905f603885a1082205f40cc8361036222ac0f5865906d2151420c921283330d243af81bb1dae07aa059c5ad0092010c110804713de41642d0815f0ae247740e984550c16459403890a709be06642828473016606c445581c507021d0c329864f0ebe101c1b3841101ee09e411e824f0492257213cc36d128d08f68658ddb1abe30146ef40b388de0d8c3af8381257e13345ab81ba8093011c8ee81d3008608844f784550bf202cc4db823d0c7218f4398871f0132429c2828473137e012475481bd24fa0d74207865105fe01c4488423f827e4e146dd423d8086088402381d3016627bc2e1893b03ab16b416341d3808617e457540b3a3ba010c110804713de11542fc80b30c7218f4398871f0132429c2828473137e0124754927d081e193c03881979f6e4ec45a48779135502ce8ee80430442011c4f784550bf202cc31190a7032e2c520e7c57d0aea36ca0cbc623006608840cb807103d6458c32c867906d206544cc40b3808e010c11089ef22ca02cc2e091dd03a601c40e789151dc613448c641cf931626143bb8976816747740218221008e27bc22a8411157e073c38f8033118e4984853847308de1044059927f09a9073e0238043044227bc8b290a723ba073c0e9c075024e45f4492891d0eee245a0e7c27b08aa104455f84110b820884038819924c211cc23784d50166032c77141998de61be41c088ab06c5063649d82c682fb0d740c681bb1dae13620a2c585107e15e46de40b38822134a023c043044211542fc80b30e3e18bc314872b008e0d4c6ea81bd03a6198416f825903e9011e02180b30e56455402340819c4e15d4714404788aa17e405986290f16010c317871f0e6210c41108be903a6011c33f86a10102128407a89370cf227b48bb84090982) (q (ReplayFast.packedGroup 6 0x43743d78e8b008608843d7863702ee06bc1da8313200d06be0bb82210c6e17042dd85c30f5e010c0d782b705521754771884b03722cb433c41b98b5a0c848388b7b06c603dc0dc804900e2157c2b041af844218dc2e085bb0b8616b43d780430ec20c4c1908e6d0dbe06c41b580f7165a06ba190c1b30637004c02441b380e20da40d943138b761f9c1228cc9055649842508d38836726dc61f81951dc6266415584b7099a43da0bbc3c32792088431b85bb0f5e010c05885090fce332493084a1081e05dc69c40b183da39b494481b3016234e2188c593093d0c064cc89a30eda269a17dc38722c50bae283921c85d3081c7d242e78bfe45aa171c217141d0b6e2208f8285a7399c6e642c78da21aea160c45310310ad636a8a268567105447542b18c0613f2157c44114710a9e21186b285370d04171425984b23202142c5bb0b5509e6226854c84cf005c361424f888e1502125c49b16cd090621e83fa847f0b9c6cf423d840a275a117c043216507d658388bc83a7046c83241978b36065a0e7c2af057e07d20e5c0731331065e06484da82d70b5c0dd4157873e299a09fc31b14f902ce263904c809f01c44c340459156440c02e4043808a004c9f28042808f10848d9404388aa01140148e69008611045f485f921263ffc27b84f524c2287a022c0430f0a010c2fc8045009e02cc02382a7056209ec59083ce808f010c220813f0086011402780b308aa17e41ea8221052a011c1578eed23d1011e2fc80b307aa011c77440b3888211542fc8669043a4454836878b0f222c642e080b307a5013e0228043080a182c8ee804f056a0a9c15882b30082033c5808c1516ee2e640ab81f500ee078c0988928809f010c220804f027f199c764872904cd013e021813f02d610140278046827f4774022804317d217e477487350b8201dc8e28455055e0aec36786d11cd204fc1c08019176230ec6148e0516bd05fe4b58909011e2642022c04502d7085c02184050bf23ba4027844117d2115431c863d04f6424a027c2bb009d02ce5f482a72389011610b85c100862fa402282bb05624712022c0450b82010c2028be9009e14ac2768042809f1a3c7d98a74808f17045f491c4808b010c202844117d2445439a8811008a0ed41df80710246166c0be935b1752132416090f4808b010c40881230e6a445411085c1080a11045f48455015a011415d82fb1f92309493040458b36048c39a844115b214e47e482c1157e13240ae80710349010e023910d02d6010c022901d0b42051402780b30aba401a059d01d044206f48b688ab1db20cfc1a88bf101e645f43cd404f808e10840218045203a05ac0a285a1008e013c87381ef08aa00a40bf8013044244147348be924f222bc05987310e3e37420c6c02921d102ce31b80b30ca2092c4db417f808e004c0218221008a40743cb416b97d2010c0238455005239a4022816b00260884882811d02fe0a4481488ff05f2051c078417f802608840e1416b808e054600984550052004457b8a5e816718dc327876a809f011c0098043008a3cf2024c02908423ae2022c0470092011422a80291cd217e441d818c808b01145f480470b82004c0248241008608844f785a1009e440c05981ef08b600a4009842115520042059c04f0166010c1d98045008e004c014842100e601320a2c23f028a073c1178db481eb1edc9e88ce0818303046878dab025e3592060c7b719be04c466740b38086088402380130d2211540148e690842246c6d2404f80860124023804f016608840a8404f808601245f480470b82004c120822100261a4422a80291cd2108448d88af009e128457b906924c21c7c17d916f06c502ce38f80c0808b010c0248455008e03d40228455076a02cc13d816b03d200a47348421030102ce11085f9016618ea0b5c221158a0c82022c0430442115402380291cd2004c022842116ca03244578191009e129c250914d03624b543f6926082a306c41b190a70df203020a7c455005239a448d8e77009d01160218049044227bc02385c108aa03d477190810192011207ac01303e22dac063c1f1051e0efc06382ea81df2ad40778ab68093011c0218049002600a479c862f0862115473485f90842246c0c088af094249843ab90f08093010c73e8047808608845f485f9008e47740a780490c7218f413d87310e3e03d422a827881eb17e4110863d0e3e1cc431c827b17d20abc12786a08093010c0a7901d23ba011c024823d02fe0f5c2518d888093010c8ee867f0442053c80e81d30092011c5f484550bf2054407a816b0c5205fc03b84a3137e07d40de927d052239a435084fd06020d1c8be921082d717e43c586370e62443a07ac22108aa12a44df81f501e905462188043029e0124023822108aa0a3c8bb81510c5205fc25184b50c9e27842b74151829e010c110828f22ee4774157867f0092011c5f484550c6e1cc438f86a10952102426092350b2a45f40938d34829f01248ee80470086088422a814f13de19fc0b582db050a165477f83d705760e1425181510add05ae021804723ba053c33f8071044227bc2e0804917d217e41428ee31ce2188c0b584110b2a429c2ab815107022ec46148be5186905ae2fc8047029e19fc22a8abf0319053e02491dd008e11542fc84310c4a053c3c8816b0b2a0f5c3c6881882d7) (ReplayFast.packedGroup 6 0x356c9d38a0d0a5a064a19fc4990b92103219ac0891a3909c6171835d04e209541d082b70eca16842be8043066a15f40218e4709c2044c383906484e30d7417182b70eca1684138804306c60e043a2857d067e2ae21c0c57d0086391c2708eae86c715f43b28ddb1c5a0e9419ac745062509c615b87650b420b8c2be835d0086087c13887451c8e38b4270857d1d5d09c63b2831315720e5c76d92d70caa351c13842e386ba0adc3b280431b721d141b182e316da0f548a9833515350b8e15b835d06c62db41098441173a2e6486b81930b820b8c2dd871d11e61a821b1c7650b4205140218db90e8a0c4c55c876120e23b6c96b8a81156e0c54578825484f3219c42f88a710b209e21aec363056e0d741c08247074a15e43b28043039601cc4bd845b07aa4cec1d887350c56269c49a84b70a9626521c0c4470af211844308fc115550db61ea8e73151d0da621790ec86c70d7415b836306da0da21bec10906650db63a28441088e15e43b2804308c221847e080570406356c4d3806f0842104c557436b843e118470d886101ee3bc41b54369856e0d741b187450af21d94021836919de362c03981cb026e3caa1b4c7450882111c2bc82b70eca2db494884470086366466f8b9508c2217c90b8bc5043a356c4d3806f1e1629d484188b286c715e40218363088e15e4021929106d10dae84492d10a750da66748ae90406104c860867c86c7111c9488dae811345cc087808886bb15e415b8765008616841ae874504eb2ae499d8edb04ea19521aec2b700860d742bc804308264a5c85b8dc086bb36bc71a835ba6de496a1acc42113f10d4e67d886086a3041c70d41579db6055c0da8634866b41c453a432fa0e21bc496b820086530cd4194877a86474b5c4d34321882a3c1a15bc765063a0adc60a8032856f0c7419082b706461d94197822d16da09541cf8349840a472219fc76125ae2bc2191c2b7063a1d9419182550066465c607432f968200ca191c92d00650ade3b282b686430c743b28043184200ca18ec7650c160104019431395724cec54743019672015a16dc4611c362ba44338335065227120e9c70703a50b5e83892d703f90aee1098f7c856f033c01941eb9c76344c65391e51ad107565478a4b15720dcc1d3883d1012083204cc43f043e3a82022d04d19aa1bac82a4033808a010c04c8033002629d410b90070712230c12281bb21420aac3608349052506f618b81bd0ef21dc456541bd862e2a6c3b68a9680670264021804500e229d410b90070dde0e244618245057a0afc15581bd21ae0b6c01980af27dd06f653a86ef042e07547698d370379075653a9263069a0ada0d4c11d27e1040608e80f081cf41942128d968133087404c90d7008a026483d81a90e6a110410e80430b5a18840198a75200e08dc11c915105c6075421d811f24d6039c1e482c3181630a47bc8c4681cf047c8a8926b047216b493280e703b2040494441a9808a026439a821d00863b6c80390d7006607540d483c904b2430a0d4c44105c645442ff843b043a435c8038a75008607ac12d80e7837606a408f83ff0b36416c8b780e70341075676b863e813302642e1920081330874022809903aa376453a90070dde3b2c76981bd1866096c4aa862d12f5075604c821d008a0f0c932893b14ea17fc803926306b60d340ea8ff704b60ade17f892083ab498c0ea4099843a010c0228edb14ea401c3778099078609647658ed30379026653a86ef200e0264765873b1da61ac47fb825b03d5026680385ff043a0d6c04c81eb04b606ec01981bc813317fc1ad87311dae026401981ba856728243b68a0c8553391c2ba8e4c837315fc2bc8e30836725144bd824d12c101160228441032717fc10b863a82ef401c058c84b1185011610b80b10026010c0bb80450f5e18dc4dd806b0d5e41bc59640b1842e05dc02287af016239a400586b911f104065af8c2918160acc58d40b18c6e16ec3d7804502ee010c0808ea5077202c2080c04302ee011499d81010d5e01c48d68369136e040c0c9831d05ae0cba080c04507920ee487286370b76170c2d687af008605dc0d9933b037209cc3f384b50816104418081008373097c80341b39156440c34485c10c6e06cc10e82a90d5e3a942ea920d037101160bb80450d9e1b4461f8b5f186a30a461d8dd90896046c2b98e1a808b085c02242a9855206cc18d86df08421a2473692788553004c144c1ad009109d63b0875b05521a1c77140b3816642aa0d9c42f1f890406362871280bb25ec1938968808b010c3d786370b76011418d8e6d1659011602e804316e618dc0bb805d00e204042e085bb0f5e010c13a855f008a0e340d942758c6e05dc02e80710b8616b449d82b70d4906ce77181b3055634fa02ec6370b8216ec2e185ad21ba1ebc0bb804324ca0a240f686df036202c415c82bb187e3aec838839304ea017412a813d132e276432a819101e21ff44c6886513a90aee6ec805d07124272144c0430c6e16ec13887e725ae49942e085c30b5a1ebc0bb8289187e376449d8a23056f03dc38942899dc60b740dd800b0373103c25d840a8327063c0c9828882d705ac53a41af9cfa3b8a0bbc22121ba05dc0d78441024640ca0d7c2210c6e170c3d78abf08220afc15d8043035e091480341af8da21b3c1e18c3f1816119c61a41778442)))) (q (q (ReplayFast.packedGroup 6 0xa5472c431d81de00547f880290846024c48d8455115e2afc2508073208e306c5b284bf0966072c7f78f19028a10cc7d3874b0f221e9a18bd06123060de4189c47b15ca00e2171c22d26b10ad67038fee85530d543d4429584120a2c2258d08851734846958ce5089234220c9c5f1045a114444f8e990bb21922089c3030e2903be72780ef022638a472585b51bd2305c60a82090f62227c0bc8f590822105c72686fd0f9632b478d88130b3211540148047123622bc7498397094e17bc12b8f3b1ed2179c03987871345044e0778e4b1c9e044c72685f11bd2082400b8193027a045478e85ad1fe9064e0c9872d0ba1064e6f48209042a064c4aa411381de393c089813d1bd210f47f88cad03c608f46da827588aa00f47ae41139c9603bc0898e4e82af01c40ab4113887a37a40858f8700e5042e104815681df03bc085811284e304b47b241139c9638a46f485b5113d042e72585f11c86042c440813c821737a400b8d191d32227c0ec8b5a81df392c7218de91c9a044c71485b501de042c09e40ef9c9638a42da80ee82f3082498b8f588227044c7268e431bd2392c0bc8e43002e392c09e825f82363d643e587c91e363a349a480d70b5a11ec20e83f6831b046c5dd41898e7e207480641799bd2082430282151d9e2bac1a68d6f020e277a089ce4d031a390c08981791c9604f4385811b141606444d241799bd2392c09e870b02f201c44d241798e16046c5058ab702be00bc4d2818f031205e454c89c314220e6c04d85888227392c721813d0e1636d4089812b141506367258e431bd208243028ecf15d60bb46b7827d018505d60398157842a2552085c6d7269103be3028ecf15d60bb41458d6e81671814767404584be010c022809901661d140c681950aea03bc08580430eca3b6c04e843f0c620864815825519560e7c0f181571d4a28b2085c09d0bfe3352077c19502ea027421f87650086086412a839f02ae4cec56685ff0ee618d40858aca8167010c02280991bda391c15484e101661bf402182a91c8e0274748820506ea0952059c043031a1d0c04e80b301dd0116022825fa0f60272022c04301320274022874504e10116021876504be3b6c04c809d1c8e0aa4270821d0086391c37e80451b72044483240458eca09d41e1804484eb02cc0de4271831a15d4608871084bf08740bacb6f013902660ba857901320c740e541d5811629ca0c9cff100ed06363b2827482eb416404e40998426027483d809d01322dbc3b280448133026404e843f0eca010c10f8d5b0af2182c02081750e6a3114844832f21ba16fc7f8848f031a01bc315418d8d9e12dc26690c908f2003466641758132027421f87650086087c6ad85a10af2266410f876502ea0ef412f818d01de0d140fe418da2063afc2df863682eb15e4059831681330274021843f0eca087c6ad85790132416439883c302be087c18682470eca182c18b8ee3058a0752085c5bf22050276085809d056e1d940ba8db51bd20e940c685ff16da45641ea82171481063604e8175056e36d40858de9074a38a43b281450b42390c547811113fe4af4171417582160adc3b28175031a0f54739807312f506365b6819282eb0adc085809d0086371c6c88dab039a1124903410b84e202740858175182e110412380cf0bfe084c86b863b0e3a23cc9304175813a042c15b8363027a35bc0ba8db5021e01543e18e750bba0bb435541759b6a04bc68c410b84e20274189836b052a04f4085809d06d6010c1388313056e0a5409e858507420ccc09e810f00aa1f243fd8175016a02ec65f842103190a5612380cf0e6a087c622908920e60a543d785fd0bf60ad4369881f080d0dae1898271013a0adc0218dc71b562e9c14a8af502790a5612380cf043e0a52189c271048e033c04e82b700860c4c2c28363027a0e841b5836d821e0cca1b5cd81242a1f243fd91a5025e34aa1b1cb6d04e10d7620a867c865f1cd407786cf065d0c4e6e38dab174e2f1422483130ae20cbc09e8105066b40c402a432f88821cd410f8c4521ba3ab2189c36b0f6a386a138c2b70eca051404e8271032638a472191410f923a34189813d090631b2189c21f05c704448a08e8f0a39064e04e827100860df40c94271856e1d942d08145013a36d46d5899900de10842098aa4832738ec72c91411f8221843c941578eca2a6c83886f102ad02761ae82b705c609c40c98313013a0cbc5b687651ce60f543a2844100862a6c378875b1db618d434386950a450cbe04e874508821d940218d5b16da0f547398a9a813b15f43b280431bda308461183a5066a35cc27c836306da080c02b83810f9209541ea87fb021e05d41c2832f0eca26044fb86b70a5230fc545809d011e29aa1c2ca950de23b6c56e436d8882010c6ad829504aa0f541028a4686c7010c6f683351ae60e946118c210afa1d941b1820300ae1f243fd838104aa0f5408791a50a960db44bd89f5151a1adc25b8c4086db1d941b64381a0e645148ad4363874a1d9414a825507aa0814520429588821cd48398121052a18dc46486bf21910cd69c88ecd24290c4e0c9827105c60d7415b80431bb60e947168765089a1d141898d6102120cbc54d8a0d02420f52189c57d272213ac0988c1f0fed064e021835d05c609c45b68255066a1d141d0857d0eca0c4c10984410086) (ReplayFast.packedGroup 6 0x25540d684b306ca3dfa027c01f01de013c0c54365885e10220eac44716f9013e223804f16f906ae06481ab0b3e0614362935d05fd06ae52589c103560752027c5731fe220ec00a804903e207642118209009e349c74c88451cc235f40be8243223d013e41d8015009207c40f480c9084615c45df81d900523fc41048381070a0d9474c88b320ae211410a81ad1af63dfc78c807f085e2cc479d92d5009e20743d4436580523fc41048d2500ae17c43e58f311e36204c37e908b04ae16b41cb8f7f074e3c621aac4f9087a442a0c5c01f01de062c03b841d130e10742238fcd08322df4187c5732441062e077818b003e005c223903f061e330492e8cba861f111c187418b803e062c077430f841213ba13bc2151495062e0388017207e10742cf8999130e15cc1638017207e10744c3859f133215cc1b2830f04ee062c1fa83f30b5a16f42e2841909162c2c829820925d2225c2818cb88317005c81f841d130e167c4cc857306ca0c3c13b898708323254104805725d21f2c4908f1b114e064c65c891b03160fb44d085e50bc2251478b89a2831725542b6898f0b5a06d430e896900ba023c0c5890684ef10742cf83c7023a46440d1864b0146051c13b817d07e6132c83c4277860a10bc218843304ee1bb4872888f20f10c3e20c8d5718c90b1e20c8c508553167409183c7020242a457241c1858e1e9a077c0ef003e07046db830f05523f3420881e31466346a187c0ef003e07046db8e450aee005c1878029083e0cc603990e913320c5e2628b65085e3fba187cdb71c8a32bc8a087c31cf24bf468d41c181de07048f88e4485533fc465741c181de394c00f81c11a36005c60c8117009207640f481f1070239441c292710406415a0e0ccaf03c6306468d8071089e006c4a28679022e408c86c87c3083a167c0968e791d3e1a0c0be8e5081df47c4077815704aa081c0e08cab02360c3c02c41c1803e0aa407781e302ae095410380171eb21f0c3e38e790f7e0c5c7248c11181e01c468b8955128a0de4227801b1f1e19e449b81ab035a391c01a812d08aa18140e09330862f3d64187c7c91d1a1f2c78d841d05250c1e38d88e685f30bb447441578412055a149c11b062d096608e89208387046c9338b34820316743968a2081df0aa40648ff10846005400f830708f6124c1988bbf00520124077869d0cf607a40f885bd1efe10bc2188409166206040088af702023ddc12c82930385096612a81ab06063f1c1878a77150609642f08a888203051c17c810081df082400a82a9009200a47f884230192007c183847b06622efc1aa8f7f085e10cc79c8f4720a639b40148409094e07c496a875701dd0d562118bbf0916005401783e107da06c40d68a3714924f9420d835510a22b7c45f933f25b212c452943318ae2167c7058e48860f0aa4211801507e610bc01484090942012478c8f4715be2afc9f28433019206b473783311f4e2bdc18381fe8553007c1548077074211ec00b820912aa40fc1be83911b650df61be8cab179e345a1d0c017207e01dc00b820912aa10742b683f3035a10bc4a281e318ea32ac627910125710aa67f883a108f6082400f83b11b7636cc270811700ae46c43e485711d1a4bb406b86fd04aa01cc82389551242132c15443b1874211ec104801f06fa042402b87c30f8e39e43ed80731a2e411c86f80b519250e861048073072b005420f83f70dee06b44aa4391842a045c267437d89c204442bb91ae86f339e41bc86831a2d0de62f888df1b350d360a28998846b1d4479b40efa3fe1982027c74d0f4d007e077801f1bf2013c67a90111bbd013e077801f136e08d46448419083a013a11acdf9002a033c11a834d207e37c21a6c015009207c40f48381072a37ea11acd9119ea112c7f8911b1be10636224911a803f03bc0c6801f046a06341a680ee846b0634077837d003f0de465e401d803a007c1b7823486fb03bc0c6801700e208244aa841d207e261c20c8cb5042a04f408d92b10f961f2478d8e8d062f4d2406b828b8b5a1a620c6c18d051603bc1be8e651c72104c69491d50896218418b8fc12046395a1bec18d01de0a2c009804903b207c4210912b180238f46878e991c761154302867b02fa0df493c418d802a0a2c0c68e65183201240f481f103b23fc472b8d290702398c1c2905704060854938811b0279063600a83a1009207a40f881d91fe23a641d88e59031a0e421d8c01527ca3fc4211838102fa396c121818d20d50e8600a8d2d074201221d3c7a9085e2cc21d0c1e903e23fc46908b4f070234ac1cac5f111020e4609e82150717415c1c2c4370b523d1a1c0c42308aa181433d817d1e8e0df67c48f3686f34abc69443559f4e00a435f88af0a0600a42598af71cde3722145c0ef051637141aa8e39082634a41b5d28123a90d56077828b06aa01dc18e8cbc86c710744c3435581de0a2c6e28ff11cae1604694829588964972145c0ef05160a541a6d12b19464abc687432f882601cc2108986852b03bc1458093041244ac71e8dab005210840398d0f089634247908e310f96229c0c98e3b008e04f411e801303b20132023c4210e5a011c1e083b702f90a2e077828b00ee082414a841d130e1064629844b1a123f3465a431d883a384a14acce5255e31e2145c0ef1fe20c7403986f703b208241458e991b8e)) (q (ReplayFast.packedGroup 6 0x358408f811506b10c4e90b87c30b4506ce208808322ba3582041c1571165017600f805d0366020c1958c550626339c20a82f28657020c189805d0366007c1958c7b0af6104c94b432b882a006c7028386862701740d98083003e039422383130729020e00f80e500ba06cc60c8083065d0c9e05a857b1371020e0098447064e310c2099205240e218433e82030fba3f042d68055263a2b8445982ff217e1194427808309490c4e903841306250c9e2ce8013019210840248bbf0736111c90282ff224d0c4e102831323050c6618c917e863715ec193426b8036375a11ac013084201242da8413154e29220d9c38500b905e6064859b023e3f3c9bf8edf04d63a020abc0c90b3625c45df839b1d0103fe4ff89fb0a86283203fc08b146d017600f805d00fe346c6db8137089e01cc5318d7102ae09541028301195e004c07f41579a3636dc9998bcb00cd03fe09b844f040a0e74246810f00ae00643e487fb02de02d4423407f80ba039400f8e530b3a346c1ed807f1ae2055c10182050072048c39683c70f4a0d9c8388b8301fe01ec9db41578276113c02b87c31cf2485c58e8067007217bc64c407f9a36113c60e807f195e01c400d8157025a0c04246820300720f1c43e4157995e047c27c926b0b3a307460c937f0346067c1e38f3b016a09541028115159e27f4208891b20e103d696a831a80ff004c60e8c190736012202ec1b300ba082402b87c71d4e0eca02ec1790366007c02e8dbb19664bf43e88fc11eb1017600f8179036601d407a80e502f20174101820704aa45fc17e92590e5a04847a5807f06ce0e0c0ad405d803e05e40d98235026e01d48c48f1b0b6a055c49a89551342187412a8fb1036a017211acdf718e906ce009801f01ca05e40d98d1f1b7604dc039820914c646246ba88a70326119472a9223126906ce00980730052108402690e901ea06cc0908255040e25540d6931483ef108401485990cf611540be88af1cd249e47c484bf0f4e08d445487908367108401484f9036647ec4e6852483674e9c49040f582aa03d449a40f18026119427c92230e8203c4007830303ee0cac32e92d5036505e60bc80e5003e0ec46598df71a3d0ec610480570f8e3a9c1d883b39d2a313a1d8c0710552095410480570f86485c08a83b1023e24821d8cdf718c505e6072801f02f2347c7ac87cb1e3608242da861d14ca1bf423d859b0a6e21147cc417981ca05e42da8209168a2d042ce888d14ca1044009847b0192012426a839b222505e60bc80e4873707a42ce811f09f249ac96a8f3b028e3b7a0bcc01300921674104839b02f2292c0d685b5156505e60af85070b16222c44a88bb02f10e6e572847b0b6a29920bcc20903b23d643e5881304a2089412b87b31e363a6412a839b0b6a3a4c0bc85f30d4617342f4413f8bea17cc54f40e5809e007c072813f1c56340c719413f81ca007c09f8d231c8a0ec49578cb68763112c1d880ef1b7e04dc1938e5d0826481442f8e7900ce088c5c18d3b00710ec622580c90842104c9029183137a21841c8cfc1011a01521c3d2af18f50d2e209907c864f0d2c926413f803e21bc072801f027e385c6db413f803e03947298d1b027e42e4657413f983a13841ed8c190026045c02a87c30f8e1f249ee88990fb63a346b885ef15d6119412a88b3009201e40f492d50906025c79d83030a360c9c09f4385a66a007a1c0cbaf10fe41f211ac7a9070e1e7a0bad057086e16a493c40e582ea44ac072417582ea039400f804f1a0638dc1c08d0d17fa004c210804903b207c474c8e3508aa181411a817c8703111c4e98b7c82eb039489580e5009e007c0ba8ca1255e34320bac4470ae62df2072c0e5009e007c0ba838500e6004c10480570f963c6c1c08c11181e36cc68b8137111a4df449a84111ba6391a1c2c0290412015c3e58f1b070239246088c0f111a16d49be841102f2391c48d88af0dfa0ec21c0c4e10412015c3e48e8d0f860f6c1be8899022e30f4241860c86fb16d477741758886389c104837d1b4e015c3e48e8d248205d412a437d9a163e6c22788b309c22fe45fd801307f24f747168d6108aa01fc7ae80eb1e92090c198d2d50091096664f8d0b25fa369a072c04f003e110c0388157274e248409480e51c4e32ac6fb8d1681cb3d643e48e8d04aa081c44083af175e17bc7168c9f1ffe3cbc0728fa8838b16d461e41ab822e0962027d1f1009d03be2b9857b1b7d013e0d580ef009e007c0e292951b7d071607781ab038a0cc400f41ab838a03bc0278c19003e340c72f8381088e11844308fc11cbe00544dd80490b3e0df401c8205035601621c0cd23002a15c402481d906fa00e410281c11cba277493841c1819215c420f802908aa22bc33d83811e8e12841e586dd237e0704473437d802a01246918c2f083e0f1c1838e5d045a07a41c2837d00aa2bac17f437d8f8639e45ed8aeb1af10c1e01488af0cf6128418341c581de013c1c8801f088e071401c837d08c221847e092b08763129c5c943a1840a015a0e2c39101de013c00f807107420df403888df106217bc0e243a78c962fcc0d143a1872a167c4cc4395998a4abc698439181de013c00f857306fb32dc9578d2286f30aac1224331883e00a400a857306610c5e18b81ca831715ec5be404f8412013c0c58029083e01cc87486f7072a) (q (ReplayFast.packedGroup 6 0x322c038812101ca2e146a840e58206047c340818e80ef37842ce8029082603940818077236e354203bc4210192047c08187cf1d55017600f8021008e37ac6818df2808f011c00f805d004226dc0808076810704dc5f5407780ee020c2cc91f1088e05fc2bd89988107020c074841d06b6384c64340e9883a384c63740838106111c1ad80e88107362c6c78c6f082a020a080c04700ba007c01089b700e6040400a8ff1208e143418b4101888e04042cc817f0af6072a0bfd2451b150406223850d17de03a2041c5b5173d011e0418047004226dc080812180e20aa2080c0210106007c02e8047136e340c64383c70b3e111c0388cf3170a353408e9191034602d40968419227503a69228ddc8107007c02e80470042020c4db40e595ca0394080408382fe020c067841f002a0f1c2cf80c900922efc1838215018307a41c54083819e0f1c223859f08420c1418392451bc63774270857301d101760238021003e01740418c851b1a2f3c678408380e6020c6c68cf114c6352c09080c0810736346f38e171bb636346f385770222411c67880b5026e05c4766902280bb008402389b7003e020c642807119e2006c02e82a91bcd01762cf844f078e2ac46a5811d00ba068a041c021008e26dc00f808303e6020c678841f09c20f1c5de80cf0b3e0c1c6f685f1022e408c3e193dd1132352c08e88ec8107020c0bfcae5020200a4072cb31085e10d43f440839bce07146ed405d825a25ba023c021136e007c023805d01ca020c0d981031fe205fc6c540838106017407281b3a3e2111c641913909dd020e02e8ff10105065e369840c810701740818cef0626020c6a440e580ba040c6ed913901ca36347f88c85247e1f0c73c92fd19e1039608192f11a960c4c678405d81ca0174081804f1b1e05fe3dd8a1c81cb03940678447020644e40278ddd09de321c6798103009e44e4014844700ae418457487cb03823c6c6fa908b0b5a175c2f08f7f1e32093c2178b3111f903966ed81031bce046c385913900b21f2474692ed08f61f0c73c87cb1e362ef40678cf101ca3214038909b0446107400b856d0b8a0fcc2d6842f08664ebc6f6891b0cc23d240fd87511b9606d489e817e81cb3f6478c4047804226dc00f804701ca4cd40818cf11b1a44e409b83131ffa0c046a58019190a363408780cf111a4d942088ded11e643a406681f681cb007c99a80e4831f10547f240e5803e008489c89b7008e015c3e38ea701ca3a5464240e5820633c41898d4b023e44e42ce802900ae1f2c78d8bbd019e16d4446937d14ca10446f6847b115e14dc250867b2531028e84a805680bb040c6f38d8d09c244e42bb81c2808f008400f9335008d013e89c84e10ae6070a023c1031bce046c89c805b0f923a345d74021803e013c072805d0042390471580471b5a15ec2238ef31c35011e71584470146063c6b38c19008e329490d845f10be39e48f28d10808f1cb42ce83c70f4a065c10180ad008e41c20cbcd67108a34420c7c59d0e5a05769c387e0814738ac01c86db014636b408787bb00b1028e36d80390146359c08280590f86232c68840a39c56111c04186db1c5613bc65240798b32300a010c01f009e01740108079014601dc08586db00ae07547e0857b10c231cc9528cde81d323ec41440a380f2008402e80e5009e007c03880e9031e028c6548d6b1a2a42347ac40a38246167439683c70346028c3d2839302b9063e0388447055232a468a8f590f8639e487c8f4a81d30084038805d009e01e4072801f0db603a40c78d6b1a2a0c4c6ec418f91be111c7ac82ff0f961f0c49088131cf2471c0c781eb0be21a0c5918cce831f1674302845504ea14c44d28f69114a3d244b982231146094c18a8cfc81d301c408f8921088e1b6c074414f914e064a074c11520c2106464840798042007c02780e500ba01e471740c18212248203ccc9f0412015c3e18e790f96229c5fc8d0b00e2096422781931f1e479484d859d1c5a04b46b082230c0a00f47a58fcf023e49ac00781a3063207ea010c079003e0174072804f018203a40ea80930af636c45c88047041236bc7ac85f10f961f0c7988813114e008466f40e98182039407482090246085417f89de81d3030403c801f088e03945be857101d103fe96a814e81d325c4091821515d6461c17e917f086e181c70c87e1065a003c734833c818303a4027805d0db601e400f80e500e6030407f8447039103fe049857b036636c466f8059084223cc45987cb1e06229c06681f7032636ba074c04f00ba01e4072801f0db603a407f844708c221847e08a7a81ff03a42b88013005222cc0648421137601240f881e905fe2bdc0cb84d508124cfc35a8489085e10d407f88af0a5e17547718085031e1e9434a82b90ec503fe2b8832b01fe0eb429c432b8052108456a43198c0a11543c583bb07963cec6aa91ff1fd903a636d8447039213e408f926b12e2004c2b888b3084203244dd804902ae2efc07481788107108404141b38af604546cc40c182aa030449a40f186323d2a03cc05d009e342c027805d01ca007c0d98da7026e113c5fc8073065608248c487c3114e39e4459819300ce01e47168223238618147a48b8303f6358407180f086573c846d341b3803e013c02e80e5041238bc5fd81b30656095409183c7042a44dc4ef432b8626) (ReplayFast.packedGroup 6 0x19c401f40c7840a4e22060c89b2691022e33b80430ce901fe102896680bb16440a4937f06063e8a01fc03f00ba0adc01f8043002601743b2900714ea085c2ca80b1071a06ec0b588ab037901462ff821920ad00fe0288ff100fe00fc02e8deb1be615fc14a8cf680ff01447f8805d00fe014401f8c19221a022c0608d2317de34a2060c01500920764886808b089611844338813018200e41028b708183005402481e903e2107c10a80c0811715fc2bc8e5680ff01447f8805d007e0144722811700fe346c8868e4b0aea138481191b10f8611ec9ee8fef270e35c203fc03f1c8a01743b280390e7a1c1c1cf81f6807f01447f88051002a26ec02e808b00a2108c03f868d002a4434024819503e207a401f87030e0a33cc0818ae9040603060a3838a807f005402487650182031c76b803e818f00540248029049e2adc07b819b02ba06b44f940c1802a0124014873d0206093c55b819b02ba06b40d88324811701fc02e8de70e0644346f4819511050206762849c80ff014403f805d0eca022c06087050e061d9410480808117014402e80c7011500fe21180c90eca07a401f8eeb02ea2efc26d84dd094e124c0f587370dd206f20bac03f0322066c0ae85c5035a06c439b86ef06c10576211801507ee40542568364818f1d94060c0c1054e06ba060c423018e005410a87c50092051c060408b80ba01443b280c901160a9c36f8dc88117017402887650e7a2b2489c87650e7a108c55685e1158600541448a5480ff014402e876500fe05740458cc902ea1a1439b4175842a1f1466487370d161a2419c415d80a201fc211801500ba1c0c6078c111a2e3d643e588a70326391c0148049115e07c425380e4811701fc104821514a901fe02e876504aa1c141cf825680a3014402e807f0116378467b80130896032488689bb009237e40ec85790826427c4d9408b80fe0574028805d0eca33bc009868d089644342108049150a07c40f4846110c23f04045805682bb01fc028805d2022104c8f78ea710c60ff48868cf48117080c0ae913880ff01fc60c805100ba004c0ba910d0842012471c81d903e2111c2bc8d1108c2219c4098179028e022c71f417980721b6c5b8417580fe3064028805d221a10840ba8d290826111c2bc8aa51c36166c85d4175802601240f481f1084222741018205007205760ba814785ee05f2072d1ff1705022e116827880ff0144045805d00fe44345bf8d0e80ff0324045807f00a20174009910d084201240ec81f11d32051c2cd80e5180238ec0be860508aa356487040e5841203920a3d10d089608240dc81c881eb09e423040e58af209da03fc0e500fe03d467e407f80a2039436d805d0eca01fc07ac0e50db601741cf80130092076451740e5a27208d4028408ba2560142040cd0100ff44344cb8ae880a3014402e8deb1bb601fc0408de70b36048c0648bbd0d1a1d9403b82ff0b6a004c616847b13d60a449ed4081822e120c38180810c2216d491b88928103045c381826926f21f24215939a80ff01740288deb04aa1c1489c8a511bb501de10a812309f24d7417e81a915d621f43038187109101460288d1b00a2039403b82091a16048c2cd829a80ef0144104837d1a15014602e910d00ee392c12c8e4500a201fc6b882ff236901fe0918c1d183213e48fb926b01e901468868e4b183a306412a820500a221146b8407780ba039488680c9005e01dc283859b024601fc1548183011501fe2cd807f0dfa057203fc1230b3608240648f5900fe1f0c7988f25034239e42f7812d05fa3e0403340778412443404080770e06390c4228d6c80ef0824210910d00523d643e18f310be201dc4578af720110206104910d01021c0c02b87cb114e064c7878e46810308247ac87cb1e623c6c215861d0b6a02047488e2680a3166c21080c900ba1d9408f814713d23efc028414789f2047c935842100ba1d940bc814723b20cc2072c05d04aa1c141cf910d0eca095c2cd80e50e0a081c1cf8765022a09d40f942578e7a4e9c0fbc1f71349022e7ac82ff0f86248473a81231c8643146b6407f81160d5c76c89b500fe277a045c9c314aa282c045834f14f107ce08a897b12aa2694490811f249d060e37f870504123d6417f87cb136227fc4ef88130eee27d4129825703060d0411482d5139e27c40f982f085670bb476742a98eca082417f89ff1416277c1ab835f13ea47d43b88a0c81cb09541cf8f590fea0d2417f87cb0f86039411188331e920bb4174429b8b6a028a13ac11f0eca27fc13a8a0b0eee1da44fa8a0d03061d7c9244275823e1d9413a825523ee458c506877113ea060c1a2924884eb047c3b2839f040e27d44ef818305f6492414d82b284b338ac8d18e4a849f282c0c88ab683ef2cac50541f3905a1f8c8bd41eb877e0ed416141d5820e46ac3f741c1889643620dac149023a068a02ed10d00b9053e0a787ca8367380442e417b9082457c0bd853111b105fe39487e08243112c9e741018696396202ec05d003d03a60bb90a081cb34746b992171c9901de68e8d731c8e4f74726405d8086011e00981770091008623d8bfe803f007c0108047136e01dc6c9805d01ca322c8f880839bd615ec67b80831bc103966f58d930af63fc46f080730b321084209898480ef011c01089b7003e01748f88deb0b3a111c67b8de100ee))))) (q (q (q (ReplayFast.packedGroup 6 0x51603781450b4219bc4cc41b18c1619bc20c801b22ce44c4830822303b2080c10593d9132e2a920cbc1971a02349410582c72711065e090841908be45a4830886110be058405a820b1f8239e46ce813d00aa03b41e6859f01ee4e620adc6d5032d039e073815b04ba06c48f8826a836308d409181b10ae21744247903f083a11145018ff90016169495442359a46395c5c28d7882b7084411a824b04d63d2c8bf93c1071e02a6054815a84d7348c72b826b1b7d092e97882112782088c0908d232546228a11ac2fd04224652073c0e702424c640fbc2ff00a906c60908fd081cf0484073825d24322892073c25d25e2425c4ee8a2481971c34950409b8136032c0d88c8301ce31740838c4b03ee317406782ce83ef32244658d4081cf010c6458c4b089607dc0738c6f0b0208cc125810281cf010c0fb8c8b0a0e23dc81080e7136d07de625844b03ed06c6065809b1906323422480cf189606c464583af020608d41258c5d059f14040a68c6e84974eac88d8c6e846b11240fbcb25191106c662581f7191208d463781b10a0231720d8c43f036108d60fb8c89019e05320fbc24b191907c600b8ac11f4e12bc1fa409b8136032c0f88cee835f3e9c0df419b8ce2007c3b2819a8137032c04d81f1035e336a09cc12d0381026e067823502720b3c04d81f6859f111c2b981f1060104e611a8071019e0bdc0ee81f705ee03ac067814d0036057c6fc8bc31bf62f1c6a783af09ca460408381030f861f1c0e08d97051639e48dd87bf025a04e44db857100ca0f1c46e81a5059e3dd217bc2f701d60bea180c35119950bee2b98e1b06ea24ca11ac2fb060208d404dc64102be026a180c4e10ae6010c0f88cf703863c3c08142fb80e2077417bc671063908d606781f7829a33d2075c44b01d5077600b90070b86085c2e381be819707dc065823503ba477462b8dff18f90776067823523ba0bdc62b414d83ba053217ccb2519790bde17b844b16490bde0a68cbe85e3006491942b798aa31ec2808c68846b033c11a4259843604741e182fd24b236841b0924301e508d612c82b705e2114c32082350b022bbc20e923303d200b41418e2303010bc615b864102990ade17892030469095e08e83c304220bf412b83610d7a0ada178c25905e242b410882350ae6314c633902304ba1f0c65e8e791cea4ed456981b705da2332178c259023a0f0c10882fd27820d8411c82e7846e03ce17e811d15d64d7414784370872195c60680f305ab003c20742b98ae632f215bc7370c1207fa154c0191cfd0a9e11190d4852b04bc4074259852a11243208258852b01bc2838d870256112414a82a7075e446c63842a7a23631ea14ac9210cda0bac92e425984b2325c32090231f82218492d814d19790a2e2248e1a851317fc9eb41f78d3e07da0f4c41d03d248ca12cc3af029a096213cc28b0c29097610985ff002e170c803825d19a909de1118fe303ea09d62198269883a3eea12ec25d0f990966592813c84af0474912414d883a114c91984a30b2a4a3455f800b005a41bc2ea83f50d2a10c47fd8565029a1d749dd913d1e8107f621f841d03f9093e85d8054849715cc11ac44924b908ce105818683ef07c40fb41fd88a62afc12540999bb2026409e41f38832112c5e841dd88ae07cc20e8abe8137006c2258419254a472c430885f22d249d47e08e7903ba4604031837b013608ca0fbc0cb23ba106400b81f71fe634aa0fbc41d24664a34016906f204637941fa41c38416070a073c57f0e06039a0f9c41d123611542ca84a3251a15a42e7913d209e4baa0f8d0d1204507ae09e8dd9094644ba0f4d28d005a41ba0e4cce7008633a20dec1d9104906e62708be6836317fc5b14165842607f2065c0cb02ca06c48118fc110c2477441a8ca6836306bc0b2c1650d3e31cc8118fc110c2177c6548c91089219048ab83af24ba496c2088ca50ae2328c33684530db2128c946802d233a41bc1734165822e01547e0886123ba05920d7d1411f821f620d4c4a31df9068647487c28197033c06591dd031a37fc68940cb9c4606840d48c7320463f0443085df19520f0c57e915724b6104465193bb03da032c36e937683531a7c0d0d1dd0436329c08b90230f86344c73c844b15da088c7f1925903f217bc17c8d6882cb329c9528d1281fb01ec27280fd2332224c82581651431066e04585a1069902be53a80130612119405792d521410646272885c8187187430c85ad08563d9c1fb40b3818602ae17680b2807f011c01f80ab210219c206bc11b040a01643e587c91e363a3406b4187910210ac0e140d782364d2479f80d6830722cc1818af682f31c348ea4157a21a37e20a8cb4b02934184075c44919f102ae055803e808f011c01f801301d502b602180ac81d705240754121888e0482056c4410e52167413d82211792495c3f480ad20e213dc27a8bf10f461b3c93040ab884202aa07fc205041200e2055c455116600a413d88af24f202ac3288f4901fe0c0c0a840ff80521154734801301fd03ae13d80eb0115052604588b302a210840ab40eb8ce211042ff8217200e08bc82b884b048a17042dd82bf05563f243f490c2808f03ac023814901d700fc021844308aa108453792790ca222cc7ae8f4901d62bda07ac57901e905d6104814f00ad05ae8958bf5240d057673d8f648293) (ReplayFast.packedGroup 6 0xf1c2cf81ed01d604e20dac41508ce040c0218af51be904e620a9284809f017c0068071036a013c1e381e7027233da0f3c04f078e10542cf81e7023a05140f6c46719e5079e20a86a721a5013e20a93752022040c679804f19e906d6006805f00e210542cb81e7078e06d49ba84a3082a07b489793bf025a137c2338bc11a9907b620a8467264237d20a2c1a3028a069a0f3c00d00be10549ba841517a640448c2408d8cda1ca48fc85990c76437428a85330b4e44d202fc05f001a10540f38009008604840f6808d041a08c467492ef0af621847838fc1040601544ed810f0e6a341a118c4150012083402181211ef230c42d6886110ce161c7e0886b040601548fc89db0e6a08c40848ceb19ba1d1419442318af62f5a106c043024210546728d2b186221842c38fc1040601544ed810f0e6a04f2046c043082a20bc101833707ca0f9c2d691f9041a0b4c046913e841b30c4430839120fd07b620a800900860484220845f2306218423d8fc1210a0152073c44101cd079e02f800d082a414400441c7819621b43a390ea83634c6c430418f9a0a21b42518f01137e44f20a0c4a90d4218048f34063889610547538ef110c64b2c0c7405fa3ba003402f90a3082a0024692844b224a018a09cc44b082a460c83f92850ae202360468f0480bf112409c800d082a0f6c004805f18623de42d885b710c2219c2c391831f82229c02a81b12286460408d847d0a22142c41185f7041a201c40288550fe2202c36486cb053e0a8415186cd028219345f582308363105461888611f8201542249183001206c417f91c124c634020d8c08d20fd051609680b513a104e69d1800c8137403c22a843d0c0a3d7427b81c6801b003409c8c83002e04e4006809b190e40fc6414139801a04e40a28cef089606c20ebc5ff200e3a741174145827200346f1809b1bba33bc038814520ea37820a2ccef1bc611245db80cf0482472c27781451b16088c1019139016a166c0fd81f90246069c2198607068a0faa0e3c4f51f923e9c0e34139a3e204e20e0c12324bd04e6006809b19e6112c09c81b189de3d5c8e54139801a026c6798139036207746f941b1889613bc8e59333227104e60678d4d027205345c28df0827335340eb8d8f025e4b4a006c00d0272033c04d8ca123ba06c20dfd0fd10da2f4c00c812d05fe07020d8cca715fa06c40df8c7302120ccc5a68ca8837f329c10e8441089241442ff900714ea328c83881bf02461cd45b680f3125e43fc13182ff195222ac53641bf9922454408a8bab2266386a0bfc44115d221142b8857918c205fc65441b1989a329c22481b118e63c840848e1b0f863f042bd8e7910c2328c8ea886d055243f20d8cca5041e2bf40d8820b19220f0c0798e2318c20bfc86387c31f82232c4308ca323aa43f4005802d0056439489e9289047e4dda0d8c20f0be2112402b8b4b15d23cc43e585710dfa3c6c453908b0bae19241118fe326e210cc21c8607272906161058b468273033c006809b23e204e20c0cb59197d03ce1079243023e01dc1e1925905fa0afc0794139a3ba04e412e8cb68273314465c85f10892060463b81091e42386c3e58571061e229c65a841d246623c400c8138830332e43058b0b002e083c0d8924303024d749d583c3023a096412b82fd24b233248a78361030a08dc131884f05ba1e9a0c0c01716163254974820b2712225c20885ad037e0fd40f381ed085e06020d8cc6505fe431c3e188cb029a32d2006d1dd0019067e22483331c3615ec71e40e78e5219b4144400d81ce026c006806f033e06c49b58cde836309040cf84491b521064563927509de218442f81d904063f0473c805515da03dc11190071fc609cc137843308723acc337419f9c6a344c6d7819f02124b4a0cfc12d026e21b471d40cb8b1a4a2a006c09b01ce06c40068d13089610642cd80cb1c120f0c94240cb9a26112c065400d819e026c07381b10b3600340cf8ac710c23f0402a82ff022a14f467e419f8b36087458f805501ee206c13580330832006c224915722d24a1442f80b504da39e473f819e84d72f4c17f400d88320032031d05d15d90036224906122ae21847e08055001a2cf4688820b19fa01dc17f400da2ae21847e0805510be39e4224801b24ea07645768063044604b4224906104063f8c303824b001a3f3c17f424ba3fa1f320cbc3c3032d06c66868e35089613bc563886110be3f0473c805515da088c8038e330416380c92c86a681cf06c40734241883208d60b091d483cb003c8bf41bd89e610f4229824119a612a416a8ada8363033c00b8453083a48cc9468abf005a00ac0f485a90f9a07947f14145883245a2073c09b019e051407340a99e9645fc11c80a8828b033c8f88144832f084443e41458c1604840cb81451a424a4c67181b11a4e15e470d825705fd06c61e284ef04060b1c711845f10c23f0402a80f7046a0bfa079c0f306c105160cb860b024206c40a281bd04060f0c305866f0832006c93a916727d24a120dec3c300ae2ba43e587c31e3639e45768223037a396472d93250ed21ddc1088a470de207ea0dec60b0af2479412b8d7c8363065c09083c50362080c125806f0832472c0de927484970f142cf8419250908d692c82fd05ce0d820d8c12109dd065e20e8197036234046928faf135d06c630581210362)) (q (ReplayFast.packedGroup 6 0x1cd45e48cbf088e00849ad40ad815a19d20a8c0430142048402f8c9b040a052644e8c5681d7104c02180a101d6048606580830e6a026420880cb0246017c123860b0082010c10c8ef9005a056c2cd90908133455c5c793888107032c02f84130892091c04180c720a2022c04c402d8bfe00b40ff90271435032e20980cb22ae034e4308fc11f960152065c4130142455c4308fc125d20152050c04f082a010c05080cb024208140698d0724c6473c77c41218086414409085868197091c20a80430892455c9c4835d10c2080c2d689db0e5e1cd42ff81fb109640e2050c04f082a010c05080cb1fba034e20a844b23aa1b8442f82492609032e20a80431696428c69240a1882a455c530938910c208147e080551f9610542338d0080bf018c050805f009e0034065814902c20544209928101a5058639a821f02c2104c02189db10c24bbc8ab8cbe82c31cd410f8413008631f44ed8e2082a34db463d40cb80c6028402f804f001a033c0a480cb001210440ac81e50db1032e10f80cb0e6a0564208804313b6316c4308c3118fa4da4663414980c6017c027800d08260024021846718ee04240b14145857232da06ac44b088e314a031c0a100be013c006806324c603540a280691626065a06acbd310de0582031c00d009e017c050806323ba104c00481230e6a2f2410f881b0826048406a89db10c10356618845d197e15e466340638142017c06a804f001a104c03180eb88ce32e2031c06306a630c2050c1790141034e0699146814303ac05084f902a2017c027800d029206340c7813d0af6326c22493eb1c35063e006804f0292017c0a880eb014213e40c682ef09f22eac0c78195197e02246634195821e0cd20c7cc5706da31620c6cc7d18f24c8463d8c7d089231c45d58c4918fe15e43a282da819711045b185fb08a6032c47982af0da22ee20bcd1dd00bd058e19a8cb918ae4f0c63e415181d6028427c805f009e00341f0815114b6010c2208c9b13b2166c0ca4151801a013c02f841302a105860348cbc82a32bd40bc8f6e814303ac02f804f001a104c050820f001211042ff8fe7259a18f20a4c05f001a0bbc82880eb801a017c07582ee828b01a465b40eb809e0034209804325d203aa09cc0550f923a346168b810a3503ae98983352715018e63582ff0669017e027805f1916018c006405f809e03ac643805f18de00341f08043191a112409c8c89242605062bd8f0725de080c43081f3224d04e602780eb20a2321a075c04f00be31bc00691410f8e3a9c0758c8d008647bc64540eb809e017c0c68c6e80bf0034027805f1916018e8088c4a80bf017c027800d07c2484c0278043191a112400680631912020c4db91570af21d1414588671e0e3a6c8c180f710d6080c2d6847b065206d2041c72908be2e3c8304063888213cc2c8819480bf013c02f8c89009e340c643405f809e00340218c8d190e2f4c8338c5c809f017c00683e1036203ac12b8083001a017c0d880eb04ae018c027924504ae26dc6fc85790642095c20a845f10be39e4101835d0b5a33dc6fc91e501da1b846a8812d114103ae027858d001a017c0d88063136e03ac09c808b039616148088cda8273105467b8d93089605842c2920e81d7013c2c884f300be003420a80eb08f648f44218e7523062f4c7fd8425089604b47a68cca81d7017c038804f09e6164407584570ea6341403180cf0946032c04589bf031e263c89e88ab120e023c4b440eb809e1644279805f00c6003420a80eb2306117c23d88611f82015407b85371ff61d1c0654083a48a020a081c671003d018e02f800d0362018c03a8765009e10541f0813904ae007c8c1845f06ba161c23d88611f82015407b8103061a1cb429b87990f121e74041861312fe26b41d489a88107364c0418df88273013c0bd806300be00340d8841501d604e423d923d26263a9c431920f03da058c6ca93211b25040e0819139021e364a09cc04f0b1e003402f81b100c6105409c85370e5a05040a882352272364a09cc00d00be03ac09c414183ce0522031c04f0b3a1d9402f800d03621054038806304ae007c8c1845f08f621845728fc1041a1e540a0814503ce161a106c537028303dc02a4063801a017c038804f028211ec0bd923d1d4e218c20a931301ee018c0f6d15719f10506027805f03620504338817b89462ed20a0c05f009e00342ce80cf02f61c9438c81ed08ae2ed43a789c7028107b6006805f009e06c457284f30b3a1054075845f02a2217c7fd911703cd05ee279859d082a14dc29980f7086605ec075912883cf44e467b41b180be010c0d881e7009e00341f081ed0e52010c20a845f171e054209cc0f7027107ce4ed810f0e6a040a0f6c20d136d06d66d18102836341440274195a72e3882027c05f009e00348518d8f048233ca027c05f009e26dc0da8195001a10540d88df1088e483c4308ef107ce07b411889b68363017c02789b7036a0654006823f04ae483c0f981b084af112c2238cf483e710541ed8321241e21847e08ef100aa0f9c28588230c1e07cc67b423f801a017c02789b7036a08c61f08043041b19d404e41ed8b6a37ca0dac05f001a06d40f68df5008637cc8088cf283db2f4c6a6841506a6455a0f3c449088e37ea0dad0a3001904e602a8fc110c24c22027c04f0086017c0068415036a) (q (ReplayFast.packedGroup 6 0xbfa03bc021005a064c006403ba3e200ec00e809100ee026406a40918076111c00e80ad013232d400b8117012102b601d801d01aa00ec225801d24663144624800b0222024601d8427084a0084006802d04120a7201dc41d1f9a0084006802d04120074123860b021a01c403b809919821d9400f827b015a314465a884518ca0084006802d1eb21f0c73c803b08aa107455f891b002e034c21880eb01be038c7a4809104864d52071c0e30606004489e802b1ed5037e01d812d01be3ea48ed40eb8c0a115455f864b24d605f48ff8e0e81a7005c22a841d157e3d741348f6d07e902b600e810d00ee026401d802d0042003420e85731eb21f2c3e48f1b1d1a02b46338f0f052604f2056c021001a00b4086857300ee026400e8f590f923a343e18e750f963c6c01d860519821d94629841d0412075409680ad052607aa056c2b315a5026601d8021001a00b4104801d029a48cc5e98ae3161222245738019036e39ec21440778ae200ec22a841d157e007404980eb01321d3c91984a3251a0b0400587df0b9e10c4925403b803a00ec224807680770084006802d041202b4069803b02423514222403b883a0074010800d005a00ec0a640d3815a10740698fcd004200340168209003a02640658c491a123142056c0d3003a00840068247005a182c58b814518fa0534056414581a60084006802d04120074684857b030232e2090c021001a00b4069801d048e182c6608765020502b60568cbe81a70084006802d0412007489180d2821b00840068b7d0059023e04780d3015b15e4081408f90ce217c453808e81371074876408f9cf2234a01dc0cb15c500760478021001a00b41048f590f8e3f043df886103c6106451892af1e5e3d7c563803b05a22cec59b801c811f00840068247005a182c0f1841900e21074709893f04f619c40458679126e073c48d87651f9a05f475489ed1e2e0b7c4818965131225dc96c808f1172260c40b84930fca0b344c5830d1b96258a041c17d055a3daa027c4fb062100b60418021001a00b40278c5516263294020824700e2026c6618671045a02b400f8961197a1d943a28322815b020c279845300420034016804f194a403c1238071087a315458980410c8208b43388961037a195c21d4083805a013c65b8c55089602b466182f900420034016804f18aa112c6528041029a31ec15b80831a1102b6016804f196e408c7e088610f8639e4016804f0042003462a8ca51d0a493400c9233028900b60168043009e0084006824703ba41440218021001a091c6268ca719460c6c639821702fe081464880ad1dcd03fe10b85ff08823be431e872f161900b6021804f00420034123802d03ba00840068043189a329c6508ca3045a496c5d9912318c208149318c90805b114c0218021001a091c10b8a75200e00b41c4812081a7118492680778896315a03ac3792185017e2b985811b55013e02f804f00420034020807500ee026c9578b5480ef106403b40839e1e03fa03bc04f0042003403b92af1a523fcc691407780ea0084006824700e2017c20c8247083a128c94689870116194432782c1225e2e0c7bd407588320084006804f048e19c4038836300bf013c010800d255e3442027c05f009d018e0f1911c80bf0084957800c809f010c010800d048e077401080431a260084021800d08322b1c0698cfd018e344a010c05f089601d4922805f0896013c0318021198648144308f0f1f82431c634407580ea017c225802102d501d60bc805f009e018c01090111985017e010804f00be44ac62a404f809e4abc0278075082a4bda03ac04f048e00840418075082a018c0e48d2f021a0524694807725dd052612384a30b1a2ed4698808b1d8504360e48415021a348a041c415009e4bdc010804f00c634bc0a48d29088e105422f88611f82020c02a8f0f25bd0526010804f048e018c69790a31a461644682853f16aa3064038886d0946052c5da89bf011644f416181e3133226544838945013e127416c8f1705be21d44b489a312f622fc96d40cb8db24a3400c85c91d0a43bc17140a1801e006473f8f2881330c3c9018cb480c7017c04c806308920f6c05085f11f263d645be84110f961f0c45391bb09be053c2248c490b0a15ec62c8c5305823b8494640a18042017c04c8063089231ec62a911b045a32dc0508c690826418480993c701fd028690a812f02b902660318415009e455c03bc8611f823c8455540638042018c1238071013202840a4850702be112406581510196047c4b880211626166c03b822d01fe00e402b83490f860e5c73c827103450526010806301320284283815f0892032c0a48151841217c47ac8b7d1e621f2c3e188a71cf223141bf8f648293032c116802118d20bfc863807b1f823bec4308cbd037e455a065c0210892491462a40a1814225c453084150892020c7c98b5500ed028620a915710c23f045308415089201547c992de8133018c01080990892104c0108f932306120c65b4099882a29848ab88611f823d64127408381fe161a010c0a1008600840418c7d0196326c04c8cbf18ae298c9318c6a8133414404c40cb80be081402180a10106052204cc021008602840418c7d197245047e088612416315a041c0cb01061cd4209809882434b0499440eb9f1a0bac0b440218142010c09080eb02a2) (ReplayFast.packedGroup 6 0x7402f808719dd010602f800d0082104c8868421008e02b466d82f319e9011e00e800d1fbe011a020c00d0026017c040860b0082007459e8cef03de2d348868049012204240cf405f801a004c040860b0082010c0468247007e01cc02f8099200e03ac058884b0b5a091408482bf1d46432a04cc0a700bf00340468247007e017c2258081008600740e692071b5d023602f80810086003404f815f0052443421090e9016a029c0468099021201543e387c91d4e1fec7088100811b027c053800d221a017c2258081008602346fd8413028102360408441013e029c006910d00be182c0208043043a023473384131f2a1252053c05f0102010c065409f80be0204021800d0052443421080a7013e40040718dcf1b81027e0408043013e0032071c0810882017c225860b0082010c006821d2002023407182d308264bd2053c05f001a004c0408043003a029c6f1409f807e3652043c00d00d6027a02fc08700be3de42d680eb801a004c040804301d101e67e0805501ee057c04089db045e368c394861f1ce642d202fc05f01d6021c0408441001a004c3058041008629d4803821703ae02c442581bb050a03bc1228b6d068e0afc03c808a81df003400980810086401c058884b00e9021e056805f010e03ae0759127003a003441a8f09221a38c2043c05f0102182c0208441043a0234043844b252103ae0af801d191d038e040821d1fc20032056c00d15ae49ea02fc00d0026020402180d5005210840758081043a00345c6800d01aa112c040860b008200745ca80e3221a10846d580ad1b6203bc5a6805f1b5103be00680d5084200a40098081008603ae03981770099017e00e805e81c7417404040df84c6401a06ac01d001a401402340d38b5a4e0a04fcc9d0019026604080430b0215ec72c409382be14349484087803a00342bd8585221a38f2042cad10131017e02f925c8103003404080850126027c2098086813f024c042841306d5024e0068093048e00fc0428081039a22746734093810a027c040800d012633dc209844b02123c14886857b1bf1033609790d8813f024c006815f0052108404f4093810a0bbc04940ad81ea0032052c595231d024e040800d007e364a042c081003a00340428247007e36b488692951c71021600e8081001a344401480851b5a443421080ad1c710216040801d001a40146f04081810a02041438f20810b02040498085014a44ac66d40a5a6da0202049c01d001a01a40234081812602140068247007e007466f910d1a1e02040c54093810a0034210910d003a33bc68780811fbe4a4c66f4091803a337a042c44b248a00340098085048e00fc039809304120074014910d084243a4026815b019a03140ec92d51d32029411e80d3012203947f440d3810a00340098029048e00fc0398421009a076400e8209012644340ad90e9019a031496a8e99014a08f4338810b1c1102966d58daf108a47fc88f8bc481230244042c44b248a0214006803f005200746c5910d084202b46ef409fa1d200340f78013003a083c459824b0042029404f40cb82be0034014801d221a108471d80ad864e43a2053c01d001a029c6d74085801a07bc009801d041e49ec45981bb04961084740905b0d36181c0628084814f01ac4dd409f8d36181c042caeb01090266322833f0aa5020600e8f268073120c07e402d89224cba010c1ef002649ec1078b88803b026400e802d0072003401f80210086339c6948ff1088e446c6914039801a107c04c803f005200840498073115e43a405380810dee0b940ec809f02b600b4021823d01ca00e2040c099001a00fc010802d0896010c7f88dbf221a020204fc00d083e008422a8099007e00b40218d931fe237cc088854f02ad00b60068021013200fc0398029083e22bc82380a70dee0b940ad809301ca003404c803f208e44e437b8ff1005a361c09581ad121d02668ee8021801a3fc4010408f823a4fb203bd2591cfa3faa010c02121020032010c01d00ee0082040cdc501de497203bc00d007b00a478f803e804300840068093083e00a4874802d0077083c0f7841f0052056c00a81bb20b6332401d82751f4d00ee20f802902b62f7c0fd8239183641a412d8726805b00a420f9036804301cc0cd401da21a0036010801d00762bec016800d048e01dc0478c4d089601c410480ad18e602640408ca30af232a401e884520c23184208811f01d50206010803b003a02b4639800d048e01c4047807715f62bf429f8d05094621b40bd89bf0296022c89e82c3132a241c162901b013e0202056c08f00ee00ec00e802101321614654817b0af6328a04cc03b00420074016800d189a02462258b7c811f008400e803b005a0034123860b194e11240488ca3011e3132048c021001a00ec00e8ca7189a08b403b802d10da032c0968411202501de010801d00762bec57e8ca100ee15c42b985810afe328c6398ca909460244653874f225e41144df8569029613ec89e8f3b05861b7426b877d0f450246010801d00763134225800d194201dc2c08c730ae6328c5e98c6109ca00b41fc80cb10be2d8203bc03b00420074650802d001a3134225846110ce217c4538077194e02446518209030e4f746488f0f18c10246010803b003a0034626802d0896118443388a700ee329c4308fc10c16110c1048059219a)))) (q (q (ReplayFast.packedGroup 6 0xfcc335842f02663e6a0bdcbd901a905de011810908460054021817702f606d40f0d0230f961f2478d8e8d1e1e05f60ff820b0e16030a0bdc023002a108c70a847b07e610bc66b417780463fc40848423031a061c1068eb500aa00643e18e7914de246c890822321d212cc8348fef0866383a0add1f10045014e029912e82a73c3c89c413f9f6a10ac15e413390b239e462f85ef026502f60888d84816f027c05689e7014d014e8f0903b02a5008e0218053004605aa052c8871161008e09f802302f6014c2ca853f003600bc0bb815b23ba065c0388f5904121f2c3e388130f7e078c51882c1006a09441cb836f082202d405b80bd044a128c052817d054a29144a04183825a3bd209fc0530046006c0b080bb1e4204fc3e3417b80a6058c227817b0046014c00d802f170a04048ee819700e23d6410481e314621f0c3e388b1072e181473c87bf044603b401a812d016a28ac0d281ff0ae2166c119816882f7008c029801b02c6058405d92fd0fa604fe3df803503c60ab2029c17b0046006c029841710ee00240d1819f03c609ac847405382f6008c01781b5089e04fc20b8b8508ce002407a818f00e2067c2cd84f9023e3f940f18fc1272e3c4402b843300a504fe0da813f034505ee011818302f601a420b888d21a63f5c89c417b803637dc20b887702f5060e0c1802303c201a41698e1d1bee064a0f0c183004607840c08e1f030d07860c180231bee105c0f0804d1d122d7408541e19d12048408583810565060e0118df7005e060c0bd806900e2050422781c58b363a5420b90d31de203dc7f241838036105c43b417ba602048209fc4171d1104ce22781370aee13842a8912081f3061c37a80d4812701ec07c9208809b09641364023a3ba01340db81790046024c0e280ac812706dc04c8f590f963c6c104817901262f4c43680c7025a3a4c2158f4e8127166c0db8179013208240bf8845018e047c14d4023a3ba01340db817901323d6430287c91d1a1f1c3ed87c31cea027c01180ad088633fc1448fff02fe13fc0634023813e04240db8099041201c4011817b014e022c1d291a88047027c08481b701323d643e58f1b0f8639d473c8209012608d40bf8249089e3ad409b80f10266008c03381ff045208f40f085b51d26200409f8c2c809b013401f8029084243a448d8a6f08aa39a460c8182809b004c01f80730052108402681d914de43a448d84551cd20b6c7ac82090f96204c128888903050b6e537803f00521084874891b08aa39a43468183830641a216cc5b50071090e78781fe83071814121818304010b56382870b03150b4e0b18df702810b3e2f2861c859b064c174818a858f08540ff42c5807e0262161c03f02fd039698e80e485833d640f18fc323a10af638186148573073409042b781de298c0a74189a2f2062215acf43084a4362159cbcd03fd0ab68ee8196855304840ba81a28547064c0588a6320a2050212dc95104b6252a12cc12f04b103a600b85c301d102a605490d4807749ec12390a503de00ec6e442a1a4b207fa14fc20b03fd0a7657581fe8067091c067900701ce098c0194075802617fc10b8a75200e415c1c48074827704ec21690c5000a40620f8c6d503e1062600b818881bb1b9406e402d8b3200b2145c2171469011629f80448513120c2aa42879db61d6c37985328343041c0d09180850b0bfc0bf80c7085a04ec470427d875e07fa139c19302ea063a138c09902ea06da06ec5ff0426286c5ef80dc84db1edc0c0425ba35a0e0c8d34259826e038a12bc2bd0baa474a057c8b314ea0c0c0574255856a3dfa006c00d04f9093e00683f0849700349d34249801a2ca2120c00d23ad08fe0068b74846b003457f4231801a2c02117c00d1ca1087e0068b04843b00345bc4219801a3072106c00d182107fe006825483f7003460a41f3801a304a0f6c00d1b7107ae0068c2683cf003461041e5801a2d0a0ebc00d172d07560068b9a839f003461441cb801a308a0e4c00d182d06fe0068b9c837b00345a241b7801a32ba0dac00d1c9506c60068e52834700346db419f801a37aa0cdc00d0835065e0068dda832b00346f64193801a379a0c7c00d1c8906360068c0e831700347244187801a390a0c0c00d1b6905fe0068cac82f3003464f4177801a2fda0b5c00d1c5505a60068e2682c700347144161801a369a0aec00d1a15056e0068bf882af00345fd4151801a38b20a7c00d1c99052e0068cb0829300347234145801a39520a0c00d1bd104860068d8c821b00346dd410b801a36ca080c00d1ac103f60068cd081eb00346b840ef801a35ca075c00d16ed038e0068d6e81ab00346b640cb801a35d2063c00d18c502c60068d4a815b003465540a7801a32ca04fc00d18e902660068c84812700345814091801a3472046c00d19c1021e0068d188103003468b4079801a2d0202fc00d167d01460068c4e8093003468d4047801a347a020c00d19e1007622984f30875003600e805f008202040218d130826182c00680d5039244341798d2a8083112402f8081008600340208247007e01cc0238413240e30c47bc80c72306080c0e688610b5a11ec5f280791a02004c0288f3c808f017c00e800d19be44349498d0e8083112402f800d0082035488680470126336a023c0ad0082112402f801d1a1a011c88d8090808f) (ReplayFast.packedGroup 6 0x45c241821f0066210c43d83e90a36145c2d686fd0e0e15d46158bf103fe05fc14183d101b900ce00a8e750066031c5e9919f02fd00ce08b88ee8057003c01281170906005401980c709ca00aa019cbd302fe1384015c2130271009600a80ad0b3600541f0821f0822003c12380cf042617fc073905117be029c04e8fe31fa600cc1308239227a3d4c0d381a5023e14847868c0d0d0e466a007c2c5004a17fc00782ff022a0a72007c025200e0f84011884b048a0aac15f82170bfe415c482800f045a005422880550f8639e40328001005602b42cd905101fe0b0c84888cb023e031a015c0550f8e1f6c2418c3d01a6025a012c3e10046003200ad005007d003e0078015200a0b1200fd10d029d00561f080230295003e1f08023048e00fc0a5400d807e09c40a5400b8086003460c800b00460534021800d036a003c07a800b00462e1401e81b6801b003c011800b001a007c01581ff041629ec3e48e8d0f8639d473c8015025226342ca84570086009401b870b09ca146c23d804b0036477403889190e7a06243a781831261012e011800b001a007c118814c8057008c005800d003e00ac070814c8057008c0058015001a00940158037831a0532015c4e501650096011800b001a003c075814c803f00fc2a4804a801b0054007800b0046007c0ff8129041600340128a7b0f8639d4105802b02fe061c3858ad305da18148ee82010282088c0524025931a07fc02180c9007e01ac2118f1f00a6009439e82d513c609948f1819c801b007c0ff820b002a003c09480e301aa003438580371d21014e812803e806f07fc0078015089e082c4c6800b004600f406380371162151c11191dd1e9201c4452892680572e140298844803f003c0058023007a007c005802b0412014c5c2809a80a708248ee82c4805700540078a7b108a1f0c0c38e7501562b4a00fc0e3018e007c10491dd0161007e53d87c31cf22e1c84d40158046354c011848f0016166c7f8800f002a07fc1058a7b0f963c6c0158023003e10f48078a3d0b5a16f47e4912d0a65005600780231fe200ac00f848f087a002c2e881230e420052015c21f043a2e140e4401f81c207ec42280ea802b402c27a8ac0801f002c5e9800b23ba00fc038802325e2010c00781b5043230640c7819f036e113c08b902303c6006c8dc87c30f8e1f24847812d1cf21efc7468411213600d411180b51236181451581ff1e92046418180830361003e00591dd007e01c401192f100860054007802b0eca167c00f827b00fa109c440841d00a607fa03ec605007e408c3e48e8d0f8639e43e588331e3601c401188a31f1e088c0968a2b03fe44e41258f490e16220430e82ed085616b419d851b072e11ec0d280b5159e10442b6405388aa2afc48d859f023a0f1c1d3402b807e01c4045801f0e0626940d5873c801f005400d800b23ba00fc038802325e2061c0c98153001e3d6451881e30b3e1f0c3e383971cf21efc0768f910069005600591dd007e008c97882c5015a3d643e587c91e363a3420e82930485003e01f800f030e064c0a9844f1eb222c43e582231066181451581ff04963d2417682cc801f05fc05680a709c2045c3818af88017477400a80230086070c007802b034607540eb8121178a027c0e6801b1eb21f2c3e187c70f923c6c73c8e750f7e3a3420e923316b2002c08581e3020e3cbc51880c301ae00d4112822905a21c0c03e83d88057003c0218015004600ac07a812f16b2203c0c7402b801e005401180b701b2279c01592330946002c02940d9816e003c0e180150046056c099817b025e468408687c3084a39e473a80d91cd502de00791dd002a008c058812f01f605da007d1dd00e6010c00a8023001e068c09090f3039a107491984a30216002c77e808b01ae0b1c4aa400fa3ba01cc0218015004602dc0cf80f12466128c0c7800f1dfa450408881b101161f242c183a512421fec4cc897b02e63bdc0968d3c816f00548ee8023031604fc4f381a90057082428381c323ba01cc00a802303d602dc0e7841d2466002c015808b03c6255406b8945035a03940ff413f8222450420e923309461f2c3e4800b1dfa3c6c74689b7220e3cfc09f418b83860054011817b03c23d6410487cb1026128c5ac8efd03c647ac0c540f181e200520f0d1dd002a03c40c941c3a21a005206cc2231ea203620bdcb59015905de7a184250219056e5ac80d4826703dc07d80d5087a2e2a086c2f121b103c68798022813747740a04037889e0c4c8dc80c6802b005404d809f03022e145e280370496045c078810a806f010c04d81a30302113c00a809f003601bc02a90d90f923a340ad810b09c2233c0868133025607fc38581c3124a151c493877f006d04ce04d8181002a027c5c28f0f1789026e00a809b009a04cc0bf80e30212006c15a4133889e042479091b90f8639d4124409b802a010c011809b02fe06d4084801b017621dc02a84110f961f1c78d87bf006a3f340c38f0f03fe082c38582ce8137008c09990230f86115404d4133802a04dc2278023021246e41aa80ac802b010c0998181034600540268bc5203e08248ee8120802b04cc0118ff10216045c02181a3084600540f0413380463fc4211801502ee013409980e3101e061a099c155024e0424026890b00e62384011817b0aee38544e5847b0b42)) (q (ReplayFast.packedGroup 6 0x26004800b001a00943e18e79003602ec0f686830241006e00a8009004a1f0c73c80230f8e1efc00d90fa8047008c3418196804b002400680571e420ae2004c009002a00340b0801b0046114400e8101017604240ab8247019e00bc037800b004a088c82e816b10ee17c41078fe324b23c842089243086e10e430381ff0f96095c1058f1b251200b2012c4511796228a004c01b0016003420b800910ee07b4228905d004900b6107826f03f200b41a1890e805b083c7f1890f120209bc219812b1dca0b8401686170b5a2c3200ec1090199005600e8015001603a200ec25d002b002c006801d006e08bc0d1821908a23c8414a87c301ea39e4029819f007606dc60388a3036a088c00a81f48077068c029803b033d014e005822f0d0608b40db804ba24200f688681b4806f007408b800b001a00dc0f68f210f961f1c3e48f1b0f7e3a3401e814b2506012c0ff820b0e16104400b80c28097002c00681ed052a03bc01e814b180e053c00a8f210f8e1efc05d801b006a07640e581e70096080c00b8cc9035d012e025800b042200340f68f210f8e1efc01e814b0176006c01a81d9180e053c03787c91d1a1f0c73c8053028a4e4c215937880a70f142c9826f12a2254c11181671cd5012e005800d03da3c843e387bf007a052c05d801b006a078c0ca403d801600340f6829501de3c843e1803d00e6002c211910d04aa0da40a7403d807a002c00681ed1e421f0c73c910d029e44840dc82230bde433a01ec00b001a07b479087c91d1a07fc920801e806f007413e801d006e00ec81187c70f7e1f0c73c85f108a200f42dc81b900960a9c451806505e205fa025c00d00de002c06382110036228c05d8223006a07641b8403d801a408c3e18e791ec601bc22881170a0e00f40938bc511b6064201bc00d055200dc2f890230f8606e40ba910d028100de00690230f8639e42f882a90b7200dc22882711146088c1d782a0807b027c15388a2806f05d4058401d801600348f88149021611441398f210f8639e401d80ad25fa228c0c3822303d2018a00ac48b24690036005803d003a088c0069007045d003600a803d0016005c00e8223001a014c3e587c91e363a3402584111f9a00dc0a48b85022e03bc92c817c8097002c0e581e704460b040ca81f5041e3f8c34b869b086e10cc0254053a04601547d68148807b005400e822d007a014c0ff822300c217c45d083af0b5a018e20e8445041a09cc0fa848b0ad9018610c819f03ea3f8c00b827480a7007411680cf002a088c10a8cc922e210dc21986070097005c20e8269157e099a00ac015007b417400e4015803a002c006801b002a08bc0a88069206a065200ac223001a08b40678015007a22440b5403d88a217c4034820f10f23f8c9b882ed086e10cc21c8607007a05a41d781a103fe0bf4080403d82ae166c76e85351fb6452407b830b020222948dc856b04810056228800d005e067c0388197038a005200ec00d007a114445187d11f82007402a82ff030a07fc00d8a59019e012c811802502d203cc0cb401d809600f4228801d001a00940b5404b801a00f422888a30fa23f04811801d0096063c60c92f101ea2e140a681b480970034811801b14b2061402b8055019e07fc10182ff25e209cc1e1820d2782023c00b935d046e0a3c427403d803a002c006822f1e6606540348023007a2e1484d80ef0fa24bc47e09023029100f60348023001600de0a781e70299008e0118150803b003400d8043003a033c01e80370f861f1c73c8ea700c2426c096814f10da05340a4921f02a100de0219023006e052201ec00d08a2228c3e88fc12046009401e8c9702d100f6006845111461f447e08037806e00ae8e081fe803b003400e841100c600742088043001a078c8e88f110f7a053c7e09023074205245e481fe803b0034015801d0d061f447e083a103fe00dc0068063082e42ac0b440378b3614f40fb401d8056003402181490882078c00e814f170a3c44077841725e2054200ed28d0db22f5400e402b8086003400d811720461f0c73c8e852136079c0a781e303fa423c20b8150802b114420b8467002a37cc111934721a6080c84c9138804b105c00ac8a31e261f447e08ef127be0152007c1170591003600a800f02f2325c015803d0be21904006800f200a05e401b80ad25e2123c2cd843d05fe012c05387f503fe0f0c09185d10e6607041428edb02fe3c343a28ee30049012e007802b0c82003401e900502f200dc05692f1018e10f424785f115ca07fc1058185108a1f2c0bf8f1b1e5a43aa01bc00f00561904006803d200a05e400b821f0be2091c0678451029a05fc01b80c704ee04ea01bc00f00561904006803d200a05e420e83af03fe0f0c08b824702be047401b88e511da238c0cd866f10a61d946bf4037805600f4320800d200a00dc0d9403d801e06dc01e816a8057003c005814b007a0542012ca0113ed003e00a800f00d206dc0078015005602b42cd8441004a11ec8a48ad9042600ce2ff91511fce14ca012c02b002a02b42cd802507ca210c73a803303fe2f2429e817f218a031a019c0251d5500ae2338025802a0f6c0128117006e00ac2b8859f0b2a3b0428b80a702fe080c43d8c5f0bde00ca015c015004a00ac01bc4e509c2031c5e9817e805717fc0078213002a00ac33680a7004a) (q (ReplayFast.packedGroup 6 0x82035c011002a004c038806b00ba07fc0248b110f96204c4b6406b8b2213cc0918bc90a72008437e82091e6217bc2f8915f008d019e111842f086210cc0088025005a45d4706804b004201a4799801280cb0044037401b80aa006c3e340618086011a004c009007d001e003934480b316d40608e9480170044016400980c2012c012800b08f6004401680bb021201543e187c91cea1fec032806b00420024024806700f61d24208803d18b6071a004c04f007213e48398009245207fc01e8059002901ae008810900aa1f1c7538e950059019e024815900f61d2401e4065821201543e38ea7002200b40218e950041002e008800b0059018e3fa81fe80c3012c0088e1f0059017e3e18e75267a29d202cc57d1749000e001824e80af000c599405380062d42028c00303c9013e00181bc809b000c0a1404b80060572024c00301f9011e00180908083000c66e403f8006023201ec003010d00ee0018b2e8073000c03c40298006017a010c0030091005600180468027000c0204011802a004401080388023000c009802903fe00440248015008216d40ae8ff10846035c04040398006004c00a8041007e023401481ff073a00440248207037a01e411e810f00fe01640ec82230f963c6c9a4861d0c2e020438285ef1fe2011c100815d0b324bdc051841102260492014c003002a01040088049041200fc0468079005202047f8815d0b6a4bdc08488970822024473e81468053000c00a804100220124104803f011a4ae43e587c71e363a9c014904902ba108c01c85ad270e405201cc00321163c3c04840298006005401f808d0022012407e802905b20572014c00301fa139400a803f008200440248209011a4ae43e48e8d0f8639d43e58f1b13ce011c08885070026008403c84230186066437e880f0dea22b4338812d010e0bb47ad912f009e0ac421881f08023004400a803f0042085c001808d03fe0104102839d0086417412d40118006005401f808d002200a404084410e6a498c87580fd17ba021a014c003005216b4840815d002a00fc0469263007203f2014c043002a40b2008c003008600540de8079205a004c664801108e2498200ac003002a0124840927b0006057401e85ad2196000c03c81bd002a012401d8b4d008e104401486d9193a037c04e403b8006057404080bf24f5005600a8b2700950056001803b037a082c0ff801501fa01ec8e1910d010d012e01b803d1e3900de00185f1006d00f6084803b800640140464037a3ba0242017c2f5129d00b60018050804f000c241815c804b000c040400991e611040048b628047166c7ed402180e600fc038401f8d361a242dd8b68803b17c45d1401b9d4e487a00ac20f2486004c2328247214a01da008d007109600440e88244801b09740ee400b821237ba004c2af2191000e006800300121f447e08aab1796002600e800b00063d940968e850032091c0048015001a008400d801e804306fc5cc809f015e0aa200fc22d1daa07ec0e4817f015e05d4025401d8016000c7b2812d1d0a00640048015001a013400dd10d10da00b40bc400b801600340f68f210f921fec08480090296072c0f38003048e443415b814f026e4b0c05781028007006c0058003001a00240a5801d0329006e0058003001a07b4004814b002a05440ca8f210f923a3400d8149003e02a415b401f8016000c004910d0295006e67f801e8007033c00680030242003400a81bf0012027c00d8211084200a400981ef24f639f487481bb1c460314834829101ba08dc763802680370034004809f221a07fc0068181003646dc5e2401b801a07fc125801502c201543e58f1b0042006c0d14021801a002404f81bf015d000e22880090006008479087c91d1a00bc0ff803b004a008c01b8c3d19fe16b40a0927b02fd00de0678009015a08340574023819e0024005802303fe00240738037039202bc0bf40378012022405381cf015d009679087c31cea39e4006804d004a019c15180f9044600dc531808901ce032a01dcf210f8639e4004800d221a114c706812b005a02b40508024806f038c15d8092804b3c843e48e8d00120a5467f8024805f3c843e18e7900061144004905d2242019c0979263004900b688686d91f3a02b2012c0c7221a038a011c075013100860018015032e002400a81790212003482e802103fe00a4210910d21d2058c05a813722421f443ea8fc10fd61fec81186f502e205a408085710a7900861868009002a05e4006801d8052108400e4003802a000c0cb80151e421f0c73c800902f204240068029084244340b188cb22420404111802080073c843e58f1b0046000c00dc20b26f9000e01185b503fe002479087cb1e361f1c753801b0006008c1ed8f6310ba17c400c84510f8639e442c8e75114e30f41f483e709021214208937d275e4e3c3718037005a04dc53191210446009497d9259047d00b6371802d10ae00bc9f384f0806f172c140402f8dc6215c42a84f1105a0c7c049402d846a44340f940258e8a15f404240238036006479087c31cf20024006819f036e012c8868421044606d453180f50043435400ec02121d1006e0048eb5003600f40db401b88a23c843e18e7900ca088c0848eb5003a1f2c78d800d00364df42da90d3041630f420881ff2666056406a401b81c605049be90d5053d) (ReplayFast.packedGroup 6 0x88001000e0012000c00b009e00e40048001004a000c220801e80170004012800d091e012c23d800b082e0f944268f63005500360068001004a002422080030b362b648a4800f040600ca007c00d00060004012859b00122b640ff84412292012401e84eb000e011c08280090002009402d87c31cea22b4176821301ce059416b80150e8a0114131895a801b000401280090882000c01e800d0b36452417f804900b613ac02f400d80260024001800700020094101820503fe048c57286750a750026003804700420024025800b000601a40098209202d00260038047004200240ff800d001e1fd400a400f800e011c1058001004a10f4001859d229201240828a170f963c6c7128444801b000424780248013000401280030246350c0038047007a00543a28001004a000c091843d0b36123c97882870cde0bfc5064003800200940068013000607fc00480a900910026068800e800700fc08780090042082c0008007008e17c478e85ad0b6a000c20e804a801300040128441192e0022006c03f007a0004012800b001a0084220801703fe081491f810f0f921fec00c84f900124a74247857d2452005200cc03f002e07fc01e8205001a0084032804902aa04c410b892a802f00340109263001f00fc01e8bdd009100360038047007e002c01e844d0002009401480510be23d641048f310f961f0c78d88b521160124354800d086610f402583db0b66208427484e7101a0a741048f590f96204c00e87c90ff60e7411e810f1f56077c1158801026a02e40b7400d800e011c01f85f1007a3d643e188b500921f2c78d82091e621bf43058247001a07fc79a8102801b00040129109091e0022003c00723ba004a003c04300420004012800b1eb21f1c7538e9523e2012a000c0070026002c0088001008600841048f2f04462e0c0ff80110002010c010800b23ba004c02c804b002e004c00580110002010c010805904be012a003c01123ba0002002c001005a0094002802100ce004c9808062800b0184000c005007a0004007803e8003006c016800d000a00040038047075e45043e387bf03fe012c0f49233043649f400c81d91ee5006e0008012800f3a54980884d02823d8c0079141024100060068047041217c47ac87cb1e36185c4538881000a001c2d78000800f091c28386c90d96015c0298647001e088c03681d50222496410a87fe800300b40068209146200340168f590f86011c2f8802f07ba138c4108005048e082444087cb1cea001c409801d0f921fec3e387bf0f663cc438187091ec6006c088839907463ccc321824d004e1eb40118827100623043f98035000200c4415837701b60132018c0010222138c36382a508d6143c0b880310bd900d627183dd006a1eac0b684692459006e0068f59008e08243e588130be23c6c30b88a700360dbc1b982510bb2191a00ec22703b6094200dc02f003a20ac00d401d800a011c00685f1005a22047ac84e304121f2c78d86170f8e1efc45388131e621c0c7b188d5107221c400e83ab0532093416880350002127423f846a805f011c0028247005a003410485f111023d643e587c31cea001c78d86170f8e1efc45388131e621c043848855101a235c416801d0456089c00d8a31004f0934013401b801a011c2f88881000a006c09e800f0081009e1d18801004702e4955401d8be2094c37382508037003402382090be23cc43808881048e001410a801b001e00f200dc50700da006c09380bd121d006e06882fd005d001e13f8bad03e600ec11f800f042a0bf4036894e800b011c00685f1005a11340038f590412220479887cb0f861f1c38487010e06229c6cd87bf271e0f7c00283dd00521ee4406883703c63cbc51880350456089c168931f0755001e0168047001a408c00985f10f961f0c3e387c91e36229c6cd80070fb63a3400e827d002a006c025802900a20f741ef84e1078a008c0af811100ca146446e87090e021ee440a87e52589008e00a83c5061a00a402883dd07be00fc2cf811700461c2438087b9102a20dc14b88f50a1e025c04a82cb0519008e08b841d0be209e428d401d919e4e3442d801d020e07fc10182232782012200dc3db268a4d7a006c02309c2003400a85750036074c0ff401b801a008c010802d06ea00540258417216d0036016800d2172012a006c021001a1cac01c804f087e08842e1904d217a18f2006c021005a006c006804a803707fc08d801a80470084013803c803f007c01140278016009c0078e1f007d009e025803903f9003e02e800f03fe01ac008802d2756012408380550f8e3a9c90f804a801f003c010830d0b2a29d45e9828b114a114c25187de801f017408d820b0e16003c009803707dd003e02e811b142e1f2c78d870b0c16141c993804708ae18140358443004e10ec26f800e80d700e40a6405d80ba0094008802d00d6004c448806280bb01ac009802501ce0172035c06100420044016802500cf3d643e38ea71d2a018e5ac804a80c34144012405d80ce009402e8061008e0084302855b00960044016806925f2004a02ec011002a190480380210be2018c0258069002619cc038820900ba3cc417f87051242048c0ff4063887a123c0e0806280cf019c1118025002a13cc2c8806b00de07fc0918bc9004201a47b0804a80df08ec02390510fea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36885 : (runProg 6 (evenMask 217) (s36885,get4 s36885 0) p36885).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 49] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 50] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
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
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h10 h38 h52 h56 h71 h74 h82 h85 h99 h104 h108 h116
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u10 (R u6 (R u1 Z40 1) 6) 10)
  have u70 := (R u6 Z247 6)
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s36885 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3479,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z5175,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R u99 Z1799 99),Z6550,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u101 Z2738 101),(R Z7689 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u65 Z447 65),Z3747,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5689 u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u10 Z2126 10),Z6818,(R u10 Z2126 10),(R u10 Z2126 10)⟩,(R u57 Z2925 57)⟩,⟨⟨(R u10 Z677 10),(R Z4736 u8 8),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1483,(R Z5998 u104 104),Z1483,Z1483⟩,⟨(R u101 Z2320 101),(R Z7122 u71 71),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3166⟩,⟨⟨Z810,(R Z4858 u8 8),Z810,Z810⟩,⟨(R u91 Z1580 91),Z6273,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2450,Z7390,Z2450,Z2450⟩,Z3293⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3575,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u82 Z1139 82),(R Z5393 u56 56),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u108 (R u99 Z1853 99) 108),(R Z6622 u104 104),(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,⟨Z2784,Z7726,Z2784,Z2784⟩⟩,⟨⟨(R u91 Z541 91),Z3818,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1375 27),Z5752,(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R u108 (R u99 Z2198 99) 108),Z6842,(R u108 (R u99 Z2198 99) 108),(R u108 (R u99 Z2198 99) 108)⟩,(R u121 Z2945 121)⟩,⟨⟨Z707,(R (R Z4764 u8 8) u56 56),Z707,Z707⟩,⟨Z1510,(R Z6108 u71 71),Z1510,Z1510⟩,⟨Z2361,(R Z7158 u71 71),Z2361,Z2361⟩,Z3194⟩,⟨⟨Z826,(R (R Z4890 u8 8) u56 56),Z826,Z826⟩,⟨Z1622,Z6326,Z1622,Z1622⟩,⟨(R Z2485 u104 104),Z7441,(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3312⟩⟩,⟨⟨⟨Z177,Z3620,Z177,Z177⟩,⟨(R u85 Z1187 85),(R Z5460 u56 56),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1939 101),Z6706,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2806,Z7767,Z2806,Z2806⟩⟩,⟨⟨Z596,Z3864,Z596,Z596⟩,⟨(R u91 Z1392 91),(R Z5857 u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2260 108),Z6877,(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u121 Z2981 121)⟩,⟨⟨Z747,(R Z4791 u8 8),Z747,Z747⟩,⟨Z1528,(R (R Z6138 u71 71) u104 104),Z1528,Z1528⟩,⟨Z2385,Z7304,Z2385,Z2385⟩,Z3210⟩,⟨⟨(R u82 (R Z933 u81 81) 82),(R Z5038 u56 56),(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨Z1645,Z6470,Z1645,Z1645⟩,⟨(R u82 Z2585 82),Z7477,(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3359⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z3690,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1236,(R Z5594 u56 56),Z1236,Z1236⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6769,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2856,Z7842,Z2856,Z2856⟩⟩,⟨⟨Z648,Z4123,Z648,Z648⟩,⟨(R u91 Z1426 91),(R Z5957 u71 71),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2278 37),(R (R Z7074 u71 71) u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 Z3106 57)⟩,⟨⟨Z778,(R (R Z4822 u8 8) u56 56),Z778,Z778⟩,⟨Z1547,Z6233,Z1547,Z1547⟩,⟨Z2420,(R Z7354 u104 104),Z2420,Z2420⟩,Z3262⟩,⟨⟨(R u52 Z1007 52),Z5099,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨Z1712,Z6509,Z1712,Z1712⟩,⟨(R u52 Z2661 52),Z7649,(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3531,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R u6 Z1111 6),(R Z5187 u56 56),(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨(R u99 (R Z1813 u97 97) 99),Z6566,(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7695,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u10 Z466 10),Z3758,(R u10 Z466 10),(R u10 Z466 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5713 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2144 108),Z6824,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u10 (R u6 Z682 6) 10),(R Z4749 u8 8),(R u10 (R u6 Z682 6) 10),(R u10 (R u6 Z682 6) 10)⟩,⟨(R u85 Z1493 85),Z6006,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2332,(R Z7127 u71 71),Z2332,Z2332⟩,Z3175⟩,⟨⟨Z814,(R Z4865 u8 8),Z814,Z814⟩,⟨(R u91 Z1590 91),Z6285,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2460 u44 44),Z7423,(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3298⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3589,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1156,(R Z5408 u56 56),Z1156,Z1156⟩,⟨(R u37 Z1883 37),(R Z6628 u104 104),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2793,(R Z7743 u104 104),Z2793,Z2793⟩⟩,⟨⟨(R u91 Z550 91),Z3830,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1379 91),(R Z5779 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u99 Z2207 99),Z6847,(R u99 Z2207 99),(R u99 Z2207 99)⟩,(R u57 Z2951 57)⟩,⟨⟨(R (R Z722 u70 70) u74 74),(R Z4768 u8 8),(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,⟨Z1514,(R Z6121 u71 71),Z1514,Z1514⟩,⟨Z2368,(R Z7164 u71 71),Z2368,Z2368⟩,Z3198⟩,⟨⟨(R (R Z852 u18 18) u21 21),(R Z4901 u8 8),(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨Z1628,Z6338,Z1628,Z1628⟩,⟨(R u121 Z2525 121),Z7447,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3316⟩⟩,⟨⟨⟨Z188,Z3637,Z188,Z188⟩,⟨Z1202,(R Z5469 u56 56),Z1202,Z1202⟩,⟨(R u37 Z1961 37),(R Z6733 u71 71),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2829 u56 56),(R Z7807 u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u108 Z609 108),Z3874,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1396 27),(R Z5869 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2264 108),(R Z7053 u71 71),(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z754,(R Z4797 u8 8),Z754,Z754⟩,⟨Z1533,(R Z6146 u71 71),Z1533,Z1533⟩,⟨Z2398,Z7333,Z2398,Z2398⟩,Z3234⟩,⟨⟨(R u27 Z947 27),Z5061,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1649,Z6476,Z1649,Z1649⟩,⟨Z2594,Z7482,Z2594,Z2594⟩,Z3376⟩⟩,⟨⟨⟨(R Z326 u5 5),Z3696,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1243,Z5606,Z1243,Z1243⟩,⟨(R u57 Z2074 57),Z6776,(R u57 Z2074 57),(R u57 Z2074 57)⟩,Z2889⟩,⟨⟨Z660,Z4167,Z660,Z660⟩,⟨(R u91 Z1430 91),Z5968,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u37 Z2290 37),(R Z7080 u71 71),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u121 Z3132 121)⟩,⟨⟨Z790,(R (R Z4834 u8 8) u56 56),Z790,Z790⟩,⟨Z1551,Z6248,Z1551,Z1551⟩,⟨Z2431,Z7360,Z2431,Z2431⟩,Z3267⟩,⟨⟨(R u82 Z1018 82),Z5117,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R (R Z1737 u2 2) u38 38),Z6515,(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,⟨(R (R u52 Z2669 52) u56 56),(R Z7662 u104 104),(R (R u52 Z2669 52) u56 56),(R (R u52 Z2669 52) u56 56)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3546,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u85 Z1123 85),(R Z5308 u56 56),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1818,(R Z6608 u104 104),Z1818,Z1818⟩,⟨Z2762,(R Z7709 u104 104),Z2762,Z2762⟩⟩,⟨⟨(R u10 Z478 10),Z3765,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u82 Z1351 82),Z5735,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u108 Z2155 108),Z6829,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u6 Z686 6),(R Z4754 u8 8),(R u6 Z686 6),(R u6 Z686 6)⟩,⟨Z1502,Z6018,Z1502,Z1502⟩,⟨Z2342,(R Z7134 u71 71),Z2342,Z2342⟩,Z3181⟩,⟨⟨Z818,(R Z4874 u8 8),Z818,Z818⟩,⟨(R u91 Z1597 91),Z6309,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2465,Z7429,Z2465,Z2465⟩,Z3302⟩⟩,⟨⟨⟨Z150,Z3602,Z150,Z150⟩,⟨(R Z1169 u21 21),Z5417,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1891 101),Z6665,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2797,Z7754,Z2797,Z2797⟩⟩,⟨⟨(R u91 Z558 91),Z3840,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1383 91),(R Z5832 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2252 108),(R Z6861 u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 Z2973 121)⟩,⟨⟨Z728,(R Z4776 u8 8),Z728,Z728⟩,⟨Z1518,(R Z6126 u71 71),Z1518,Z1518⟩,⟨Z2375,(R Z7171 u71 71),Z2375,Z2375⟩,Z3202⟩,⟨⟨(R u82 Z924 82),(R Z4917 u56 56),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1632,Z6348,Z1632,Z1632⟩,⟨(R u52 Z2544 52),Z7452,(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3322⟩⟩,⟨⟨⟨Z192,Z3658,Z192,Z192⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5495 u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u37 Z1974 37),(R Z6742 u71 71),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2839,(R Z7815 u104 104),Z2839,Z2839⟩⟩,⟨⟨Z618,Z3880,Z618,Z618⟩,⟨(R u27 Z1400 27),(R Z5882 u71 71),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2269 108),(R (R Z7060 u71 71) u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z766,(R Z4802 u8 8),Z766,Z766⟩,⟨Z1538,(R Z6151 u71 71),Z1538,Z1538⟩,⟨Z2406,Z7340,Z2406,Z2406⟩,Z3246⟩,⟨⟨(R u91 Z979 91),Z5071,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1654,Z6490,Z1654,Z1654⟩,⟨(R u99 Z2636 99),(R Z7635 u104 104),(R u99 Z2636 99),(R u99 Z2636 99)⟩,Z3384⟩⟩,⟨⟨⟨(R (R (R Z402 u70 70) u71 71) u104 104),Z3718,(R (R (R Z402 u70 70) u71 71) u104 104),(R (R (R Z402 u70 70) u71 71) u104 104)⟩,⟨Z1249,Z5615,Z1249,Z1249⟩,⟨(R u121 Z2100 121),Z6782,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R (R Z2908 u104 104) u116 116)⟩,⟨⟨(R Z668 u69 69),(R Z4239 u56 56),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1469 u21 21),Z5981,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2299,(R (R Z7110 u71 71) u104 104),Z2299,Z2299⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z799 u8 8),(R Z4842 u8 8),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1559 27),Z6254,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2435,(R Z7374 u104 104),Z2435,Z2435⟩,Z3274⟩,⟨⟨(R u82 Z1029 82),(R Z5134 u56 56),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R Z1759 u97 97),Z6525,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u37 Z2703 37),Z7673,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨Z88,Z3566,Z88,Z88⟩,⟨(R u85 Z1130 85),Z5370,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u52 Z1837 52),(R Z6618 u104 104),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7720,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z512,Z3810,Z512,Z512⟩,⟨(R u27 Z1365 27),(R Z5748 u56 56),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2170,Z6836,Z2170,Z2170⟩,(R u121 Z2941 121)⟩,⟨⟨(R u10 Z690 10),(R Z4758 u8 8),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1506,Z6026,Z1506,Z1506⟩,⟨(R Z2353 u38 38),(R (R Z7147 u71 71) u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3187⟩,⟨⟨Z822,(R (R Z4885 u8 8) u56 56),Z822,Z822⟩,⟨Z1614,(R Z6318 u104 104),Z1614,Z1614⟩,⟨(R u108 Z2473 108),Z7434,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3307⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z3615,(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,⟨(R u85 Z1176 85),Z5441,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1901 101),Z6681,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2802,Z7760,Z2802,Z2802⟩⟩,⟨⟨Z570,Z3859,Z570,Z570⟩,⟨(R u91 Z1388 91),(R Z5849 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2256 108),Z6872,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u121 Z2977 121)⟩,⟨⟨Z735,(R Z4784 u8 8),Z735,Z735⟩,⟨Z1523,(R Z6130 u71 71),Z1523,Z1523⟩,⟨Z2379,Z7297,Z2379,Z2379⟩,Z3206⟩,⟨⟨(R u82 Z929 82),Z5002,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨Z1640,(R Z6461 u104 104),Z1640,Z1640⟩,⟨Z2573,(R Z7466 u104 104),Z2573,Z2573⟩,Z3341⟩⟩,⟨⟨⟨(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),Z3665,(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38)⟩,⟨Z1232,Z5507,Z1232,Z1232⟩,⟨Z2016,(R Z6747 u71 71),Z2016,Z2016⟩,⟨Z2850,Z7835,Z2850,Z2850⟩⟩,⟨⟨(R Z642 u5 5),Z3891,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1422 91),Z5907,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2273 108),(R Z7067 u71 71),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R Z3075 u44 44)⟩,⟨⟨(R Z774 u71 71),(R Z4811 u8 8),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1542,(R Z6162 u71 71),Z1542,Z1542⟩,⟨Z2412,Z7347,Z2412,Z2412⟩,Z3257⟩,⟨⟨Z989,Z5090,Z989,Z989⟩,⟨Z1658,(R Z6501 u104 104),Z1658,Z1658⟩,⟨(R u52 Z2651 52),Z7642,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3390⟩⟩,⟨⟨⟨Z406,Z3739,Z406,Z406⟩,⟨Z1253,(R Z5648 u56 56),Z1253,Z1253⟩,⟨(R Z2112 u97 97),Z6788,(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u57 Z2915 57)⟩,⟨⟨(R u10 Z672 10),(R Z4575 u56 56),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1476,Z5988,Z1476,Z1476⟩,⟨(R u101 Z2311 101),(R Z7116 u71 71),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z3150 121)⟩,⟨⟨Z805,(R Z4852 u8 8),Z805,Z805⟩,⟨(R u27 Z1566 27),(R Z6264 u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2443,Z7385,Z2443,Z2443⟩,Z3283⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z5153 u56 56),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R Z1763 u97 97),(R Z6538 u104 104),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u101 Z2729 101),Z7679,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3483,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1095,Z5177,Z1095,Z1095⟩,⟨(R u99 Z1801 99),Z6558,(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨(R u101 Z2740 101),Z7691,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u65 Z450 65),Z3749,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5694 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u10 Z2135 10),Z6819,(R u10 Z2135 10),(R u10 Z2135 10)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u10 Z678 10),(R Z4741 u8 8),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u85 Z1487 85),(R Z5999 u104 104),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u101 Z2322 101),(R Z7123 u71 71),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3172⟩,⟨⟨Z811,(R Z4859 u8 8),Z811,Z811⟩,⟨(R u91 Z1584 91),Z6276,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2451,Z7391,Z2451,Z2451⟩,Z3294⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3577,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1148,(R Z5399 u56 56),Z1148,Z1148⟩,⟨(R u108 Z1859 108),(R Z6624 u104 104),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2790,Z7731,Z2790,Z2790⟩⟩,⟨⟨(R u91 Z544 91),Z3820,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1376 27),(R Z5757 u56 56),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u108 (R u99 Z2201 99) 108),Z6843,(R u108 (R u99 Z2201 99) 108),(R u108 (R u99 Z2201 99) 108)⟩,(R u57 Z2947 57)⟩,⟨⟨Z713,(R Z4765 u8 8),Z713,Z713⟩,⟨Z1511,(R Z6109 u71 71),Z1511,Z1511⟩,⟨Z2362,(R Z7160 u71 71),Z2362,Z2362⟩,Z3195⟩,⟨⟨Z827,(R (R Z4898 u8 8) u56 56),Z827,Z827⟩,⟨Z1623,Z6329,Z1623,Z1623⟩,⟨Z2511,Z7442,Z2511,Z2511⟩,Z3313⟩⟩,⟨⟨⟨Z184,Z3632,Z184,Z184⟩,⟨(R u85 Z1189 85),Z5461,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R (R Z1957 u70 70) u104 104),Z6708,(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,⟨Z2825,(R Z7803 u104 104),Z2825,Z2825⟩⟩,⟨⟨(R u108 Z598 108),Z3866,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1393 91),(R Z5858 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2261 108),Z6881,(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u121 Z2982 121)⟩,⟨⟨Z750,(R Z4792 u8 8),Z750,Z750⟩,⟨Z1529,(R (R Z6139 u71 71) u104 104),Z1529,Z1529⟩,⟨Z2388,Z7305,Z2388,Z2388⟩,Z3211⟩,⟨⟨(R u82 (R Z934 u81 81) 82),(R Z5052 u56 56),(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨Z1646,Z6473,Z1646,Z1646⟩,⟨(R u82 Z2586 82),Z7478,(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3372⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),Z3691,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1237,Z5596,Z1237,Z1237⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z6771 u104 104),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨Z2857,Z7846,Z2857,Z2857⟩⟩,⟨⟨Z650,Z4147,Z650,Z650⟩,⟨(R u91 Z1427 91),(R Z5958 u71 71),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u37 Z2281 37),(R Z7076 u71 71),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u57 Z3111 57)⟩,⟨⟨Z781,(R Z4827 u8 8),Z781,Z781⟩,⟨Z1548,Z6234,Z1548,Z1548⟩,⟨Z2427,Z7356,Z2427,Z2427⟩,Z3263⟩,⟨⟨(R u52 Z1008 52),Z5100,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R Z1733 u38 38),Z6512,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u52 Z2662 52),Z7650,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3536,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u6 Z1115 6),(R Z5188 u56 56),(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R u99 (R Z1814 u97 97) 99),Z6568,(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,⟨Z2753,Z7696,Z2753,Z2753⟩⟩,⟨⟨(R u10 Z471 10),Z3760,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1307,Z5724,Z1307,Z1307⟩,⟨(R u108 Z2145 108),Z6826,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u10 Z683 10),(R Z4751 u8 8),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1496,Z6008,Z1496,Z1496⟩,⟨Z2336,(R (R Z7129 u71 71) u104 104),Z2336,Z2336⟩,Z3178⟩,⟨⟨Z815,(R Z4866 u8 8),Z815,Z815⟩,⟨(R u91 Z1591 91),Z6302,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2461 u44 44),Z7424,(R Z2461 u44 44),(R Z2461 u44 44)⟩,Z3299⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3591,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1157,(R Z5412 u56 56),Z1157,Z1157⟩,⟨(R u37 Z1885 37),Z6653,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2794,(R Z7745 u104 104),Z2794,Z2794⟩⟩,⟨⟨(R u91 Z554 91),Z3833,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1380 91),(R Z5783 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u99 Z2211 99),(R Z6857 u104 104),(R u99 Z2211 99),(R u99 Z2211 99)⟩,(R u57 Z2952 57)⟩,⟨⟨(R (R Z723 u70 70) u74 74),(R Z4769 u8 8),(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨Z1515,(R Z6122 u71 71),Z1515,Z1515⟩,⟨Z2369,(R Z7165 u71 71),Z2369,Z2369⟩,Z3199⟩,⟨⟨(R u82 Z920 82),(R Z4902 u8 8),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1629,Z6340,Z1629,Z1629⟩,⟨(R (R Z2537 u81 81) u97 97),Z7448,(R (R Z2537 u81 81) u97 97),(R (R Z2537 u81 81) u97 97)⟩,Z3317⟩⟩,⟨⟨⟨Z189,Z3639,Z189,Z189⟩,⟨Z1203,(R Z5490 u56 56),Z1203,Z1203⟩,⟨(R u37 Z1962 37),(R Z6736 u71 71),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2830 u56 56),(R Z7809 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u108 Z610 108),Z3875,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1397 27),(R Z5870 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2265 108),(R Z7056 u71 71),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z757,(R Z4799 u8 8),Z757,Z757⟩,⟨Z1535,(R Z6148 u71 71),Z1535,Z1535⟩,⟨Z2401,(R Z7335 u104 104),Z2401,Z2401⟩,Z3239⟩,⟨⟨(R u91 Z967 91),Z5066,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1651,Z6482,Z1651,Z1651⟩,⟨(R u52 Z2595 52),Z7486,(R u52 Z2595 52),(R u52 Z2595 52)⟩,Z3378⟩⟩,⟨⟨⟨Z396,Z3706,Z396,Z396⟩,⟨Z1244,Z5607,Z1244,Z1244⟩,⟨Z2086,Z6777,Z2086,Z2086⟩,Z2894⟩,⟨⟨Z663,Z4171,Z663,Z663⟩,⟨Z1446,Z5969,Z1446,Z1446⟩,⟨(R u37 Z2291 37),(R Z7081 u71 71),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3136 121)⟩,⟨⟨Z793,(R Z4836 u8 8),Z793,Z793⟩,⟨Z1552,Z6249,Z1552,Z1552⟩,⟨Z2432,Z7361,Z2432,Z2432⟩,Z3268⟩,⟨⟨Z1021,(R Z5123 u56 56),Z1021,Z1021⟩,⟨Z1752,Z6516,Z1752,Z1752⟩,⟨(R (R u52 Z2670 52) u56 56),(R Z7664 u104 104),(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3550,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u85 Z1125 85),(R Z5348 u56 56),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u52 Z1830 52),(R Z6609 u104 104),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2771,(R Z7710 u104 104),Z2771,Z2771⟩⟩,⟨⟨(R u10 (R Z480 u2 2) 10),Z3786,(R u10 (R Z480 u2 2) 10),(R u10 (R Z480 u2 2) 10)⟩,⟨(R Z1356 u74 74),Z5736,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u108 Z2157 108),(R Z6831 u104 104),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z2937 121)⟩,⟨⟨Z687,(R Z4755 u8 8),Z687,Z687⟩,⟨Z1503,Z6020,Z1503,Z1503⟩,⟨Z2345,(R Z7135 u71 71),Z2345,Z2345⟩,Z3182⟩,⟨⟨Z819,(R Z4876 u8 8),Z819,Z819⟩,⟨(R u91 Z1598 91),Z6310,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u108 Z2467 108),Z7431,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3303⟩⟩,⟨⟨⟨Z161,Z3603,Z161,Z161⟩,⟨(R Z1170 u21 21),Z5431,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1892 101),Z6666,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2799,Z7756,Z2799,Z2799⟩⟩,⟨⟨Z560,Z3841,Z560,Z560⟩,⟨(R u91 Z1384 91),(R Z5839 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2253 108),(R Z6862 u104 104),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 Z2974 121)⟩,⟨⟨Z729,(R Z4777 u8 8),Z729,Z729⟩,⟨Z1519,(R Z6127 u71 71),Z1519,Z1519⟩,⟨Z2376,(R Z7172 u71 71),Z2376,Z2376⟩,Z3203⟩,⟨⟨(R u82 Z925 82),(R Z4948 u56 56),(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z1634,Z6450,Z1634,Z1634⟩,⟨Z2547,(R Z7462 u104 104),Z2547,Z2547⟩,Z3326⟩⟩,⟨⟨⟨Z193,Z3660,Z193,Z193⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5503 u56 56),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u101 (R u99 Z1995 99) 101),(R Z6743 u71 71),(R u101 (R u99 Z1995 99) 101),(R u101 (R u99 Z1995 99) 101)⟩,⟨Z2841,(R Z7816 u104 104),Z2841,Z2841⟩⟩,⟨⟨Z622,Z3881,Z622,Z622⟩,⟨(R u27 Z1401 27),Z5890,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2270 108),(R Z7062 u71 71),(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z771 u71 71),(R Z4806 u8 8),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1539,(R Z6158 u71 71),Z1539,Z1539⟩,⟨Z2407,Z7342,Z2407,Z2407⟩,Z3247⟩,⟨⟨(R u91 Z980 91),Z5081,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1655,Z6492,Z1655,Z1655⟩,⟨(R u99 Z2639 99),Z7637,(R u99 Z2639 99),(R u99 Z2639 99)⟩,Z3385⟩⟩,⟨⟨⟨(R (R (R Z403 u70 70) u71 71) u104 104),Z3719,(R (R (R Z403 u70 70) u71 71) u104 104),(R (R (R Z403 u70 70) u71 71) u104 104)⟩,⟨Z1250,(R Z5634 u56 56),Z1250,Z1250⟩,⟨(R u121 Z2102 121),Z6783,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R Z2909 u104 104)⟩,⟨⟨(R Z669 u69 69),Z4327,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1470,Z5982,Z1470,Z1470⟩,⟨(R u101 Z2304 101),(R Z7112 u71 71),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z801 u8 8),(R (R Z4845 u8 8) u56 56),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1560 27),Z6256,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2437,(R Z7375 u104 104),Z2437,Z2437⟩,Z3276⟩,⟨⟨Z1032,Z5136,Z1032,Z1032⟩,⟨(R Z1760 u97 97),Z6530,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u37 Z2706 37),Z7675,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3570,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u82 Z1132 82),Z5372,(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R (R Z1840 u35 35) u44 44),(R Z6619 u104 104),(R (R Z1840 u35 35) u44 44),(R (R Z1840 u35 35) u44 44)⟩,⟨(R Z2778 u38 38),Z7722,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u27 Z518 27),Z3813,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1369 27),(R Z5749 u56 56),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R (R Z2194 u35 35) u44 44),Z6837,(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u6 Z691 6),(R Z4759 u8 8),(R u6 Z691 6),(R u6 Z691 6)⟩,⟨Z1507,Z6028,Z1507,Z1507⟩,⟨(R Z2354 u38 38),(R (R Z7149 u71 71) u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3188⟩,⟨⟨Z823,(R Z4886 u8 8),Z823,Z823⟩,⟨Z1617,(R Z6319 u104 104),Z1617,Z1617⟩,⟨(R u108 Z2474 108),(R Z7436 u104 104),(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3308⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),Z3616,(R (R Z167 u2 2) u8 8),(R (R Z167 u2 2) u8 8)⟩,⟨(R u85 Z1178 85),Z5443,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z6688,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,⟨Z2803,Z7761,Z2803,Z2803⟩⟩,⟨⟨(R u10 Z576 10),Z3860,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u91 Z1389 91),Z5850,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2257 108),Z6873,(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u121 Z2978 121)⟩,⟨⟨Z739,(R Z4787 u8 8),Z739,Z739⟩,⟨Z1524,(R Z6131 u71 71),Z1524,Z1524⟩,⟨Z2380,(R Z7299 u104 104),Z2380,Z2380⟩,Z3207⟩,⟨⟨(R u82 (R Z930 u81 81) 82),Z5014,(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨Z1642,(R Z6462 u104 104),Z1642,Z1642⟩,⟨(R u82 Z2574 82),(R Z7467 u104 104),(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3351⟩⟩,⟨⟨⟨(R (R u6 (R (R Z272 u2 2) u5 5) 6) u38 38),Z3666,(R (R u6 (R (R Z272 u2 2) u5 5) 6) u38 38),(R (R u6 (R (R Z272 u2 2) u5 5) 6) u38 38)⟩,⟨Z1233,Z5508,Z1233,Z1233⟩,⟨(R (R Z2032 u38 38) u56 56),Z6764,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨Z2853,Z7836,Z2853,Z2853⟩⟩,⟨⟨(R Z643 u5 5),(R Z3979 u8 8),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1423 91),(R Z5922 u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2274 108),(R Z7070 u71 71),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u108 Z3090 108)⟩,⟨⟨(R Z775 u71 71),(R Z4812 u8 8),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1544,(R Z6164 u71 71),Z1544,Z1544⟩,⟨Z2416,Z7348,Z2416,Z2416⟩,Z3258⟩,⟨⟨Z995,Z5091,Z995,Z995⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6502 u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 Z2655 52),(R Z7644 u104 104),(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3415⟩⟩,⟨⟨⟨(R u10 (R u1 Z411 1) 10),Z3742,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1254,(R Z5649 u56 56),Z1254,Z1254⟩,⟨Z2117,Z6790,Z2117,Z2117⟩,(R u57 Z2917 57)⟩,⟨⟨(R u6 Z673 6),(R Z4659 u56 56),(R u6 Z673 6),(R u6 Z673 6)⟩,⟨Z1477,Z5990,Z1477,Z1477⟩,⟨(R u101 Z2313 101),(R Z7117 u71 71),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3155⟩,⟨⟨Z806,(R (R Z4855 u8 8) u56 56),Z806,Z806⟩,⟨(R u27 Z1570 27),Z6269,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2444,Z7386,Z2444,Z2444⟩,(R Z3288 u56 56)⟩,⟨⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),(R Z5168 u56 56),(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R u99 Z1796 99),(R Z6540 u104 104),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u101 Z2732 101),Z7680,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3527,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u6 Z1109 6),(R Z5179 u56 56),(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨(R u99 Z1808 99),Z6561,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7692,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R Z455 u74 74),Z3750,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5702 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u10 Z2137 10),(R Z6821 u104 104),(R u10 Z2137 10),(R u10 Z2137 10)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u6 Z679 6),(R Z4744 u8 8),(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R u85 Z1488 85),(R Z6000 u104 104),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2325,(R Z7125 u71 71),Z2325,Z2325⟩,Z3173⟩,⟨⟨Z812,(R Z4861 u8 8),Z812,Z812⟩,⟨(R u91 Z1585 91),Z6282,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2455,Z7395,Z2455,Z2455⟩,Z3295⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3578,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1154,Z5401,Z1154,Z1154⟩,⟨(R u37 Z1879 37),(R Z6625 u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2791,Z7732,Z2791,Z2791⟩⟩,⟨⟨(R u91 Z546 91),Z3823,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1377 27),(R Z5770 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2203 108),Z6845,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u57 Z2949 57)⟩,⟨⟨(R (R Z718 u70 70) u74 74),(R Z4766 u8 8),(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨Z1512,(R Z6110 u71 71),Z1512,Z1512⟩,⟨Z2365,(R Z7161 u71 71),Z2365,Z2365⟩,Z3196⟩,⟨⟨Z828,(R (R Z4899 u8 8) u56 56),Z828,Z828⟩,⟨Z1626,Z6330,Z1626,Z1626⟩,⟨(R u121 Z2516 121),Z7443,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3314⟩⟩,⟨⟨⟨Z186,Z3633,Z186,Z186⟩,⟨(R Z1199 u71 71),Z5462,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨Z1958,Z6709,Z1958,Z1958⟩,⟨(R Z2827 u56 56),(R Z7805 u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u108 Z600 108),Z3868,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1394,(R Z5863 u56 56),Z1394,Z1394⟩,⟨(R u108 Z2262 108),Z6882,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z2998⟩,⟨⟨Z751,(R (R Z4795 u8 8) u56 56),Z751,Z751⟩,⟨Z1530,(R (R Z6140 u71 71) u104 104),Z1530,Z1530⟩,⟨Z2389,Z7306,Z2389,Z2389⟩,Z3219⟩,⟨⟨(R u27 Z941 27),(R Z5053 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1647,Z6474,Z1647,Z1647⟩,⟨(R u82 Z2587 82),Z7480,(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3373⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),Z3692,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1238,Z5598,Z1238,Z1238⟩,⟨Z2064,Z6773,Z2064,Z2064⟩,⟨Z2858,Z7847,Z2858,Z2858⟩⟩,⟨⟨Z654,Z4151,Z654,Z654⟩,⟨(R u91 Z1428 91),Z5965,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2285 37),(R Z7077 u71 71),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u57 Z3112 57)⟩,⟨⟨Z784,(R Z4828 u8 8),Z784,Z784⟩,⟨Z1549,Z6245,Z1549,Z1549⟩,⟨Z2429,Z7357,Z2429,Z2429⟩,Z3264⟩,⟨⟨(R u52 Z1009 52),Z5115,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R (R Z1734 u2 2) u38 38),Z6513,(R (R Z1734 u2 2) u38 38),(R (R Z1734 u2 2) u38 38)⟩,⟨(R u52 Z2663 52),Z7651,(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3539,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1117 u18 18) u21 21),(R Z5189 u56 56),(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,⟨(R u99 (R Z1815 u97 97) 99),(R Z6605 u104 104),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2758,(R Z7706 u104 104),Z2758,Z2758⟩⟩,⟨⟨(R u10 Z472 10),Z3763,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R Z1329 u18 18),(R Z5728 u56 56),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2148,Z6827,Z2148,Z2148⟩,(R u121 Z2934 121)⟩,⟨⟨(R u10 Z684 10),(R Z4752 u8 8),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1500,Z6009,Z1500,Z1500⟩,⟨Z2339,(R Z7131 u71 71),Z2339,Z2339⟩,Z3179⟩,⟨⟨Z816,(R Z4869 u8 8),Z816,Z816⟩,⟨(R u91 Z1592 91),Z6305,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u108 Z2462 108),(R Z7426 u104 104),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3300⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3593,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1158,(R Z5414 u56 56),Z1158,Z1158⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6662,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2795,(R Z7746 u104 104),Z2795,Z2795⟩⟩,⟨⟨(R u91 Z555 91),Z3835,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1381 91),(R Z5784 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2250 108),(R Z6858 u104 104),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u57 Z2953 57)⟩,⟨⟨Z724,(R Z4771 u8 8),Z724,Z724⟩,⟨Z1516,(R Z6124 u71 71),Z1516,Z1516⟩,⟨Z2371,(R Z7166 u71 71),Z2371,Z2371⟩,Z3200⟩,⟨⟨(R u82 Z922 82),(R Z4903 u8 8),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1630,Z6341,Z1630,Z1630⟩,⟨Z2541,Z7450,Z2541,Z2541⟩,Z3319⟩⟩,⟨⟨⟨Z190,Z3641,Z190,Z190⟩,⟨Z1206,Z5491,Z1206,Z1206⟩,⟨(R u37 Z1972 37),(R Z6738 u71 71),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2831 u56 56),(R Z7810 u104 104),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u108 Z611 108),Z3876,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1398 27),(R Z5871 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2266 108),(R Z7057 u71 71),(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z760,(R Z4800 u8 8),Z760,Z760⟩,⟨Z1536,(R Z6149 u71 71),Z1536,Z1536⟩,⟨Z2403,Z7337,Z2403,Z2403⟩,Z3241⟩,⟨⟨(R u91 Z970 91),Z5067,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1652,Z6485,Z1652,Z1652⟩,⟨(R Z2620 u35 35),Z7488,(R Z2620 u35 35),(R Z2620 u35 35)⟩,Z3380⟩⟩,⟨⟨⟨(R (R Z400 u70 70) u71 71),Z3710,(R (R Z400 u70 70) u71 71),(R (R Z400 u70 70) u71 71)⟩,⟨Z1247,Z5610,Z1247,Z1247⟩,⟨(R u121 Z2093 121),Z6778,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2900⟩,⟨⟨(R Z665 u69 69),(R Z4175 u56 56),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1447,Z5970,Z1447,Z1447⟩,⟨(R u37 Z2294 37),(R Z7107 u71 71),(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u121 Z3137 121)⟩,⟨⟨Z796,(R Z4838 u8 8),Z796,Z796⟩,⟨(R u27 Z1554 27),Z6250,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2433,(R Z7371 u104 104),Z2433,Z2433⟩,Z3270⟩,⟨⟨(R u82 Z1026 82),Z5125,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨Z1755,Z6522,Z1755,Z1755⟩,⟨(R (R u52 Z2672 52) u56 56),(R Z7665 u104 104),(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3563,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 (R u82 Z1126 82) 85),Z5366,(R u85 (R u82 Z1126 82) 85),(R u85 (R u82 Z1126 82) 85)⟩,⟨Z1831,(R Z6610 u104 104),Z1831,Z1831⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7711 u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u10 (R Z481 u2 2) 10),Z3787,(R u10 (R Z481 u2 2) 10),(R u10 (R Z481 u2 2) 10)⟩,⟨(R u27 Z1362 27),Z5737,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2160,Z6833,Z2160,Z2160⟩,(R u121 Z2939 121)⟩,⟨⟨(R u10 (R u6 Z688 6) 10),(R Z4756 u8 8),(R u10 (R u6 Z688 6) 10),(R u10 (R u6 Z688 6) 10)⟩,⟨Z1504,Z6021,Z1504,Z1504⟩,⟨Z2348,(R Z7136 u71 71),Z2348,Z2348⟩,Z3184⟩,⟨⟨Z820,(R (R Z4879 u8 8) u56 56),Z820,Z820⟩,⟨Z1603,Z6312,Z1603,Z1603⟩,⟨(R u108 Z2468 108),Z7432,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3305⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3613,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨(R Z1174 u21 21),Z5432,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z1895 101),Z6672,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2800,Z7757,Z2800,Z2800⟩⟩,⟨⟨Z565,Z3854,Z565,Z565⟩,⟨(R u91 Z1385 91),(R Z5847 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2254 108),Z6869,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u121 Z2975 121)⟩,⟨⟨Z731,(R (R Z4780 u8 8) u56 56),Z731,Z731⟩,⟨Z1520,(R Z6128 u71 71),Z1520,Z1520⟩,⟨Z2377,Z7295,Z2377,Z2377⟩,Z3204⟩,⟨⟨(R u82 Z927 82),(R Z4962 u56 56),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1635,Z6454,Z1635,Z1635⟩,⟨(R u52 Z2553 52),(R Z7463 u104 104),(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3327⟩⟩,⟨⟨⟨(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38),Z3661,(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38),(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5504 u56 56),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u101 (R u99 Z1996 99) 101),(R Z6745 u71 71),(R u101 (R u99 Z1996 99) 101),(R u101 (R u99 Z1996 99) 101)⟩,⟨Z2842,(R Z7817 u104 104),Z2842,Z2842⟩⟩,⟨⟨(R Z639 u5 5),Z3882,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1402 27),Z5894,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2271 108),(R Z7065 u71 71),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z772 u71 71),(R (R Z4809 u8 8) u56 56),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1540,(R Z6160 u71 71),Z1540,Z1540⟩,⟨Z2409,Z7343,Z2409,Z2409⟩,Z3251⟩,⟨⟨(R u91 Z982 91),(R Z5084 u56 56),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1656,Z6494,Z1656,Z1656⟩,⟨(R Z2642 u116 116),Z7638,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3386⟩⟩,⟨⟨⟨(R (R Z404 u71 71) u104 104),Z3722,(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨Z1251,(R Z5639 u56 56),Z1251,Z1251⟩,⟨(R u121 Z2106 121),(R Z6785 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R (R Z2910 u104 104) u116 116)⟩,⟨⟨(R Z670 u69 69),Z4527,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R Z1472 u21 21),Z5985,(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨(R u101 Z2307 101),(R Z7113 u71 71),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z803 u8 8),(R Z4847 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1564 27),(R Z6261 u104 104),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2438,(R Z7376 u104 104),Z2438,Z2438⟩,Z3277⟩,⟨⟨(R Z1040 u116 116),(R Z5144 u56 56),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1761 u97 97),Z6532,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u37 Z2708 37),Z7676,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3572,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u82 Z1134 82),(R Z5378 u56 56),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u108 (R u99 Z1846 99) 108),(R Z6620 u104 104),(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7724,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u27 Z520 27),Z3816,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u27 Z1372 27),Z5750,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R (R Z2195 u35 35) u44 44),Z6838,(R (R Z2195 u35 35) u44 44),(R (R Z2195 u35 35) u44 44)⟩,(R u121 Z2943 121)⟩,⟨⟨Z700,(R Z4761 u8 8),Z700,Z700⟩,⟨Z1508,(R Z6105 u71 71),Z1508,Z1508⟩,⟨(R Z2355 u38 38),(R (R Z7150 u71 71) u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3192⟩,⟨⟨Z824,(R Z4887 u8 8),Z824,Z824⟩,⟨Z1620,(R Z6320 u104 104),Z1620,Z1620⟩,⟨Z2477,Z7438,Z2477,Z2477⟩,Z3310⟩⟩,⟨⟨⟨Z172,Z3617,Z172,Z172⟩,⟨Z1181,Z5452,Z1181,Z1181⟩,⟨(R u101 Z1936 101),Z6701,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2804,Z7762,Z2804,Z2804⟩⟩,⟨⟨(R u10 Z579 10),Z3861,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u91 Z1390 91),Z5851,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2258 108),Z6875,(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u121 Z2979 121)⟩,⟨⟨Z742,(R Z4788 u8 8),Z742,Z742⟩,⟨Z1525,(R Z6132 u71 71),Z1525,Z1525⟩,⟨Z2381,Z7301,Z2381,Z2381⟩,Z3208⟩,⟨⟨(R u82 (R Z931 u81 81) 82),(R Z5017 u56 56),(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨Z1643,(R Z6464 u104 104),Z1643,Z1643⟩,⟨(R u82 Z2577 82),Z7474,(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3352⟩⟩,⟨⟨⟨Z317,Z3670,Z317,Z317⟩,⟨Z1234,(R Z5581 u56 56),Z1234,Z1234⟩,⟨(R (R Z2033 u8 8) u38 38),Z6767,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2854,Z7840,Z2854,Z2854⟩⟩,⟨⟨(R Z644 u5 5),(R Z4007 u8 8),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1424 91),Z5930,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2275 108),(R Z7071 u71 71),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u108 Z3097 108)⟩,⟨⟨(R Z776 u71 71),(R Z4815 u8 8),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1545,(R Z6166 u71 71),Z1545,Z1545⟩,⟨Z2417,Z7351,Z2417,Z2417⟩,Z3259⟩,⟨⟨(R u52 Z999 52),Z5095,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6503 u104 104),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u52 Z2656 52),Z7646,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z417 1),Z3743,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5659 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2122,Z6791,Z2122,Z2122⟩,(R u57 Z2918 57)⟩,⟨⟨Z675,(R Z4711 u56 56),Z675,Z675⟩,⟨(R u85 Z1481 85),Z5992,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u101 Z2316 101),(R Z7118 u71 71),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3158⟩,⟨⟨Z807,(R Z4856 u8 8),Z807,Z807⟩,⟨(R u27 Z1571 27),Z6270,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2445,Z7387,Z2445,Z2445⟩,Z3291⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),Z5172,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u99 Z1797 99),Z6546,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u101 Z2734 101),Z7681,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3530,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1110,(R Z5183 u56 56),Z1110,Z1110⟩,⟨(R u99 (R Z1812 u97 97) 99),Z6562,(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7694,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u10 Z463 10),Z3756,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5703 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2138 u44 44),Z6823,(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u6 Z680 6),(R (R Z4747 u8 8) u56 56),(R u6 Z680 6),(R u6 Z680 6)⟩,⟨Z1489,Z6005,Z1489,Z1489⟩,⟨Z2329,(R Z7126 u71 71),Z2329,Z2329⟩,Z3174⟩,⟨⟨Z813,(R (R Z4864 u8 8) u56 56),Z813,Z813⟩,⟨(R u91 Z1586 91),Z6284,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2458 u44 44),Z7397,(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3297⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3579,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1155,(R Z5404 u56 56),Z1155,Z1155⟩,⟨(R u37 Z1880 37),(R Z6626 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2792,(R Z7742 u104 104),Z2792,Z2792⟩⟩,⟨⟨(R u91 Z548 91),Z3824,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1378 91),(R Z5775 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 (R u99 Z2205 99) 108),Z6846,(R u108 (R u99 Z2205 99) 108),(R u108 (R u99 Z2205 99) 108)⟩,(R u57 Z2950 57)⟩,⟨⟨(R (R Z719 u70 70) u74 74),(R Z4767 u8 8),(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨Z1513,(R Z6112 u71 71),Z1513,Z1513⟩,⟨Z2367,(R Z7162 u71 71),Z2367,Z2367⟩,Z3197⟩,⟨⟨Z829,(R (R Z4900 u8 8) u56 56),Z829,Z829⟩,⟨Z1627,Z6332,Z1627,Z1627⟩,⟨(R u121 Z2519 121),(R Z7445 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3315⟩⟩,⟨⟨⟨Z187,Z3635,Z187,Z187⟩,⟨Z1201,Z5463,Z1201,Z1201⟩,⟨(R u37 Z1960 37),Z6712,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2828 u56 56),(R Z7806 u104 104),(R Z2828 u56 56),(R Z2828 u56 56)⟩⟩,⟨⟨Z608,Z3873,Z608,Z608⟩,⟨(R u27 Z1395 27),(R Z5865 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2263 108),Z6883,(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z753,(R Z4796 u8 8),Z753,Z753⟩,⟨Z1532,(R Z6145 u71 71),Z1532,Z1532⟩,⟨Z2392,Z7332,Z2392,Z2392⟩,Z3233⟩,⟨⟨(R u27 Z945 27),Z5060,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1648,Z6475,Z1648,Z1648⟩,⟨(R Z2588 u116 116),Z7481,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3375⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z3694,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1241,(R Z5604 u56 56),Z1241,Z1241⟩,⟨(R u57 Z2067 57),Z6774,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2887,Z7848,Z2887,Z2887⟩⟩,⟨⟨Z656,Z4163,Z656,Z656⟩,⟨(R u91 Z1429 91),Z5966,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u37 Z2287 37),(R Z7079 u71 71),(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u57 Z3118 57)⟩,⟨⟨Z787,(R Z4831 u8 8),Z787,Z787⟩,⟨Z1550,Z6246,Z1550,Z1550⟩,⟨Z2430,Z7359,Z2430,Z2430⟩,Z3265⟩,⟨⟨(R u82 Z1016 82),Z5116,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R (R Z1735 u2 2) u38 38),Z6514,(R (R Z1735 u2 2) u38 38),(R (R Z1735 u2 2) u38 38)⟩,⟨(R u52 Z2667 52),(R Z7661 u104 104),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3542,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 (R u82 Z1122 82) 85),Z5191,(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,⟨(R u99 (R Z1817 u97 97) 99),(R Z6606 u104 104),(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,⟨Z2760,(R Z7707 u104 104),Z2760,Z2760⟩⟩,⟨⟨(R u10 Z475 10),Z3764,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u82 Z1344 82),(R Z5734 u56 56),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u108 Z2154 108),Z6828,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u6 Z685 6),(R Z4753 u8 8),(R u6 Z685 6),(R u6 Z685 6)⟩,⟨Z1501,Z6010,Z1501,Z1501⟩,⟨Z2341,(R Z7132 u71 71),Z2341,Z2341⟩,Z3180⟩,⟨⟨Z817,(R (R Z4872 u8 8) u56 56),Z817,Z817⟩,⟨(R u91 Z1596 91),Z6308,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2464,Z7428,Z2464,Z2464⟩,Z3301⟩⟩,⟨⟨⟨Z141,Z3596,Z141,Z141⟩,⟨Z1168,Z5415,Z1168,Z1168⟩,⟨(R u101 Z1889 101),Z6664,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2796,(R Z7747 u104 104),Z2796,Z2796⟩⟩,⟨⟨(R u91 Z557 91),Z3837,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1382 91),(R Z5785 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2251 108),(R Z6860 u104 104),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u57 Z2956 57)⟩,⟨⟨Z726,(R Z4774 u8 8),Z726,Z726⟩,⟨Z1517,(R Z6125 u71 71),Z1517,Z1517⟩,⟨Z2374,(R Z7170 u71 71),Z2374,Z2374⟩,Z3201⟩,⟨⟨(R u82 Z923 82),Z4911,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨Z1631,Z6342,Z1631,Z1631⟩,⟨(R u52 Z2542 52),Z7451,(R u52 Z2542 52),(R u52 Z2542 52)⟩,Z3321⟩⟩,⟨⟨⟨Z191,Z3656,Z191,Z191⟩,⟨Z1212,Z5492,Z1212,Z1212⟩,⟨(R u37 Z1973 37),(R (R Z6740 u71 71) u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2837,(R Z7811 u104 104),Z2837,Z2837⟩⟩,⟨⟨(R Z612 u74 74),Z3879,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u27 Z1399 27),Z5874,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2268 108),(R Z7058 u71 71),(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z763,(R Z4801 u8 8),Z763,Z763⟩,⟨Z1537,(R Z6150 u71 71),Z1537,Z1537⟩,⟨Z2404,Z7338,Z2404,Z2404⟩,Z3245⟩,⟨⟨(R u91 Z971 91),(R Z5069 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1653,Z6486,Z1653,Z1653⟩,⟨(R u99 Z2632 99),Z7633,(R u99 Z2632 99),(R u99 Z2632 99)⟩,Z3382⟩⟩,⟨⟨⟨(R (R (R Z401 u70 70) u71 71) u104 104),Z3716,(R (R (R Z401 u70 70) u71 71) u104 104),(R (R (R Z401 u70 70) u71 71) u104 104)⟩,⟨Z1248,(R Z5613 u56 56),Z1248,Z1248⟩,⟨(R u121 Z2096 121),Z6781,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R (R Z2906 u104 104) u116 116)⟩,⟨⟨(R Z666 u69 69),Z4187,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1468 u21 21),Z5972,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨(R u37 Z2296 37),(R Z7108 u71 71),(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u121 Z3138 121)⟩,⟨⟨(R Z798 u8 8),(R Z4839 u8 8),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1558 27),Z6252,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2434,(R Z7372 u104 104),Z2434,Z2434⟩,Z3271⟩,⟨⟨(R u82 Z1027 82),Z5127,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1756,Z6524,Z1756,Z1756⟩,⟨Z2700,(R Z7666 u104 104),Z2700,Z2700⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3564,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u85 (R u82 Z1128 82) 85),(R Z5369 u56 56),(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,⟨(R u52 Z1834 52),(R Z6612 u104 104),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7718,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u10 (R Z484 u2 2) 10),Z3799,(R u10 (R Z484 u2 2) 10),(R u10 (R Z484 u2 2) 10)⟩,⟨(R u27 Z1363 27),(R Z5747 u56 56),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2168 u74 74),Z6834,(R Z2168 u74 74),(R Z2168 u74 74)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u10 (R u6 Z689 6) 10),(R Z4757 u8 8),(R u10 (R u6 Z689 6) 10),(R u10 (R u6 Z689 6) 10)⟩,⟨Z1505,Z6022,Z1505,Z1505⟩,⟨(R Z2351 u38 38),(R (R Z7146 u71 71) u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3186⟩,⟨⟨Z821,(R Z4882 u8 8),Z821,Z821⟩,⟨Z1606,(R Z6317 u104 104),Z1606,Z1606⟩,⟨Z2471,Z7433,Z2471,Z2471⟩,Z3306⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),Z3614,(R (R Z163 u2 2) u8 8),(R (R Z163 u2 2) u8 8)⟩,⟨(R u85 Z1175 85),(R Z5439 u56 56),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1896 101),Z6678,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2801,Z7758,Z2801,Z2801⟩⟩,⟨⟨(R u10 Z567 10),Z3858,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u91 Z1387 91),(R Z5848 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2255 108),Z6871,(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u121 Z2976 121)⟩,⟨⟨Z733,(R Z4783 u8 8),Z733,Z733⟩,⟨Z1521,(R Z6129 u71 71),Z1521,Z1521⟩,⟨Z2378,Z7296,Z2378,Z2378⟩,Z3205⟩,⟨⟨(R u82 Z928 82),Z4981,(R u82 Z928 82),(R u82 Z928 82)⟩,⟨Z1636,Z6456,Z1636,Z1636⟩,⟨(R u52 Z2555 52),(R Z7465 u104 104),(R u52 Z2555 52),(R u52 Z2555 52)⟩,Z3339⟩⟩,⟨⟨⟨(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38),Z3663,(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38),(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5506,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u101 Z1998 101),(R Z6746 u71 71),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2845,Z7834,Z2845,Z2845⟩⟩,⟨⟨(R Z640 u5 5),Z3883,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1421 91),Z5906,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2272 108),(R Z7066 u71 71),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3052⟩,⟨⟨Z773,(R Z4810 u8 8),Z773,Z773⟩,⟨Z1541,(R Z6161 u71 71),Z1541,Z1541⟩,⟨Z2411,(R Z7345 u104 104),Z2411,Z2411⟩,Z3252⟩,⟨⟨(R Z985 u81 81),Z5089,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1657,Z6496,Z1657,Z1657⟩,⟨(R u52 Z2650 52),Z7640,(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3388⟩⟩,⟨⟨⟨(R (R Z405 u70 70) u104 104),Z3724,(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨Z1252,(R Z5647 u56 56),Z1252,Z1252⟩,⟨(R u121 Z2109 121),Z6787,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R (R Z2911 u104 104) u116 116)⟩,⟨⟨Z671,(R Z4539 u56 56),Z671,Z671⟩,⟨(R u85 Z1475 85),Z5986,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u101 Z2310 101),(R Z7115 u71 71),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3149 121)⟩,⟨⟨Z804,(R Z4849 u8 8),Z804,Z804⟩,⟨(R u27 Z1565 27),(R Z6262 u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2439,Z7383,Z2439,Z2439⟩,Z3280⟩,⟨⟨(R u85 Z1070 85),Z5147,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1762 u97 97),(R Z6537 u104 104),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u37 Z2714 37),Z7677,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3574,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1136,(R Z5386 u56 56),Z1136,Z1136⟩,⟨(R u99 Z1848 99),(R Z6621 u104 104),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2781,Z7725,Z2781,Z2781⟩⟩,⟨⟨(R u27 Z522 27),Z3817,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1373 27),Z5751,(R u27 Z1373 27),(R u27 Z1373 27)⟩,⟨(R u108 Z2197 108),(R Z6840 u104 104),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z2944 121)⟩,⟨⟨Z701,(R Z4762 u8 8),Z701,Z701⟩,⟨Z1509,(R Z6106 u71 71),Z1509,Z1509⟩,⟨Z2358,(R (R Z7151 u71 71) u104 104),Z2358,Z2358⟩,Z3193⟩,⟨⟨Z825,(R Z4888 u8 8),Z825,Z825⟩,⟨Z1621,Z6325,Z1621,Z1621⟩,⟨(R u108 Z2480 108),Z7439,(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3311⟩⟩,⟨⟨⟨Z173,Z3619,Z173,Z173⟩,⟨Z1183,Z5457,Z1183,Z1183⟩,⟨(R u101 Z1937 101),Z6702,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2805,Z7766,Z2805,Z2805⟩⟩,⟨⟨(R Z590 u44 44),Z3863,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1391 91),Z5852,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2259 108),Z6876,(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u121 Z2980 121)⟩,⟨⟨Z744,(R Z4789 u8 8),Z744,Z744⟩,⟨Z1527,(R (R Z6137 u71 71) u104 104),Z1527,Z1527⟩,⟨Z2382,Z7302,Z2382,Z2382⟩,Z3209⟩,⟨⟨(R u82 (R Z932 u81 81) 82),Z5019,(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨Z1644,Z6469,Z1644,Z1644⟩,⟨Z2584,Z7476,Z2584,Z2584⟩,Z3353⟩⟩,⟨⟨⟨Z318,Z3689,Z318,Z318⟩,⟨Z1235,Z5587,Z1235,Z1235⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z6768,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨Z2855,Z7841,Z2855,Z2855⟩⟩,⟨⟨Z647,(R (R Z4035 u8 8) u56 56),Z647,Z647⟩,⟨(R u91 Z1425 91),Z5946,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2276,(R Z7072 u71 71),Z2276,Z2276⟩,(R Z3100 u116 116)⟩,⟨⟨Z777,(R Z4819 u8 8),Z777,Z777⟩,⟨Z1546,(R Z6168 u71 71),Z1546,Z1546⟩,⟨Z2418,Z7352,Z2418,Z2418⟩,Z3260⟩,⟨⟨Z1006,(R Z5098 u56 56),Z1006,Z1006⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6504 u104 104),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u52 Z2657 52),Z7647,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z443 65),Z3746,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5661,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u10 Z2124 10),Z6792,(R u10 Z2124 10),(R u10 Z2124 10)⟩,(R u57 Z2924 57)⟩,⟨⟨(R u10 (R u6 Z676 6) 10),(R Z4733 u8 8),(R u10 (R u6 Z676 6) 10),(R u10 (R u6 Z676 6) 10)⟩,⟨(R u85 Z1482 85),(R Z5997 u104 104),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u101 Z2317 101),(R (R Z7120 u71 71) u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3160⟩,⟨⟨Z809,(R Z4857 u8 8),Z809,Z809⟩,⟨(R u27 Z1572 27),Z6272,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2449,Z7389,Z2449,Z2449⟩,Z3292⟩,⟨⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),(R Z5174 u56 56),(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R u99 Z1798 99),Z6548,(R u99 Z1798 99),(R u99 Z1798 99)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7686,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3477⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36885 ok36885)
