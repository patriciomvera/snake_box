import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s35299 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293455) (lf 12617908284) (lf 57349)) (node (lf 88253503491431971867082756) (lf 864777999202385950) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228243487) (lf 1116998270368809024) (lf 4228243487) (lf 4228243487)) (node (lf 8657838161) (lf 11006828580) (lf 8657838161) (lf 8657838161))) (node (node (lf 9740205143286557491204) (lf 3547567) (lf 936857585956028486) (lf 9740205143286557491204)) (node (lf 1417261) (lf 810743599766863918) (lf 1417261) (lf 1417261)) (node (lf 1646791) (lf 8412490002516081475612) (lf 1646791) (lf 1646791)) (node (lf 8255299691) (lf 7231763262812585050120) (lf 8255299691) (lf 8255299691))) (node (node (lf 1812111379) (lf 3473779) (lf 1812111379) (lf 1812111379)) (node (lf 417827) (lf 954868683447631936) (lf 417827) (lf 417827)) (node (lf 184723389923400) (lf 8264916056523206393896) (lf 184723389923400) (lf 184723389923400)) (node (lf 2056371) (lf 11812306956) (lf 2056371) (lf 2056371))) (node (node (lf 102815008792731) (lf 783709907374686232) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094124059) (lf 1144037463741677664) (lf 4094124059) (lf 4094124059)) (node (lf 16711753881) (lf 9298185936127558189114) (lf 16711753881) (lf 16711753881)) (node (lf 8658067517) (lf 8781713106670514438158) (lf 8658067517) (lf 8658067517)))) (node (node (node (lf 1138823) (lf 3195163) (lf 114362363281476) (lf 1138823)) (node (lf 8412526040113556504708) (lf 1144021518340046878) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 869299194305118384) (lf 1144039659342381156) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 59930162274341) (lf 13960110160) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 7379454317793767399556) (lf 3342667) (lf 8707800059272789360708) (lf 7379454317793767399556)) (node (lf 103915460010125) (lf 1035935128356700206) (lf 103915460010125) (lf 103915460010125)) (node (lf 876611) (lf 7379535384781250838556) (lf 876611) (lf 876611)) (node (lf 15906726117) (lf 114358336749576) (lf 15906726117) (lf 15906726117))) (node (node (lf 117108525670547) (lf 3383707) (lf 117108525670547) (lf 117108525670547)) (node (lf 134702859460773) (lf 954873081494143048) (lf 134702859460773) (lf 134702859460773)) (node (lf 6107586579) (lf 6862999537914772619308) (lf 6107586579) (lf 6107586579)) (node (lf 16712114405) (lf 738667313292935180) (lf 16712114405) (lf 16712114405))) (node (node (lf 4093878293) (lf 1026927927625547800) (lf 4093878293) (lf 4093878293)) (node (lf 68723570860085) (lf 1135043458626453624) (lf 68723570860085) (lf 68723570860085)) (node (lf 14698569883) (lf 9298167937122211463254) (lf 14698569883) (lf 14698569883)) (node (lf 115457138711704186634747966) (lf 792723704303091732) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1409392645) (lf 3424553) (lf 14899216478) (lf 1409392645)) (node (lf 22542605918217) (lf 1008913530189774888) (lf 22542605918217) (lf 22542605918217)) (node (lf 11953868501719538221060) (lf 6862999526919656341528) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9003074083391570215076) (lf 1112503468176310308) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7527046286980976582794) (lf 3244381) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 61027123585039) (lf 963877534721294388) (lf 61027123585039) (lf 61027123585039)) (node (lf 1925259) (lf 9298113862040845713436) (lf 1925259) (lf 1925259)) (node (lf 17114718439) (lf 7231970428395444469768) (lf 17114718439) (lf 17114718439))) (node (node (lf 10268893331) (lf 107214061830190) (lf 10268893331) (lf 10268893331)) (node (lf 2023609) (lf 963886881576763476) (lf 2023609) (lf 2023609)) (node (lf 16443416725) (lf 9371846803936382615596) (lf 16443416725) (lf 16443416725)) (node (lf 2023655) (lf 8781713105571002810380) (lf 2023655) (lf 2023655))) (node (node (lf 52228882882575) (lf 878297595318222876) (lf 52228882882575) (lf 52228882882575)) (node (lf 106115557187741) (lf 1026906486611935260) (lf 106115557187741) (lf 106115557187741)) (node (lf 1567320846488993820) (lf 9396215820) (lf 1567320846488993820) (lf 1567320846488993820)) (node (lf 70927023611969) (lf 8707800032884510294036) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1105927) (lf 3408183) (lf 8781532974780047196196) (lf 1105927)) (node (lf 11879653541) (lf 864785695783780396) (lf 11879653541) (lf 11879653541)) (node (lf 8486466154191170060422) (lf 8264852999531353325596) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892553) (lf 5239505895649074839560) (lf 1892553) (lf 1892553))) (node (node (lf 97316511015053) (lf 3457383) (lf 97316511015053) (lf 97316511015053)) (node (lf 11879702697) (lf 954870335869190202) (lf 11879702697) (lf 11879702697)) (node (lf 7449862223) (lf 7379472335485979164702) (lf 7449862223) (lf 7449862223)) (node (lf 130857723101360) (lf 792711609138135052) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 10268893333) (lf 125357412974692) (lf 10268893333) (lf 10268893333)) (node (lf 4362543145) (lf 1117010364661170262) (lf 4362543145) (lf 4362543145)) (node (lf 16711868629) (lf 9298113871936450363438) (lf 16711868629) (lf 16711868629)) (node (lf 16980599019) (lf 129751902421006) (lf 16980599019) (lf 16980599019))) (node (node (lf 999903581552459918) (lf 1026927927893983260) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 139100905971869) (lf 1116987275252531244) (lf 139100905971869) (lf 139100905971869)) (node (lf 140202833862815) (lf 9932529684) (lf 140202833862815) (lf 140202833862815)) (node (lf 3514795) (lf 999895884635029530) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 155655) (lf 3473683) (lf 14899609694) (lf 155655)) (node (lf 99517413499043) (lf 954870333990141982) (lf 99517413499043) (lf 99517413499043)) (node (lf 17114341567) (lf 1008916277358231624) (lf 17114341567) (lf 17114341567)) (node (lf 1859683) (lf 1441911) (lf 1859683) (lf 1859683))) (node (node (lf 84122371432583) (lf 3260741) (lf 1071971072335528016) (lf 84122371432583)) (node (lf 4094009357) (lf 878307492130979886) (lf 4094009357) (lf 4094009357)) (node (lf 14027399365) (lf 6862972507520915324956) (lf 14027399365) (lf 14027399365)) (node (lf 15906726115) (lf 81372987424776) (lf 15906726115) (lf 15906726115))) (node (node (lf 7748434236364146507923) (lf 3375481) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466531) (lf 1008911878976176192) (lf 1466531) (lf 1466531)) (node (lf 15101206733) (lf 9297933724652820332584) (lf 15101206733) (lf 15101206733)) (node (lf 2007157) (lf 114358605185036) (lf 2007157) (lf 2007157))) (node (node (lf 8043492070650799079562) (lf 837753102903230488) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 855787295844221082) (lf 1117018065000661092) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1117010369560772760) (lf 9371900862525073948744) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 139105067180221) (lf 7231817312605183361044) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1204363) (lf 3359007) (lf 13154385988) (lf 1204363)) (node (lf 6912548903) (lf 878297596123529256) (lf 6912548903) (lf 6912548903)) (node (lf 106115490054320) (lf 6346382606463792283672) (lf 106115490054320) (lf 106115490054320)) (node (lf 15369789605) (lf 15838576691) (lf 15369789605) (lf 15369789605))) (node (node (lf 1155085) (lf 3260753) (lf 8781587036667273412678) (lf 1155085)) (node (lf 846773498580074636) (lf 1135014320159031342) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1679555) (lf 8412553052910864777244) (lf 1679555) (lf 1679555)) (node (lf 16980484269) (lf 9127854088) (lf 16980484269) (lf 16980484269))) (node (node (lf 117110136316053) (lf 83572548526104) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424759972) (lf 1008916277022687304) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134419) (lf 7084387488397454164012) (lf 14430134419) (lf 14430134419)) (node (lf 16980549845) (lf 7231970430594467725324) (lf 16980549845) (lf 16980549845))) (node (node (lf 103914386186381) (lf 1134990678310223896) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738221977645) (lf 1144052856904466556) (lf 35738221977645) (lf 35738221977645)) (node (lf 8389402715) (lf 9298276029010826690656) (lf 8389402715) (lf 8389402715)) (node (lf 140204578824383) (lf 7674584206371291693076) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 4630683653) (lf 3162411) (lf 882802294994272292) (lf 4630683653)) (node (lf 1333088032240467976) (lf 1035935127954047016) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 8412670172896167502018) (lf 8264979098121896673304) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13208400242012121219142) (lf 108863665078342) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1216014783430647814) (lf 3162463) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 131403519221903) (lf 1026927929504596020) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027432077) (lf 9371909845535072895004) (lf 14027432077) (lf 14027432077)) (node (lf 17114718383) (lf 8781532959386884407304) (lf 17114718383) (lf 17114718383))) (node (node (lf 10671546515) (lf 107214867136570) (lf 10671546515) (lf 10671546515)) (node (lf 1564839) (lf 1035944471856726100) (lf 1564839) (lf 1564839)) (node (lf 12618104422856248672326) (lf 9298113870836938735660) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 13872528070710259515448) (lf 7305577264003856629774) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10551960982613777399830) (lf 878304192388087836) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 139100906021045) (lf 963857191340261406) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690001951) (lf 98418102992908) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926620958785) (lf 103364428267546) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 9597689991) (lf 3522871) (lf 8781587017975575740452) (lf 9597689991)) (node (lf 12416589993) (lf 954870334929666092) (lf 12416589993) (lf 12416589993)) (node (lf 40136939708425) (lf 6862945485923151052828) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876137) (lf 6936606350433440595976) (lf 1876137) (lf 1876137))) (node (node (lf 97316510998665) (lf 3244397) (lf 97316510998665) (lf 97316510998665)) (node (lf 11879686313) (lf 1026922978950807610) (lf 11879686313) (lf 11879686313)) (node (lf 14966989007) (lf 9297933719155262193694) (lf 14966989007) (lf 14966989007)) (node (lf 811091) (lf 81373255860236) (lf 811091) (lf 811091))) (node (node (lf 12416393365) (lf 136352529252472) (lf 12416393365) (lf 12416393365)) (node (lf 8120639529) (lf 1144031962425442390) (lf 8120639529) (lf 8120639529)) (node (lf 15101255833) (lf 7822257255745224917044) (lf 15101255833) (lf 15101255833)) (node (lf 17114816731) (lf 882802293517877262) (lf 17114816731) (lf 17114816731))) (node (node (lf 303139) (lf 1116999920441557020) (lf 303139) (lf 303139)) (node (lf 9298023808194401697948) (lf 1026916382216585262) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 140202699579551) (lf 98418103058452) (lf 140202699579551) (lf 140202699579551)) (node (lf 3227913) (lf 8781541976481743814682) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548883) (lf 3326229) (lf 107764756545596) (lf 548883)) (node (lf 125906229469349) (lf 1008913529518686238) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819226783) (lf 1135023663994601556) (lf 12819226783) (lf 12819226783)) (node (lf 15772475619) (lf 13153894451) (lf 15772475619) (lf 15772475619))) (node (node (lf 92919001391241) (lf 3211591) (lf 8707746011679214305340) (lf 92919001391241)) (node (lf 59927477723173) (lf 954870335063883822) (lf 59927477723173) (lf 59927477723173)) (node (lf 13490495625) (lf 8412499009715336232988) (lf 13490495625) (lf 13490495625)) (node (lf 1126030764565946594) (lf 84671522357256) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 46731190542357) (lf 3473785) (lf 46731190542357) (lf 46731190542357)) (node (lf 93089501971846011145191444) (lf 1035933476740448320) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14027399313) (lf 9150422822457658785832) (lf 14027399313) (lf 14027399313)) (node (lf 8121131061) (lf 9396289548) (lf 8121131061) (lf 8121131061))) (node (node (lf 1286173) (lf 900803497686532120) (lf 1286173) (lf 1286173)) (node (lf 1126004372998078618) (lf 1144039662764933220) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 778331) (lf 9298185943824139583560) (lf 778331) (lf 778331)) (node (lf 139105000128700) (lf 103364025614356) (lf 139105000128700) (lf 139105000128700)))) (node (node (node (lf 1597587) (lf 3178789) (lf 130855172161606) (lf 1597587)) (node (lf 11342766215) (lf 864783496760524840) (lf 11342766215) (lf 11342766215)) (node (lf 811075) (lf 6862945483724127797272) (lf 811075) (lf 811075)) (node (lf 15906676933) (lf 15972810803) (lf 15906676933) (lf 15906676933))) (node (node (lf 1206988891270258692) (lf 3359063) (lf 8781650092559614853200) (lf 1206988891270258692)) (node (lf 1062952877763625100) (lf 878304193998700596) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1695939) (lf 9371783744745506291740) (lf 1695939) (lf 1695939)) (node (lf 61030076833839) (lf 7305649318299359805448) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7822230218758660702340) (lf 86871083409438) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 466967) (lf 1035937878545055816) (lf 466967) (lf 466967)) (node (lf 7852433477) (lf 8265006130714777223212) (lf 7852433477) (lf 7852433477)) (node (lf 16443416757) (lf 8707745985290935238668) (lf 16443416757) (lf 16443416757))) (node (node (lf 103364630364308) (lf 711654512359882780) (lf 103364630364308) (lf 103364630364308)) (node (lf 68723839311901) (lf 756690508969213980) (lf 68723839311901) (lf 68723839311901)) (node (lf 8389402709) (lf 9127780360) (lf 8389402709) (lf 8389402709)) (node (lf 1148555360443547838) (lf 936845489449074708) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 11074084997) (lf 3326251) (lf 1062946280089419812) (lf 11074084997)) (node (lf 97318121824421) (lf 1135014319756378152) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412670172895966150788) (lf 8265006119719660945432) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911075) (lf 122057602613299) (lf 16040911075) (lf 16040911075))) (node (node (lf 96217938927759) (lf 3490145) (lf 96217938927759) (lf 96217938927759)) (node (lf 1071961176731410598) (lf 1116999922052169780) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1695823) (lf 9371954881531346681884) (lf 1695823) (lf 1695823)) (node (lf 16040960209) (lf 8781541966586139164680) (lf 16040960209) (lf 16040960209))) (node (node (lf 7895918115861830975622) (lf 109964250185800) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023591) (lf 1135023663659057236) (lf 2023591) (lf 2023591)) (node (lf 14967038163) (lf 9150593961442522431532) (lf 14967038163) (lf 14967038163)) (node (lf 2039993) (lf 8191048001141289992206) (lf 2039993) (lf 2039993))) (node (node (lf 105014032031887) (lf 900827138327379996) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557138605) (lf 1144001176435408926) (lf 106115557138605) (lf 106115557138605)) (node (lf 105784551419033653416149022) (lf 1112511163147206668) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195139) (lf 122056126218266) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10134610055) (lf 3506491) (lf 882808892869345340) (lf 10134610055)) (node (lf 3959808045) (lf 1026915282369413164) (lf 3959808045) (lf 3959808045)) (node (lf 1477224663142154248) (lf 9297915703657241051164) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1646761) (lf 8190984947447971807240) (lf 1646761) (lf 1646761))) (node (node (lf 792713258540826760) (lf 3211631) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 106114751733905) (lf 1116994971498381370) (lf 106114751733905) (lf 106114751733905)) (node (lf 13893165199) (lf 9297996769550045495326) (lf 13893165199) (lf 13893165199)) (node (lf 2007267) (lf 7305577262904345001996) (lf 2007267) (lf 2007267))) (node (node (lf 32437673631771) (lf 139651064135806) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416622745) (lf 1035951068926492768) (lf 12416622745) (lf 12416622745)) (node (lf 16711950549) (lf 9297996781644673400884) (lf 16711950549) (lf 16711950549)) (node (lf 9372081034554964132026) (lf 7305757407988951777294) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 15235063971) (lf 1144021518205829148) (lf 15235063971) (lf 15235063971)) (node (lf 1564735) (lf 864793392700719162) (lf 1564735) (lf 1564735)) (node (lf 9371954918371161194654) (lf 10335739930) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3244301) (lf 103365099356196) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138821) (lf 3473689) (lf 129754989428796) (lf 1138821)) (node (lf 6641602578041397330052) (lf 1116999920575774750) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1441187619047702584) (lf 1135030261064368224) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 59930162520133) (lf 13289021510) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 7379382255801213173892) (lf 3195211) (lf 8781541995173441486908) (lf 7379382255801213173892)) (node (lf 97318390243469) (lf 1008913530592428078) (lf 97318390243469) (lf 97318390243469)) (node (lf 1646729) (lf 9371729701549977747484) (lf 1646729) (lf 1646729)) (node (lf 1639370194860933164) (lf 11812274184) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 83418980840616371656237074) (lf 3219847) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 103916265447589) (lf 1135012668542779456) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107603027) (lf 9298113868637915480104) (lf 6107603027) (lf 6107603027)) (node (lf 7852564565) (lf 7305649320498383061004) (lf 7852564565) (lf 7852564565))) (node (node (lf 1946378253) (lf 963853892469833752) (lf 1946378253) (lf 1946378253)) (node (lf 35738222026781) (lf 1135033563021803622) (lf 35738222026781) (lf 35738222026781)) (node (lf 6376087579) (lf 9298167936022699835476) (lf 6376087579) (lf 6376087579)) (node (lf 2089087) (lf 122055723565076) (lf 2089087) (lf 2089087)))) (node (node (node (lf 872488965) (lf 3309861) (lf 130855843250256) (lf 872488965)) (node (lf 11745419399) (lf 954855489308098600) (lf 11745419399) (lf 11745419399)) (node (lf 1859779) (lf 8264916047727113371672) (lf 1859779) (lf 1859779)) (node (lf 15369543845) (lf 2023552) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552966797) (lf 3490135) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228243471) (lf 900827139937992756) (lf 4228243471) (lf 4228243471)) (node (lf 1794243) (lf 9298059818845317169180) (lf 1794243) (lf 1794243)) (node (lf 13503584176538449985582) (lf 891809492369981448) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 2080579607) (lf 94567664803884) (lf 2080579607) (lf 2080579607)) (node (lf 1515699) (lf 1135017070347386952) (lf 1515699) (lf 1515699)) (node (lf 14295916693) (lf 7896107278036934131756) (lf 14295916693) (lf 14295916693)) (node (lf 974951) (lf 8781541968785162420236) (lf 974951) (lf 974951))) (node (node (lf 1302559) (lf 774704907143184412) (lf 1302559) (lf 1302559)) (node (lf 68723570745373) (lf 864776900026302492) (lf 68723570745373) (lf 68723570745373)) (node (lf 1567320846489043028) (lf 1112497968739041288) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 70927023841377) (lf 8707709960891962720276) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 13221601413) (lf 3424565) (lf 8707709969688055742500) (lf 13221601413)) (node (lf 11879653543) (lf 878297596391964716) (lf 11879653543) (lf 11879653543)) (node (lf 98531217785703672605851654) (lf 9371954879332323426328) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870067985174806694) (lf 1112511166905303108) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7600842263877932630150) (lf 3457381) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1071961176664227982) (lf 1144021519816441908) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436465167) (lf 9298275991627431346204) (lf 5436465167) (lf 5436465167)) (node (lf 1941713) (lf 8781650052977196253192) (lf 1941713) (lf 1941713))) (node (node (lf 1261038683667218452) (lf 117660831580246) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4362543157) (lf 1008923973604081750) (lf 4362543157) (lf 4362543157)) (node (lf 14430036119) (lf 9372062976718496792620) (lf 14430036119) (lf 14430036119)) (node (lf 8389615675) (lf 107761669537806) (lf 8389615675) (lf 8389615675))) (node (node (lf 122608365592719) (lf 963877533110681628) (lf 122608365592719) (lf 122608365592719)) (node (lf 139101174472877) (lf 864785696119324716) (lf 139101174472877) (lf 139101174472877)) (node (lf 123710025195679) (lf 9529876494) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326211) (lf 6936714446720102334490) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13356032135) (lf 3350935) (lf 891820490170613828) (lf 13356032135)) (node (lf 1342130966160048162) (lf 1135001673426501676) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 110514274869385) (lf 7084324429206577840156) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742819) (lf 78074452492296) (lf 7315742819) (lf 7315742819))) (node (node (lf 936845489248256136) (lf 3482023) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 7084346957107568115856) (lf 1144016569262653498) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1712209) (lf 6862963506918730334248) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 7231817308207136849932) (lf 2023651) (lf 2023651))) (node (node (lf 10404368998033204142098) (lf 756688309610414104) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 16711688377) (lf 1135030260728823904) (lf 16711688377) (lf 16711688377)) (node (lf 16711852185) (lf 9371846811632964010042) (lf 16711852185) (lf 16711852185)) (node (lf 68727732019261) (lf 7674737325460087685134) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 29140078370853) (lf 878297595452440606) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523358271) (lf 1116994971833925690) (lf 8523358271) (lf 8523358271)) (node (lf 1843297) (lf 96767358984218) (lf 1843297) (lf 1843297)) (node (lf 3162383) (lf 122056797306916) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 155653) (lf 3326223) (lf 13154779204) (lf 155653)) (node (lf 88255274378863047984037892) (lf 878307491057238046) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575611) (lf 1135012668878323776) (lf 12953575611) (lf 12953575611)) (node (lf 1585337444088922192) (lf 16577232932) (lf 1585337444088922192) (lf 1585337444088922192))) (node (node (lf 9740205152082650513412) (lf 3178821) (lf 999907980739330118) (lf 9740205152082650513412)) (node (lf 4094009381) (lf 878300895061114926) (lf 4094009381) (lf 4094009381)) (node (lf 13490512009) (lf 9150359765465805717532) (lf 13490512009) (lf 13490512009)) (node (lf 909419) (lf 7305550239107557474312) (lf 909419) (lf 909419))) (node (node (lf 82814444134824463330082835) (lf 3506547) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 417811) (lf 954870336271843392) (lf 417811) (lf 417811)) (node (lf 184724396580942) (lf 8412490009113151242280) (lf 184724396580942) (lf 184724396580942)) (node (lf 1859763) (lf 103363488743436) (lf 1859763) (lf 1859763))) (node (node (lf 120407194837147) (lf 878297595049787416) (lf 120407194837147) (lf 120407194837147)) (node (lf 94905178124558541550665754) (lf 1035953267949748324) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1117015867253227720) (lf 9150620990736868098106) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 8389566573) (lf 1062927585975828494) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 1204359) (lf 3277083) (lf 122058944790596) (lf 1204359)) (node (lf 8412526040113757855876) (lf 774711504212951080) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115624304824) (lf 1135043455203901560) (lf 106115624304824) (lf 106115624304824)) (node (lf 13134604257418382426148) (lf 13959618640) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 1155211) (lf 3178833) (lf 8781713136357328388164) (lf 1155211)) (node (lf 130304812884133) (lf 1116988374428614702) (lf 130304812884133) (lf 130304812884133)) (node (lf 876635) (lf 7822257242551085383708) (lf 876635) (lf 876635)) (node (lf 16980484325) (lf 122054918258696) (lf 16980484325) (lf 16980484325))) (node (node (lf 99516339658901) (lf 3441023) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702859460757) (lf 954873085252239432) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430150867) (lf 7084360466799689891884) (lf 14430150867) (lf 14430150867)) (node (lf 16712114389) (lf 846773496364630028) (lf 16712114389) (lf 16712114389))) (node (node (lf 4093878285) (lf 1035911486507892760) (lf 4093878285) (lf 4093878285)) (node (lf 33539064438813) (lf 1144050654123114616) (lf 33539064438813) (lf 33539064438813)) (node (lf 16846119067) (lf 9150621006130030886998) (lf 16846119067) (lf 16846119067)) (node (lf 115457138711704186634616894) (lf 6936714443421567451156) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 2483134469) (lf 3457321) (lf 130857722298476) (lf 2483134469)) (node (lf 31338833158153) (lf 1026913083346157608) (lf 31338833158153) (lf 31338833158153)) (node (lf 11953940559313576148996) (lf 9150395792063801491480) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892455) (lf 1112519960850972708) (lf 1892455) (lf 1892455))) (node (node (lf 7527046286980775231620) (lf 3277149) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11142328850567594819598) (lf 1008905281906409524) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8634058124478226382986) (lf 8265105201110486532124) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 16040911055) (lf 7305757404690416893960) (lf 16040911055) (lf 16040911055))) (node (node (lf 10671562903) (lf 98965711314996) (lf 10671562903) (lf 10671562903)) (node (lf 1564851) (lf 1008922877850550356) (lf 1564851) (lf 1564851)) (node (lf 134704470204565) (lf 7896161321232462676012) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023639) (lf 1062926486464200716) (lf 2023639) (lf 2023639))) (node (node (lf 52231030431759) (lf 810733704162213916) (lf 52231030431759) (lf 52231030431759)) (node (lf 139101174472891) (lf 1116978479159509020) (lf 139101174472891) (lf 139101174472891)) (node (lf 1826911) (lf 16577036300) (lf 1826911) (lf 1826911)) (node (lf 70926889590881) (lf 936830094944108564) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1006706695) (lf 3424567) (lf 7674737337554715590692) (lf 1006706695)) (node (lf 12416524453) (lf 878307491996762156) (lf 12416524453) (lf 12416524453)) (node (lf 8486466157489704943750) (lf 9371657643955939688476) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892521) (lf 5460866824533992112136) (lf 1892521) (lf 1892521))) (node (node (lf 114908697059469) (lf 3539303) (lf 114908697059469) (lf 114908697059469)) (node (lf 106114751783057) (lf 963872584167505978) (lf 106114751783057) (lf 106114751783057)) (node (lf 6375989263) (lf 7822194193255813709854) (lf 6375989263) (lf 6375989263)) (node (lf 1007733) (lf 7231763265011608305676) (lf 1007733) (lf 1007733))) (node (node (lf 10268893321) (lf 126453502009446) (lf 10268893321) (lf 10268893321)) (node (lf 4362543129) (lf 1117010368419266646) (lf 4362543129) (lf 4362543129)) (node (lf 14430150809) (lf 9298167915131978907694) (lf 14430150809) (lf 14430150809)) (node (lf 16980599003) (lf 130851414065166) (lf 16980599003) (lf 16980599003))) (node (node (lf 999903581552427150) (lf 1035913685531148316) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 139100905906333) (lf 1135001673762045996) (lf 139100905906333) (lf 139100905906333)) (node (lf 140202699612375) (lf 12013699092) (lf 140202699612375) (lf 140202699612375)) (node (lf 3383707) (lf 1071953478673088538) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286727) (lf 3178773) (lf 15839133804) (lf 286727)) (node (lf 125906229436579) (lf 963857191004717086) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819325103) (lf 1135017066924834888) (lf 12819325103) (lf 12819325103)) (node (lf 6913040483) (lf 2023600) (lf 6913040483) (lf 6913040483))) (node (node (lf 110511187370119) (lf 3293509) (lf 1062971569662165086) (lf 110511187370119)) (node (lf 7315365933) (lf 900815592314437678) (lf 7315365933) (lf 7315365933)) (node (lf 114912455598217) (lf 7379481341585722294300) (lf 114912455598217) (lf 114912455598217)) (node (lf 16846266603) (lf 6051198663690790535176) (lf 16846266603) (lf 16846266603))) (node (node (lf 1220629) (lf 3408249) (lf 1220629) (lf 1220629)) (node (lf 1466515) (lf 1008913531800387648) (lf 1466515) (lf 1466515)) (node (lf 14027432081) (lf 9371720700947792756776) (lf 14027432081) (lf 14027432081)) (node (lf 8389599349) (lf 122055186694156) (lf 8389599349) (lf 8389599349))) (node (node (lf 8043618172539944263818) (lf 878304192119652376) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1126004373065261234) (lf 1135032459752079460) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1117015867253129368) (lf 9371909869724328706120) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 139104664527037) (lf 8707556838504631844884) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1335435) (lf 3408159) (lf 114362497499206) (lf 1335435)) (node (lf 6912598055) (lf 810740301231980584) (lf 6912598055) (lf 6912598055)) (node (lf 565315) (lf 6862891440528599253016) (lf 565315) (lf 565315)) (node (lf 130307497681093) (lf 15839158380) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 147336437276676) (lf 3293521) (lf 8781650087062056714310) (lf 147336437276676)) (node (lf 1062952877965025444) (lf 1144009972192886830) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1794253) (lf 8486340029205837201436) (lf 1794253) (lf 1794253)) (node (lf 15906480301) (lf 792723703497785352) (lf 15906480301) (lf 15906480301))) (node (node (lf 117110136348821) (lf 107212585435160) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424759956) (lf 1008916280780783688) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8043744303020015894674) (lf 7822257251347178405932) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980549813) (lf 846753704350023692) (lf 16980549813) (lf 16980549813))) (node (node (lf 103914386137229) (lf 1135014318682636312) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738221977629) (lf 774702708455473176) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510305309) (lf 1112470480947937288) (lf 6510305309) (lf 6510305309)) (node (lf 140203773386943) (lf 8191093040436098662420) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 4630814725) (lf 3195179) (lf 891809494249029668) (lf 4630814725)) (node (lf 10920724715757726105608) (lf 1116985075893731368) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 7822338331541218279556) (lf 8412553050711841521688) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13208400242012121219110) (lf 135802975027270) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1216014783430770703) (lf 3211615) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 131403384938639) (lf 1035926879670681652) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906480325) (lf 8412724189696705167388) (lf 15906480325) (lf 15906480325)) (node (lf 140203773452463) (lf 7674737322161552801800) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14429642899) (lf 105562781081664) (lf 14429642899) (lf 14429642899)) (node (lf 1564823) (lf 1035944475614822484) (lf 1564823) (lf 1564823)) (node (lf 12618104422856248672278) (lf 9371900847131911159852) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1693419988264583224) (lf 8191020979543525720078) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 10551960982613777367054) (lf 864776899690758172) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 103916399599773) (lf 1008893187614048286) (lf 103916399599773) (lf 103916399599773)) (node (lf 69825498701855) (lf 846753699786547212) (lf 69825498701855) (lf 69825498701855)) (node (lf 14167680482238421467232) (lf 107762474844186) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 10134560903) (lf 3359035) (lf 936838891037130788) (lf 10134560903)) (node (lf 11879653513) (lf 963877534184423468) (lf 11879653513) (lf 11879653513)) (node (lf 44535120453641) (lf 7822176177757792567324) (lf 44535120453641) (lf 44535120453641)) (node (lf 16711983273) (lf 7231754255613330292744) (lf 16711983273) (lf 16711983273))) (node (node (lf 114908697043081) (lf 3260781) (lf 114908697043081) (lf 114908697043081)) (node (lf 106114751766673) (lf 1026927929907249210) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027448463) (lf 9371720695450234617886) (lf 14027448463) (lf 14027448463)) (node (lf 111830139851395718072385586) (lf 6051198665889813790732) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12416393353) (lf 138548129915004) (lf 12416393353) (lf 12416393353)) (node (lf 8120639513) (lf 1144031966183538774) (lf 8120639513) (lf 8120639513)) (node (lf 14430052505) (lf 7896044232040197341236) (lf 14430052505) (lf 14430052505)) (node (lf 17114816699) (lf 999895883829723150) (lf 17114816699) (lf 17114816699))) (node (node (lf 319523) (lf 1134992877333479452) (lf 319523) (lf 319523)) (node (lf 9298023808194401632412) (lf 864790094165835828) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 140202699514015) (lf 96766956331028) (lf 140202699514015) (lf 140202699514015)) (node (lf 3326217) (lf 8191291202118238208026) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548899) (lf 3375385) (lf 108864268189756) (lf 548899)) (node (lf 99517413499013) (lf 1026907585788018718) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325167) (lf 1008923973939626070) (lf 17114325167) (lf 17114325167)) (node (lf 15504007331) (lf 13154803780) (lf 15504007331) (lf 15504007331))) (node (node (lf 110511187435657) (lf 3227975) (lf 8781532987974186729532) (lf 110511187435657)) (node (lf 59926403915789) (lf 963865987097739310) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712329) (lf 8486285986010308657180) (lf 1712329) (lf 1712329)) (node (lf 1941613) (lf 6051225685288554807304) (lf 1941613) (lf 1941613))) (node (node (lf 46732801155093) (lf 3506553) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568025198314593337380) (lf 1035935129564659776) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101206673) (lf 9297996775047603634216) (lf 15101206673) (lf 15101206673)) (node (lf 8389566565) (lf 792723703766220812) (lf 8389566565) (lf 8389566565))) (node (node (lf 33537051025429) (lf 900827138058944536) (lf 33537051025429) (lf 33537051025429)) (node (lf 1548349) (lf 1117019160754192486) (lf 1548349) (lf 1548349)) (node (lf 745555) (lf 9372081006510169096264) (lf 745555) (lf 745555)) (node (lf 139105000063164) (lf 107762072190996) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 1597603) (lf 3195173) (lf 13288603718) (lf 1597603)) (node (lf 15503532199) (lf 878307491728326696) (lf 15503532199) (lf 15503532199)) (node (lf 1614019) (lf 6641602569237720039448) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 15973376110) (lf 15906676901) (lf 15906676901))) (node (node (lf 95117487743109) (lf 3408215) (lf 95117487743109) (lf 95117487743109)) (node (lf 1433647) (lf 864790093830291508) (lf 1433647) (lf 1433647)) (node (lf 1794255) (lf 8265042150715703230492) (lf 1794255) (lf 1794255)) (node (lf 69826438291503) (lf 7674584199774221926408) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7822230220957683957892) (lf 107212988088350) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 417815) (lf 1117002668079775816) (lf 417815) (lf 417815)) (node (lf 5704818709) (lf 9150449846254446313516) (lf 5704818709) (lf 5704818709)) (node (lf 9298276040562678857908) (lf 8781532961585907662860) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 103364630364300) (lf 878288799225069596) (lf 103364630364300) (lf 103364630364300)) (node (lf 33538661785629) (lf 774704907478728732) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510256157) (lf 16577003528) (lf 6510256157) (lf 6510256157)) (node (lf 1148553160883421374) (lf 999895884232376340) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 13221568645) (lf 3440943) (lf 1071953479344177188) (lf 13221568645)) (node (lf 92919941079177) (lf 1144006673658003496) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630279) (lf 9371846792941266337816) (lf 1630279) (lf 1630279)) (node (lf 15504007367) (lf 122057602818142) (lf 15504007367) (lf 15504007367))) (node (node (lf 113810124972175) (lf 3514795) (lf 113810124972175) (lf 113810124972175)) (node (lf 1071953480082833550) (lf 1135006071473012788) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5436465223) (lf 9150611967044938924060) (lf 5436465223) (lf 5436465223)) (node (lf 16040960177) (lf 8707800026287440527368) (lf 16040960177) (lf 16040960177))) (node (node (lf 1253401) (lf 116557897359444) (lf 1253401) (lf 1253401)) (node (lf 2023575) (lf 1135023667417153620) (lf 2023575) (lf 2023575)) (node (lf 14430134471) (lf 9298167914032467279916) (lf 14430134471) (lf 14430134471)) (node (lf 2056315) (lf 90169483231246) (lf 2056315) (lf 2056315))) (node (node (lf 122606218076303) (lf 954848892238331932) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557138589) (lf 774711504548495400) (lf 106115557138589) (lf 106115557138589)) (node (lf 105785658228184424664121374) (lf 1062947927746248716) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227907) (lf 129752707727386) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208351879) (lf 3522875) (lf 891816092124102716) (lf 11208351879)) (node (lf 7181033517) (lf 1026927928967725100) (lf 7181033517) (lf 7181033517)) (node (lf 1477224663142137864) (lf 6420241642551826022428) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1117019166727536808) (lf 8707493781512778776584) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 936828446616682632) (lf 3260783) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12953460905) (lf 1116999922454822970) (lf 12953460905) (lf 12953460905)) (node (lf 16040845519) (lf 9371846796239801221150) (lf 16040845519) (lf 16040845519)) (node (lf 2007251) (lf 7674512144379207122956) (lf 2007251) (lf 2007251))) (node (node (lf 50031738724379) (lf 702645114081869848) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622837) (lf 1035951072684589152) (lf 16711622837) (lf 16711622837)) (node (lf 15101239449) (lf 9298059832039456702516) (lf 15101239449) (lf 15101239449)) (node (lf 2072701) (lf 7305793436785970806798) (lf 2072701) (lf 2072701))) (node (node (lf 1017911383462019235) (lf 756691608145297438) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 4362592315) (lf 900822189719748666) (lf 4362592315) (lf 4362592315)) (node (lf 9371954918371161129118) (lf 16577151002) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3260685) (lf 107763145932836) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1204357) (lf 3490073) (lf 130854501072956) (lf 1204357)) (node (lf 8412526040113757855906) (lf 1134993976845107230) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1441222253865320504) (lf 1144037460319125600) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 59930162520101) (lf 13288529990) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 7379454313395251101828) (lf 3244363) (lf 8191246189211708604484) (lf 7379454313395251101828)) (node (lf 130304007577765) (lf 1026916381881040942) (lf 130304007577765) (lf 130304007577765)) (node (lf 745551) (lf 6862999529118679597084) (lf 745551) (lf 745551)) (node (lf 1639378441399517228) (lf 103363220307976) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 83418980840616371454885892) (lf 3391869) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103916265447573) (lf 1135014321366990912) (lf 103916265447573) (lf 103916265447573)) (node (lf 5704933395) (lf 9298167911833444024360) (lf 5704933395) (lf 5704933395)) (node (lf 7852564533) (lf 7674584201973245181964) (lf 7852564533) (lf 7852564533))) (node (node (lf 4093878299) (lf 1008889888743620632) (lf 4093878299) (lf 4093878299)) (node (lf 68723839311931) (lf 1144040758518464614) (lf 68723839311931) (lf 68723839311931)) (node (lf 14967070931) (lf 9298185950421209350228) (lf 14967070931) (lf 14967070931)) (node (lf 70927023726687) (lf 129752305074196) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1409359877) (lf 3326245) (lf 13959692368) (lf 1409359877)) (node (lf 15503581351) (lf 954870334661230632) (lf 15503581351) (lf 15503581351)) (node (lf 1613893) (lf 8412490000317058220056) (lf 1613893) (lf 1613893)) (node (lf 134706081079493) (lf 98418103189540) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 6346382602072256233604) (lf 3539287) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449600047) (lf 954862086377865268) (lf 7449600047) (lf 7449600047)) (node (lf 1925315) (lf 9371846795140289593372) (lf 1925315) (lf 1925315)) (node (lf 13503584176538181550126) (lf 999895883427069960) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5838675991) (lf 94567664214060) (lf 5838675991) (lf 5838675991)) (node (lf 1564857) (lf 1144024265844047944) (lf 1564857) (lf 1564857)) (node (lf 117112149942421) (lf 8265042159511796252716) (lf 117112149942421) (lf 117112149942421)) (node (lf 974935) (lf 8707800028486463782924) (lf 974935) (lf 974935))) (node (node (lf 17044242358287) (lf 774704902311346204) (lf 17044242358287) (lf 17044242358287)) (node (lf 95509714830349899516968988) (lf 900805697045331996) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1567305452923551772) (lf 1112503466297262088) (lf 1567305452923551772) (lf 1567305452923551772)) (node (lf 70927023841345) (lf 7674728321559367811092) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 11074183301) (lf 3473717) (lf 7305793448880598712356) (lf 11074183301)) (node (lf 11342766217) (lf 810742500255236140) (lf 11342766217) (lf 11342766217)) (node (lf 8486466157489772093634) (lf 6420178592157042720796) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1892581) (lf 1112503470458011718) (lf 1892581) (lf 1892581))) (node (node (lf 7600842271574581174410) (lf 3539301) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 106114751783085) (lf 864793392365174842) (lf 106114751783085) (lf 106114751783085)) (node (lf 6375989319) (lf 9372062967922403770396) (lf 6375989319) (lf 6375989319)) (node (lf 1941681) (lf 999873892657643528) (lf 1941681) (lf 1941681))) (node (node (lf 10330428896601853558792) (lf 123154967126112) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825639465) (lf 1008923977362178134) (lf 3825639465) (lf 3825639465)) (node (lf 9076798001593970114710) (lf 9372080991117006307372) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523833403) (lf 108861181181966) (lf 8523833403) (lf 8523833403))) (node (node (lf 855771350710796430) (lf 1008892087766876188) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 139101174472861) (lf 900814493138354220) (lf 139101174472861) (lf 139101174472861)) (node (lf 140202833862871) (lf 12013649934) (lf 140202833862871) (lf 140202833862871)) (node (lf 3416479) (lf 7231862351899992031258) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7305658333200028598407) (lf 3375425) (lf 999906881227702340) (lf 7305658333200028598407)) (node (lf 1342130966965370924) (lf 1135014320024813612) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14027399367) (lf 7379472334386467536924) (lf 14027399367) (lf 14027399367)) (node (lf 8255283307) (lf 6051171642093026263048) (lf 8255283307) (lf 8255283307))) (node (node (lf 936845489248239752) (lf 3359091) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1466419) (lf 1144021520219095098) (lf 1466419) (lf 1466419)) (node (lf 53331750412361) (lf 7379472340983537303592) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023635) (lf 7674539165976971395084) (lf 2023635) (lf 2023635))) (node (node (lf 10404369013426501156891) (lf 878294296514854936) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12416524441) (lf 1135030264486920288) (lf 12416524441) (lf 12416524441)) (node (lf 16711950537) (lf 9298113878533520130106) (lf 16711950537) (lf 16711950537)) (node (lf 8658067573) (lf 8707800029585975410702) (lf 8658067573) (lf 8658067573))) (node (node (lf 55528357437477) (lf 810734803673841694) (lf 55528357437477) (lf 55528357437477)) (node (lf 4228341807) (lf 1135009370343440442) (lf 4228341807) (lf 4228341807)) (node (lf 6510338129) (lf 1112511164086730778) (lf 6510338129) (lf 6510338129)) (node (lf 3211535) (lf 129753378816036) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 286725) (lf 3358995) (lf 13288996934) (lf 286725)) (node (lf 88255274414894044026257412) (lf 900806796221415454) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575599) (lf 1144019868133081152) (lf 12953575599) (lf 12953575599)) (node (lf 15101321425) (lf 1441843) (lf 15101321425) (lf 15101321425))) (node (node (lf 9740205152083657170950) (lf 3195205) (lf 1071965574777389126) (lf 9740205152083657170950)) (node (lf 3020201997) (lf 837765197531136046) (lf 3020201997) (lf 3020201997)) (node (lf 13490512009) (lf 9297933718055750565916) (lf 13490512009) (lf 13490512009)) (node (lf 876643) (lf 7674485120582419595272) (lf 876643) (lf 876643))) (node (node (lf 10134659219) (lf 3539315) (lf 10134659219) (lf 10134659219)) (node (lf 1482931) (lf 963875882702389312) (lf 1482931) (lf 1482931)) (node (lf 184724396580936) (lf 8486276985408123666472) (lf 184724396580936) (lf 184724396580936)) (node (lf 1728691) (lf 107761535320076) (lf 1728691) (lf 1728691))) (node (node (lf 120409073901723) (lf 810731505138958360) (lf 120409073901723) (lf 120409073901723)) (node (lf 105016045559963) (lf 1035953271707844708) (lf 105016045559963) (lf 105016045559963)) (node (lf 1008923978503880856) (lf 9298276008120105762874) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 8389500989) (lf 84672327663636) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 1335431) (lf 3293467) (lf 129755526299716) (lf 1335431)) (node (lf 1368103) (lf 878296496611885096) (lf 1368103) (lf 1368103)) (node (lf 106115624304816) (lf 1144050654458658936) (lf 106115624304816) (lf 106115624304816)) (node (lf 15906676963) (lf 16577593424) (lf 15906676963) (lf 15906676963))) (node (node (lf 1171595) (lf 3211601) (lf 8191291226307494019142) (lf 1171595)) (node (lf 130303739076749) (lf 1116999921649516590) (lf 130303739076749) (lf 130303739076749)) (node (lf 1486246157188972610) (lf 7896044218846057807900) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 15906676941) (lf 129751499767816) (lf 15906676941) (lf 15906676941))) (node (node (lf 117108525703317) (lf 3211649) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702322458773) (lf 963880280748900424) (lf 134702322458773) (lf 134702322458773)) (node (lf 14698586323) (lf 7379508371979579588652) (lf 14698586323) (lf 14698586323)) (node (lf 16712114357) (lf 882802293383659532) (lf 16712114357) (lf 16712114357))) (node (node (lf 86322065875085) (lf 1116976279800709144) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570860077) (lf 1144050657881211000) (lf 68723570860077) (lf 68723570860077)) (node (lf 1126021967331868826) (lf 9298185957018279116896) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 115457101795695841518534718) (lf 7231862348601457147924) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630618117) (lf 3506473) (lf 15838740588) (lf 4630618117)) (node (lf 10920724715757726105608) (lf 1026927928699289640) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 11953940565910645915652) (lf 9297969744653746339864) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 61029808365639) (lf 103366106939452) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1171471) (lf 3293533) (lf 1171471) (lf 1171471)) (node (lf 97318524477583) (lf 1008913530995081268) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432133) (lf 9150548916650155622428) (lf 14027432133) (lf 14027432133)) (node (lf 16040911023) (lf 8781496930589865377800) (lf 16040911023) (lf 16040911023))) (node (node (lf 10268893319) (lf 107214464483380) (lf 10268893319) (lf 10268893319)) (node (lf 1466535) (lf 1026937272601968724) (lf 1466535) (lf 1466535)) (node (lf 1098995421161226388) (lf 8265096202707324796972) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2039929) (lf 81373390077966) (lf 2039929) (lf 2039929))) (node (node (lf 10551816850382935736334) (lf 878300893853155356) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 103916399665325) (lf 1134992877669023772) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825498701915) (lf 738667308125552652) (lf 69825498701915) (lf 69825498701915)) (node (lf 70926889590849) (lf 90170288537626) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 4764803079) (lf 3473719) (lf 8781541981979301953572) (lf 4764803079)) (node (lf 11342749833) (lf 900827139401121836) (lf 11342749833) (lf 11342749833)) (node (lf 1646665) (lf 6346436651858344083484) (lf 1646665) (lf 1646665)) (node (lf 2040037) (lf 76974940848136) (lf 2040037) (lf 2040037))) (node (node (lf 97316511015049) (lf 3178861) (lf 97316511015049) (lf 97316511015049)) (node (lf 12953460911) (lf 1008908580441292858) (lf 12953460911) (lf 12953460911)) (node (lf 7449731087) (lf 7895981169550786134046) (lf 7449731087) (lf 7449731087)) (node (lf 958563) (lf 8190993956846249820172) (lf 958563) (lf 958563))) (node (node (lf 101715094446217) (lf 126456924602470) (lf 101715094446217) (lf 101715094446217)) (node (lf 8120705081) (lf 1135024763170685014) (lf 8120705081) (lf 8120705081)) (node (lf 15101255881) (lf 7084387492795500675124) (lf 15101255881) (lf 15101255881)) (node (lf 16980598971) (lf 9530507278) (lf 16980598971) (lf 16980598971))) (node (node (lf 8191210140077751713934) (lf 1035935127148740636) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 7084401006900703232156) (lf 1144008873016803372) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 122610245099679) (lf 9933086740) (lf 122610245099679) (lf 122610245099679)) (node (lf 3178761) (lf 7231970438291049119770) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548871) (lf 3227925) (lf 15973351534) (lf 548871)) (node (lf 99517413531813) (lf 963877533244899358) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819325087) (lf 1144024266179592264) (lf 12819325087) (lf 12819325087)) (node (lf 15504023779) (lf 12617932860) (lf 15504023779) (lf 15504023779))) (node (node (lf 84122371432581) (lf 3342661) (lf 1071978768916922462) (lf 84122371432581)) (node (lf 7315234829) (lf 900827139535339566) (lf 7315234829) (lf 7315234829)) (node (lf 1646789) (lf 7822203199355556839452) (lf 1646789) (lf 1646789)) (node (lf 16040943843) (lf 7305577260705321746440) (lf 16040943843) (lf 16040943843))) (node (node (lf 46730922074131) (lf 3424633) (lf 46730922074131) (lf 46730922074131)) (node (lf 1482805) (lf 1026926277485690944) (lf 1482805) (lf 1482805)) (node (lf 15101206729) (lf 6862999535715749363752) (lf 15101206729) (lf 15101206729)) (node (lf 8121131109) (lf 129751768203276) (lf 8121131109) (lf 8121131109))) (node (node (lf 8043618171440365453450) (lf 864774700667502616) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227824150620029082) (lf 1135032463510175844) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1117015867118911640) (lf 9298167929425630068808) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 139105000128748) (lf 90169885884436) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 1597579) (lf 3440927) (lf 122059079008326) (lf 1597579)) (node (lf 11342766243) (lf 878300894658461736) (lf 11342766243) (lf 11342766243)) (node (lf 581699) (lf 8264843990133075312664) (lf 581699) (lf 581699)) (node (lf 125909316706469) (lf 15838666860) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 147337511018500) (lf 3342673) (lf 999907977518104646) (lf 147337511018500)) (node (lf 1062946280693858444) (lf 1144021519413788718) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1925325) (lf 9150422815860589019164) (lf 1925325) (lf 1925325)) (node (lf 9298226494919463764140) (lf 6936714436824497684488) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 6641530511650192507012) (lf 85771571781660) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002839869819446395028) (lf 1026930675532202056) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1744981) (lf 9297996777246626889772) (lf 1744981) (lf 1744981)) (node (lf 16443547861) (lf 7305793435686459179020) (lf 16443547861) (lf 16443547861))) (node (node (lf 846763051944411276) (lf 1143997877564981272) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 68723839311925) (lf 1116976280136253464) (lf 68723839311925) (lf 68723839311925)) (node (lf 8389353557) (lf 9127223304) (lf 8389353557) (lf 8389353557)) (node (lf 1148555360443678942) (lf 8781388850795878055956) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 9463472261) (lf 3244331) (lf 936845490522816548) (lf 9463472261)) (node (lf 1333096278779019272) (lf 1116999921246863400) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 8412634141899923931268) (lf 9150422813661565763608) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13208400238163494748198) (lf 114361223217232) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 9961593105864873598982) (lf 3277151) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 131404458745999) (lf 1035935128759353396) (lf 131404458745999) (lf 131404458745999)) (node (lf 13758931085) (lf 9150593952646429409308) (lf 13758931085) (lf 13758931085)) (node (lf 9372022478413690945710) (lf 8191246156226359771144) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10671546503) (lf 107215269789760) (lf 10671546503) (lf 10671546503)) (node (lf 2023615) (lf 1117009265149542484) (lf 2023615) (lf 2023615)) (node (lf 12618104419007622332438) (lf 8265105209906579554348) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1693423836756623416) (lf 84671925010446) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 87421577519247) (lf 878307490923020316) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100906021037) (lf 1116979578671136798) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825364418591) (lf 846753703746043916) (lf 69825364418591) (lf 69825364418591)) (node (lf 14167680482238421270592) (lf 108861986488346) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 11208302727) (lf 3391803) (lf 999889285820432420) (lf 11208302727)) (node (lf 12416524425) (lf 1008900883859898412) (lf 12416524425) (lf 12416524425)) (node (lf 44535120437257) (lf 8264898035527627112476) (lf 44535120437257) (lf 44535120437257)) (node (lf 2040009) (lf 7305541231908302716936) (lf 2040009) (lf 2040009))) (node (node (lf 114910844559501) (lf 3309933) (lf 114910844559501) (lf 114910844559501)) (node (lf 12953460909) (lf 1035930178205564986) (lf 12953460909) (lf 12953460909)) (node (lf 14966972615) (lf 6862999530218191224862) (lf 14966972615) (lf 14966972615)) (node (lf 2023669) (lf 6936642381429482881036) (lf 2023669) (lf 2023669))) (node (node (lf 828746454143238280) (lf 138551552508028) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526453) (lf 1026943869671735392) (lf 12953526453) (lf 12953526453)) (node (lf 16711868569) (lf 8264979113515059462196) (lf 16711868569) (lf 16711868569)) (node (lf 16846250171) (lf 1071953477867782158) (lf 16846250171) (lf 16846250171))) (node (node (lf 811043) (lf 1135014318951071772) (lf 811043) (lf 811043)) (node (lf 9298010295745849426076) (lf 900818891184865332) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9371954918371161194702) (lf 10335182874) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3178765) (lf 8707800036183045177370) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 9518817198302440767492) (lf 3408153) (lf 114361826410556) (lf 9518817198302440767492)) (node (lf 125906229502117) (lf 1026927928028200990) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325151) (lf 1144031962760986710) (lf 17114325151) (lf 17114325151)) (node (lf 8634112179769926238370) (lf 13154312260) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 110512261177481) (lf 3490121) (lf 882808889648119868) (lf 110512261177481)) (node (lf 59927477723149) (lf 963877534318641198) (lf 59927477723149) (lf 59927477723149)) (node (lf 14027399305) (lf 9150368772665060474908) (lf 14027399305) (lf 14027399305)) (node (lf 68726792429613) (lf 8191047997842755108872) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 46732801187861) (lf 3539321) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568025198314593337364) (lf 1116998270033264704) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8265082710607389065360) (lf 9371846801737359360040) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8389566549) (lf 6936714439023520940044) (lf 8389566549) (lf 8389566549))) (node (node (lf 1946378261) (lf 954846693215076376) (lf 1946378261) (lf 1946378261)) (node (lf 35738222026805) (lf 1117019164512288870) (lf 35738222026805) (lf 35738222026805)) (node (lf 1007707) (lf 9298122900026426048596) (lf 1007707) (lf 1007707)) (node (lf 1139548161054703804) (lf 108861583835156) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 7158066364012550996100) (lf 3227941) (lf 122059750096976) (lf 7158066364012550996100)) (node (lf 11745419427) (lf 900812293779554344) (lf 11745419427) (lf 11745419427)) (node (lf 1630403) (lf 7379472332187444281368) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 15972884590) (lf 16443547845) (lf 16443547845))) (node (node (lf 95118293082253) (lf 3424599) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154436111) (lf 878307492533633076) (lf 3154436111) (lf 3154436111)) (node (lf 1925327) (lf 8412616103305648078876) (lf 1925327) (lf 1925327)) (node (lf 13503584176538450182222) (lf 8707601867903835865096) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1237015) (lf 92368641548328) (lf 1237015) (lf 1237015)) (node (lf 319511) (lf 1117002671837872200) (lf 319511) (lf 319511)) (node (lf 12544308434414017740820) (lf 9298023798844391161900) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 991351) (lf 7674737324360576057356) (lf 991351) (lf 991351))) (node (node (lf 846763051944411276) (lf 756690508633669660) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 68723570810925) (lf 783712106733486108) (lf 68723570810925) (lf 68723570810925)) (node (lf 8389402653) (lf 98418102960136) (lf 8389402653) (lf 8389402653)) (node (lf 9408965512754617893054) (lf 1062946279015677972) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10000375941) (lf 3375413) (lf 7231970443788607258660) (lf 10000375941)) (node (lf 11342766245) (lf 1144021519011135528) (lf 11342766245) (lf 11342766245)) (node (lf 56630687899719) (lf 9150593950447406153752) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911047) (lf 129754386006124) (lf 16040911047) (lf 16040911047))) (node (node (lf 6420178585566483398790) (lf 3375461) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1071961176731410574) (lf 1135014320561684532) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 6376005711) (lf 9298185919634883772444) (lf 6376005711) (lf 6376005711)) (node (lf 1958097) (lf 8781587002582412951560) (lf 1958097) (lf 1958097))) (node (node (lf 10330428896601853558792) (lf 116561319952468) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9076653869361316282518) (lf 1144030862913814612) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967038151) (lf 9371954890327439704108) (lf 14967038151) (lf 14967038151)) (node (lf 8523849851) (lf 11812323342) (lf 8523849851) (lf 8523849851))) (node (node (lf 122608365592731) (lf 954870333855924252) (lf 122608365592731) (lf 122608365592731)) (node (lf 139101174472885) (lf 837761899331797032) (lf 139101174472885) (lf 139101174472885)) (node (lf 105785658228184424395685918) (lf 1071933684510515212) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3252619) (lf 130852219371546) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355835527) (lf 3178813) (lf 1062952877964492860) (lf 13355835527)) (node (lf 7181017123) (lf 1116987274916986924) (lf 7181017123) (lf 7181017123)) (node (lf 13490512069) (lf 6641602571436743295004) (lf 13490512069) (lf 13490512069)) (node (lf 1925227) (lf 8781280757807751200776) (lf 1925227) (lf 1925227))) (node (node (lf 7674638247921714299016) (lf 3285391) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11879653521) (lf 1135009370007896122) (lf 11879653521) (lf 11879653521)) (node (lf 14966972559) (lf 9298113863140357341214) (lf 14966972559) (lf 14966972559)) (node (lf 2007219) (lf 8707529812508821061644) (lf 2007219) (lf 2007219))) (node (node (lf 50029859659795) (lf 878287699444989976) (lf 50029859659795) (lf 50029859659795)) (node (lf 12953526441) (lf 1117015862219309152) (lf 12953526441) (lf 12953526441)) (node (lf 16711852233) (lf 9371846808334429126708) (lf 16711852233) (lf 16711852233)) (node (lf 70926889607277) (lf 7674728318260832927758) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 1351717) (lf 878294296917508126) (lf 1351717) (lf 1351717)) (node (lf 4362592303) (lf 954865385248292922) (lf 4362592303) (lf 4362592303)) (node (lf 9371954918370892693662) (lf 96767358427162) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3293453) (lf 108862657576996) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335429) (lf 3522841) (lf 12617515068) (lf 1335429)) (node (lf 8412490009117514285188) (lf 1135014319085289502) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115691421873) (lf 1035953268285292644) (lf 106115691421873) (lf 106115691421873)) (node (lf 64328745918533) (lf 16577511494) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 7379454317793297612932) (lf 3260747) (lf 8707755023276515573828) (lf 7379454317793297612932)) (node (lf 103915728511117) (lf 1026927929101942830) (lf 103915728511117) (lf 103915728511117)) (node (lf 876623) (lf 7084360458003596869660) (lf 876623) (lf 876623)) (node (lf 13429788191944845590572) (lf 107761266884616) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 83418980840616371656237060) (lf 3416479) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 101716973625493) (lf 1144019867797536832) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107619411) (lf 7379481350381815316524) (lf 6107619411) (lf 6107619411)) (node (lf 7852433461) (lf 8707601870102859120652) (lf 7852433461) (lf 7852433461))) (node (node (lf 33537050976269) (lf 1008913529116033048) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064504365) (lf 1144040762276560998) (lf 33539064504365) (lf 33539064504365)) (node (lf 16846151899) (lf 9298276022413756923988) (lf 16846151899) (lf 16846151899)) (node (lf 70927023726655) (lf 130851816718356) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 2483101701) (lf 3375401) (lf 129757271130206) (lf 2483101701)) (node (lf 8486285992611741450374) (lf 963862688562855976) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 55531042054213) (lf 9297933715856727310360) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307497435301) (lf 891811143516471332) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7526974222789667537028) (lf 3178845) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468943) (lf 954870335466537012) (lf 7449468943) (lf 7449468943)) (node (lf 1925339) (lf 8412670146501176623132) (lf 1925339) (lf 1925339)) (node (lf 110621361574202983892762670) (lf 1062946278210371592) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 5838659603) (lf 107213927612460) (lf 5838659603) (lf 5838659603)) (node (lf 1515687) (lf 1144024269602144328) (lf 1515687) (lf 1515687)) (node (lf 16443416773) (lf 8412616112101741101100) (lf 16443416773) (lf 16443416773)) (node (lf 2040055) (lf 8781650055176219508748) (lf 2040055) (lf 2040055))) (node (node (lf 34636696870927) (lf 878296495806578716) (lf 34636696870927) (lf 34636696870927)) (node (lf 106115557187765) (lf 954848892573876252) (lf 106115557187765) (lf 106115557187765)) (node (lf 1567320846489042972) (lf 9395658764) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 70927023808609) (lf 8707745989688981749780) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 13221666949) (lf 3506485) (lf 7674728330355460833316) (lf 13221666949)) (node (lf 101716705222821) (lf 878300894926897196) (lf 101716705222821) (lf 101716705222821)) (node (lf 7896134315035445444742) (lf 6862900449926877265948) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15504023721) (lf 1062958375723958342) (lf 15504023721) (lf 15504023721))) (node (node (lf 7600842271574514024582) (lf 3359079) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11879702701) (lf 878307492936286266) (lf 11879702701) (lf 11879702701)) (node (lf 7449731143) (lf 9372080982320913285148) (lf 7449731143) (lf 7449731143)) (node (lf 15906513073) (lf 78074720927756) (lf 15906513073) (lf 15906513073))) (node (node (lf 1261038683667218440) (lf 123158389719136) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 3825639449) (lf 1026938372113596502) (lf 3825639449) (lf 3825639449)) (node (lf 15101255893) (lf 9150422825756193669166) (lf 15101255893) (lf 15101255893)) (node (lf 8255135803) (lf 114358739402766) (lf 8255135803) (lf 8255135803))) (node (node (lf 999886538786652302) (lf 1008913529384468508) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 103915996946589) (lf 954857688666898476) (lf 103915996946589) (lf 103915996946589)) (node (lf 123710025162911) (lf 1112479277443743758) (lf 123710025162911) (lf 123710025162911)) (node (lf 3449251) (lf 7674584209669826576410) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1122313) (lf 3408193) (lf 1062957276011003972) (lf 1122313)) (node (lf 1342130966965354530) (lf 1144008872681259052) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14027399367) (lf 7822194192156302082076) (lf 14027399367) (lf 14027399367)) (node (lf 893035) (lf 792711608869699592) (lf 893035) (lf 893035))) (node (node (lf 1204243) (lf 3391859) (lf 1204243) (lf 1204243)) (node (lf 434227) (lf 900825487919087680) (lf 434227) (lf 434227)) (node (lf 1513262256791076936) (lf 7822194198753371848744) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2056419) (lf 8191048000041778364428) (lf 2056419) (lf 2056419))) (node (node (lf 10404369013426366930962) (lf 774702708119928856) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 16711622809) (lf 1144037459983581280) (lf 16711622809) (lf 16711622809)) (node (lf 15101141145) (lf 9150548933142830039098) (lf 15101141145) (lf 15101141145)) (node (lf 8658067565) (lf 8707863079980758712334) (lf 8658067565) (lf 8658067565))) (node (node (lf 55528894308389) (lf 878300893987373086) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228341791) (lf 900825488254632000) (lf 4228341791) (lf 4228341791)) (node (lf 8657838175) (lf 11006271524) (lf 8657838175) (lf 8657838175)) (node (lf 3244303) (lf 130852890460196) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 548869) (lf 3391763) (lf 13960085584) (lf 548869)) (node (lf 95119098552483) (lf 954849991749959710) (lf 95119098552483) (lf 95119098552483)) (node (lf 12953575583) (lf 954873081829687368) (lf 12953575583) (lf 12953575583)) (node (lf 15101313232) (lf 1466544) (lf 15101313232) (lf 15101313232))) (node (node (lf 9740205152083657170948) (lf 3227973) (lf 1062963873080770640) (lf 9740205152083657170948)) (node (lf 7315234853) (lf 864786795295408174) (lf 7315234853) (lf 7315234853)) (node (lf 14027399365) (lf 9371720694350722990108) (lf 14027399365) (lf 14027399365)) (node (lf 16040960235) (lf 8707502788712033533960) (lf 16040960235) (lf 16040960235))) (node (node (lf 10403094675) (lf 3252619) (lf 10403094675) (lf 10403094675)) (node (lf 1532083) (lf 963877535526600768) (lf 1532083) (lf 1532083)) (node (lf 14027432137) (lf 9150359772062875484200) (lf 14027432137) (lf 14027432137)) (node (lf 9224480056518695862450) (lf 108861046964236) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6862900449933387776138) (lf 878300893584719896) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 138001394393243) (lf 1117018061242564708) (lf 138001394393243) (lf 138001394393243)) (node (lf 1117015867253227672) (lf 8412670170690432434248) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 114852675792889672658419772) (lf 6051225691885624573972) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1597575) (lf 3326235) (lf 130855037943876) (lf 1597575)) (node (lf 3154452519) (lf 783718703467708456) (lf 3154452519) (lf 3154452519)) (node (lf 106115624272048) (lf 1144052853481914492) (lf 106115624272048) (lf 106115624272048)) (node (lf 15369789637) (lf 14899634270) (lf 15369789637) (lf 15369789637))) (node (node (lf 1269899) (lf 3244369) (lf 8707800060372300988486) (lf 1269899)) (node (lf 130304812884109) (lf 1135002772938129454) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695949) (lf 8264979100320919928860) (lf 1695949) (lf 1695949)) (node (lf 15906676909) (lf 130851011411976) (lf 15906676909) (lf 15906676909))) (node (node (lf 99516071190661) (lf 3309953) (lf 99516071190661) (lf 99516071190661)) (node (lf 6936804533563976614036) (lf 963880284506996808) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295916691) (lf 9297969755648862617644) (lf 14295916691) (lf 14295916691)) (node (lf 16980549861) (lf 1062946278478807052) (lf 16980549861) (lf 16980549861))) (node (node (lf 103914386186389) (lf 1116999920173121560) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570860061) (lf 1144052853146370172) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510305365) (lf 9298194964217533874272) (lf 6510305365) (lf 6510305365)) (node (lf 140204578824415) (lf 7305649324896429572116) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 2483200005) (lf 3522857) (lf 15972958318) (lf 2483200005)) (node (lf 1333096278779019300) (lf 1035920282600914984) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 125908377247941) (lf 7822257240352062128152) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029808136231) (lf 107764153450564) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1216014782356905990) (lf 3342685) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 105015240155279) (lf 1026919680415924276) (lf 105015240155279) (lf 105015240155279)) (node (lf 15906513101) (lf 9298122869240100470812) (lf 15906513101) (lf 15906513101)) (node (lf 17114718415) (lf 7305793433487435923464) (lf 17114718415) (lf 17114718415))) (node (node (lf 14429659287) (lf 102264246198330) (lf 14429659287) (lf 14429659287)) (node (lf 1466519) (lf 1026937276360065108) (lf 1466519) (lf 1466519)) (node (lf 1761367) (lf 9150539918246993887276) (lf 1761367) (lf 1761367)) (node (lf 1693423836756623476) (lf 792714907807285262) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 10551960965571011592206) (lf 837755301926486044) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 103916399665309) (lf 1144000076923781148) (lf 103916399665309) (lf 103916399665309)) (node (lf 69825498701911) (lf 738667312688955404) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926889394241) (lf 11812421658) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 4764852231) (lf 3506487) (lf 8707800041680603316260) (lf 4764852231)) (node (lf 101716705222793) (lf 954857688331354156) (lf 101716705222793) (lf 101716705222793)) (node (lf 44535120453701) (lf 6420223628153316507676) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876169) (lf 6051162634893771505672) (lf 1876169) (lf 1876169))) (node (node (lf 114908697059465) (lf 3195245) (lf 114908697059465) (lf 114908697059465)) (node (lf 11879702673) (lf 1008913531397734458) (lf 11879702673) (lf 11879702673)) (node (lf 14027448519) (lf 8264916051025648255006) (lf 14027448519) (lf 14027448519)) (node (lf 958547) (lf 8781289767206029213708) (lf 958547) (lf 958547))) (node (node (lf 10268876937) (lf 136349106659448) (lf 10268876937) (lf 10268876937)) (node (lf 3825541145) (lf 1135024766928781398) (lf 3825541145) (lf 3825541145)) (node (lf 16711950551) (lf 7379535397975390371892) (lf 16711950551) (lf 16711950551)) (node (lf 17114816747) (lf 792723703900438542) (lf 17114816747) (lf 17114816747))) (node (node (lf 1335331) (lf 1116978478823964700) (lf 1335331) (lf 1335331)) (node (lf 9298023808194401697964) (lf 837765197866680366) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 140202699612319) (lf 96766955773972) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211529) (lf 8191201130125690634266) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 286739) (lf 3277077) (lf 1441920) (lf 286739)) (node (lf 95119098552453) (lf 1008893187278503966) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114325179) (lf 1008922874427998292) (lf 17114325179) (lf 17114325179)) (node (lf 15369789603) (lf 16577429564) (lf 15369789603) (lf 15369789603))) (node (node (lf 110511187370117) (lf 3162439) (lf 7305793462074738245692) (lf 110511187370117)) (node (lf 33538124849165) (lf 954858787842981934) (lf 33538124849165) (lf 33538124849165)) (node (lf 13490495625) (lf 7895990175650529263644) (lf 13490495625) (lf 13490495625)) (node (lf 16846282987) (lf 7674512142180183867400) (lf 16846282987) (lf 16846282987))) (node (node (lf 29139004497941) (lf 3449251) (lf 29139004497941) (lf 29139004497941)) (node (lf 33538661720085) (lf 1026927930309902400) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709085524113) (lf 7084360464600666636328) (lf 123709085524113) (lf 123709085524113)) (node (lf 8121131093) (lf 130851279847436) (lf 8121131093) (lf 8121131093))) (node (node (lf 8043618172539877081226) (lf 878307490654584856) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1126003273486450842) (lf 1144039659006836836) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1794139) (lf 9371954905720602493000) (lf 1794139) (lf 1794139)) (node (lf 1139548161054703804) (lf 11812372500) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1335443) (lf 3490079) (lf 129755660517446) (lf 1335443)) (node (lf 11745435815) (lf 837761898996252712) (lf 11745435815) (lf 11745435815)) (node (lf 680003) (lf 6862900447727854010392) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 16577822828) (lf 16443613413) (lf 16443613413))) (node (node (lf 147337511141389) (lf 3391829) (lf 8707863116264642429008) (lf 147337511141389)) (node (lf 1062952877965025420) (lf 837768496066019380) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1679499) (lf 9297996768450533867548) (lf 1679499) (lf 1679499)) (node (lf 1957999) (lf 7231862342004387381256) (lf 1957999) (lf 1957999))) (node (node (lf 7822122132367603810436) (lf 107212853870620) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002857884217955877012) (lf 1026930679290298440) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5704933445) (lf 7379562415175108132908) (lf 5704933445) (lf 5704933445)) (node (lf 16443547829) (lf 7674728317161321299980) (lf 16443547829) (lf 16443547829))) (node (node (lf 86321998758028) (lf 1144021517937393688) (lf 86321998758028) (lf 86321998758028)) (node (lf 35738221912093) (lf 711654512695427100) (lf 35738221912093) (lf 35738221912093)) (node (lf 6107602973) (lf 12013600776) (lf 6107602973) (lf 6107602973)) (node (lf 1148555360443678910) (lf 882802293920530452) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 10000343173) (lf 3309867) (lf 999895885306118180) (lf 10000343173)) (node (lf 1333096278779002888) (lf 1134999474403246120) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 8412670170696942895236) (lf 9297996766251510611992) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13208400242012120989734) (lf 135803646115920) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 87420906365063) (lf 3318163) (lf 87420906365063) (lf 87420906365063)) (node (lf 855780697969049742) (lf 1116991672963498036) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 15906480269) (lf 9298167905236374257692) (lf 15906480269) (lf 15906480269)) (node (lf 1958125) (lf 8707754990291166740488) (lf 1958125) (lf 1958125))) (node (node (lf 14429708439) (lf 109960827592776) (lf 14429708439) (lf 14429708439)) (node (lf 1368215) (lf 1117009268907638868) (lf 1368215) (lf 1368215)) (node (lf 12618104422856248573974) (lf 9371909854331165917228) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2040053) (lf 7305604285601620901902) (lf 2040053) (lf 2040053))) (node (node (lf 122606218076311) (lf 900805696709787676) (lf 122606218076311) (lf 122606218076311)) (node (lf 139100906021021) (lf 1134993977180651550) (lf 139100906021021) (lf 139100906021021)) (node (lf 105785658228184424664186958) (lf 891811141905858572) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3162371) (lf 114359544709146) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355786375) (lf 3440955) (lf 1062939680603734052) (lf 13355786375)) (node (lf 6789194545579406164104) (lf 1008913530458210348) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1477220814650114056) (lf 8412471988117571960860) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 2039977) (lf 7674476113383164837896) (lf 2039977) (lf 2039977))) (node (node (lf 114910844559497) (lf 3342701) (lf 114910844559497) (lf 114910844559497)) (node (lf 11879686289) (lf 1035935129162006586) (lf 11879686289) (lf 11879686289)) (node (lf 16040714439) (lf 9150422816960100646942) (lf 16040714439) (lf 16040714439)) (node (lf 2056437) (lf 7231790286609372577804) (lf 2056437) (lf 2056437))) (node (node (lf 1269787) (lf 139647641542782) (lf 1269787) (lf 1269787)) (node (lf 12416622761) (lf 1026943873429831776) (lf 12416622761) (lf 12416622761)) (node (lf 15101239497) (lf 9150422829054728552500) (lf 15101239497) (lf 15101239497)) (node (lf 16846119099) (lf 7231970431693979353102) (lf 16846119099) (lf 16846119099))) (node (node (lf 11208532131) (lf 1144000076588236828) (lf 11208532131) (lf 11208532131)) (node (lf 9298023808193998979228) (lf 1135006071808557108) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8265145767599913156766) (lf 12013748250) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3195149) (lf 11812503588) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1106053) (lf 3424537) (lf 122058407919676) (lf 1106053)) (node (lf 125906229436549) (lf 1116979578335592478) (lf 125906229436549) (lf 125906229436549)) (node (lf 1581121) (lf 1117015862554853472) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 13288128563) (lf 1876069) (lf 1876069))) (node (node (lf 6198790635083801870468) (lf 3162443) (lf 8707755018878469062716) (lf 6198790635083801870468)) (node (lf 103915728511141) (lf 1008901983371526190) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027399305) (lf 9297942725255005323292) (lf 14027399305) (lf 14027399305)) (node (lf 1639378441399517284) (lf 90169080578056) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 83418980732527781374738436) (lf 3187075) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93091568007182266614972436) (lf 1116999922857476160) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 5839167571) (lf 8265096200508301541416) (lf 5839167571) (lf 5839167571)) (node (lf 8389566517) (lf 7231862344203410636812) (lf 8389566517) (lf 8389566517))) (node (node (lf 33537051025421) (lf 954870333587488792) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738222026797) (lf 1135033559263707238) (lf 35738222026797) (lf 35738222026797)) (node (lf 745499) (lf 8412724220483030745172) (lf 745499) (lf 745499)) (node (lf 139104597409980) (lf 114359142055956) (lf 139104597409980) (lf 139104597409980)))) (node (node (node (lf 1089541) (lf 3260709) (lf 129756331606096) (lf 1089541)) (node (lf 15503515811) (lf 900827139132686376) (lf 15503515811) (lf 15503515811)) (node (lf 1728707) (lf 7895981166252251250712) (lf 1728707) (lf 1728707)) (node (lf 16443547813) (lf 1466496) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552868493) (lf 3473751) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468967) (lf 900818890849321012) (lf 7449468967) (lf 7449468967)) (node (lf 1695883) (lf 9150485866255372320796) (lf 1695883) (lf 1695883)) (node (lf 13503516619794991923246) (lf 882802293115224072) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1677910035) (lf 107213659177000) (lf 1677910035) (lf 1677910035)) (node (lf 93696104730989123072213014) (lf 1135017066589290568) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14295916741) (lf 9371810775139363586092) (lf 14295916741) (lf 14295916741)) (node (lf 1040503) (lf 8707754992490189996044) (lf 1040503) (lf 1040503))) (node (node (lf 103364630315148) (lf 878294296783290396) (lf 103364630315148) (lf 103364630315148)) (node (lf 68723570810909) (lf 837755302262030364) (lf 68723570810909) (lf 68723570810909)) (node (lf 8389304349) (lf 891787497708085256) (lf 8389304349) (lf 8389304349)) (node (lf 70927023841401) (lf 7231970434992514236436) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 11074117765) (lf 3391797) (lf 7305757420083579682852) (lf 11074117765)) (node (lf 97318121824393) (lf 783720902490964012) (lf 97318121824393) (lf 97318121824393)) (node (lf 98530627489893313900199942) (lf 9298167903037351002136) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911015) (lf 130853897633902) (lf 16040911015) (lf 16040911015))) (node (node (lf 7600770206283894702214) (lf 3391845) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8781505959783715618958) (lf 1144013270727770164) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7449747535) (lf 9298194926834138529820) (lf 7449747535) (lf 7449747535)) (node (lf 1958065) (lf 8707863076682223829000) (lf 1958065) (lf 1958065))) (node (node (lf 1261021641035644936) (lf 117657408987222) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1515577) (lf 1144030866671910996) (lf 1515577) (lf 1515577)) (node (lf 14967038103) (lf 9298276000423524368428) (lf 14967038103) (lf 14967038103)) (node (lf 8389615707) (lf 103363622961166) (lf 8389615707) (lf 8389615707))) (node (node (lf 122606218043535) (lf 963856091493089308) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557073053) (lf 783720902826508332) (lf 106115557073053) (lf 106115557073053)) (node (lf 140202833862875) (lf 1071933685114978316) (lf 140202833862875) (lf 140202833862875)) (node (lf 3318163) (lf 10335813658) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355901063) (lf 3277117) (lf 1071960077219250236) (lf 13355901063)) (node (lf 3959808035) (lf 1116999921515298860) (lf 3959808035) (lf 3959808035)) (node (lf 13490512069) (lf 6862963500321660567580) (lf 13490512069) (lf 13490512069)) (node (lf 7449976939) (lf 630578723212591112) (lf 7449976939) (lf 7449976939))) (node (node (lf 936845489248256140) (lf 3309935) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12953460881) (lf 1135014320964337722) (lf 12953460881) (lf 12953460881)) (node (lf 16040714383) (lf 9298185920734395400222) (lf 16040714383) (lf 16040714383)) (node (lf 2056439) (lf 84671790792716) (lf 2056439) (lf 2056439))) (node (node (lf 50031738707987) (lf 711652313336627224) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953526425) (lf 1117015865977405536) (lf 12953526425) (lf 12953526425)) (node (lf 14295834777) (lf 9298059835337991585850) (lf 14295834777) (lf 14295834777)) (node (lf 8389615725) (lf 8707745986390446866446) (lf 8389615725) (lf 8389615725))) (node (node (lf 55528088969251) (lf 878296495940796446) (lf 55528088969251) (lf 55528088969251)) (node (lf 4362592287) (lf 1008908580776837178) (lf 4362592287) (lf 4362592287)) (node (lf 9371950412022486253726) (lf 98418103107610) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3326221) (lf 114360215797796) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1597573) (lf 3162395) (lf 108864805060676) (lf 1597573)) (node (lf 8412526037914533249156) (lf 1144001176099864606) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115557171377) (lf 1135032460087623780) (lf 106115557171377) (lf 106115557171377)) (node (lf 64328745918501) (lf 13959299123) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 7379454317793767399558) (lf 3293515) (lf 8781541999571487998020) (lf 7379454317793767399558)) (node (lf 130304007577741) (lf 1035923581135798318) (lf 130304007577741) (lf 130304007577741)) (node (lf 745539) (lf 7084387479601361141788) (lf 745539) (lf 745539)) (node (lf 1639378441399468076) (lf 108860778528776) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 99516071190675) (lf 3359103) (lf 99516071190675) (lf 99516071190675)) (node (lf 103915996881045) (lf 1144021520621748288) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839151123) (lf 9297942734051098345516) (lf 5839151123) (lf 5839151123)) (node (lf 16980582645) (lf 8781388846397831544844) (lf 16980582645) (lf 16980582645))) (node (node (lf 1946329101) (lf 1026904287253135384) (lf 1946329101) (lf 1946329101)) (node (lf 33539064504349) (lf 1135043454868357240) (lf 33539064504349) (lf 33539064504349)) (node (lf 14967070875) (lf 9372081013107238862932) (lf 14967070875) (lf 14967070875)) (node (lf 70927023595583) (lf 9933160468) (lf 70927023595583) (lf 70927023595583)))) (node (node (node (lf 4630585349) (lf 3408169) (lf 130856782774366) (lf 4630585349)) (node (lf 1384489) (lf 1008898684836642856) (lf 1384489) (lf 1384489)) (node (lf 11953940565910847266882) (lf 9371720692151699734552) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 134705543946405) (lf 1112497970618089508) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 7527046280383705464964) (lf 3195229) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 61026049777679) (lf 963869285632622644) (lf 61026049777679) (lf 61026049777679)) (node (lf 1794187) (lf 9150539909450900865052) (lf 1794187) (lf 1794187)) (node (lf 17114718443) (lf 1071953477465128968) (lf 17114718443) (lf 17114718443))) (node (node (lf 5838725143) (lf 95667176431662) (lf 5838725143) (lf 5838725143)) (node (lf 1515671) (lf 963886877818667092) (lf 1515671) (lf 1515671)) (node (lf 14295802005) (lf 9298059827641410191404) (lf 14295802005) (lf 14295802005)) (node (lf 2089207) (lf 999876091680899084) (lf 2089207) (lf 2089207))) (node (node (lf 52228882915343) (lf 783712106397941788) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557187757) (lf 1008892088102420508) (lf 106115557187757) (lf 106115557187757)) (node (lf 1567320846086340636) (lf 12013633548) (lf 1567320846086340636) (lf 1567320846086340636)) (node (lf 70927023808577) (lf 8781541973183208931348) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 13221798021) (lf 3359031) (lf 8707745998485074772004) (lf 13221798021)) (node (lf 97318121808009) (lf 878304193461829676) (lf 97318121808009) (lf 97318121808009)) (node (lf 8486430125394151096454) (lf 7895918118056491204636) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2040039) (lf 135804585246814) (lf 2040039) (lf 2040039))) (node (node (lf 79724190736521) (lf 3408231) (lf 79724190736521) (lf 79724190736521)) (node (lf 106114751783081) (lf 900827140340645946) (lf 106114751783081) (lf 106114751783081)) (node (lf 5302181903) (lf 6346436652957855711262) (lf 5302181903) (lf 5302181903)) (node (lf 1712305) (lf 6051171644292049518604) (lf 1712305) (lf 1712305))) (node (node (lf 1261038683667202056) (lf 125353990381668) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 8120639541) (lf 1026938375871692886) (lf 8120639541) (lf 8120639541)) (node (lf 14430150857) (lf 9371846805035894243374) (lf 14430150857) (lf 14430150857)) (node (lf 17114833147) (lf 122055320911886) (lf 17114833147) (lf 17114833147))) (node (node (lf 999903581552459926) (lf 1026906486276390940) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139100905971885) (lf 1008900884195442732) (lf 139100905971885) (lf 139100905971885)) (node (lf 140202833862863) (lf 98418103009294) (lf 140202833862863) (lf 140202833862863)) (node (lf 3482023) (lf 882802294323183642) (lf 3482023) (lf 3482023)))) (node (node (node (lf 40134926082057) (lf 3440961) (lf 1071964475265761348) (lf 40134926082057)) (node (lf 1342130966965370914) (lf 1144021519279570988) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 114912455614601) (lf 8264916049926136627228) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449960547) (lf 6936615357632695353352) (lf 7449960547) (lf 7449960547))) (node (node (lf 1543675923) (lf 3424627) (lf 1543675923) (lf 1543675923)) (node (lf 483379) (lf 900827140743299136) (lf 483379) (lf 483379)) (node (lf 1513262256791076936) (lf 7895981175048344272936) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2056403) (lf 90169349013516) (lf 2056403) (lf 2056403))) (node (node (lf 87421711769747) (lf 878296495538143256) (lf 87421711769747) (lf 87421711769747)) (node (lf 1531963) (lf 1144037459110920259) (lf 1531963) (lf 1531963)) (node (lf 16711950489) (lf 9150611983537613340730) (lf 16711950489) (lf 16711950489)) (node (lf 70926889492541) (lf 8781650056275731136526) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 55528894341157) (lf 878304192522305566) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341883) (lf 1008911879311720512) (lf 8523341883) (lf 8523341883)) (node (lf 70925010329681) (lf 12013830180) (lf 70925010329681) (lf 70925010329681)) (node (lf 3260687) (lf 11006902308) (lf 3260687) (lf 3260687)))))))
set_option maxRecDepth 524288 in
private def p35299 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7ec1b08247107a1f8c46e864d08d611a482e4e8580fa0294051807f1cfb03cc4a74b49860a0ca2196c30506592a3e0528ed5057a3a12239c0a5014603ca124c24d10861f7c40c815c812f0b5405280a3012e092403e847301e2259a239c493151e144c4a7857f0a26296c2394a8f896e12bc03e80a501462a3a59fc75f0f192a3e078851494b701fc4944249812e1b5436c8493014600ac00c913122661d44332874f14b60abc15681f5043e0f441ef82491462293c3e38a3f08e7144c49a424989f2008400c8a8f044e39f404d809d0a2615b42bc8f67049221143f0889508e22cdc3e38b2888e311c42398b3f08aa2e0c21e8b48967f2d7421e8b3e9ecf2c6458485b1160139f60528e7d057a3afa547ca87154e1f1c54b8513127d296e2578019005a113401084b708be00ac10e8a5b1516289c54f8a9b14ae07ec733809d0ada15e45498a8f08aa10f482d4a5b803200ac10e8a5b20a2288a52dc01900560874257802d089a02948288a7114b63d9c15e905294b741440fe8a5b060a0cb489c8eb70c423af289cc021003244de0b3809ca0a3028c8285133a262025c36c849309f2028c5258b93166619cc5518227226629d489b9051a0a23c9e14282871e4d44de5518a75014e00ac00c8219060a44dc1388af107123ddc85f8403173e2e8c3dd8b14a26f29d4551913713ce0f1c89a5137860a29d45518191226e44e458a83bd226944e65cf80a7082e1eec1f58ba321831dac860513795460f2489ac27115e144ce05182af055a0e4c0fa8215159e0bf41ad824b107e21143ed87e110ae2254189831108e21c5c38e8455173e2d345b083e30ac6279c08789a4a263025c36c865f0cb644cc8988b750a26259a899cb87149600ac00c821d14ea07ec828c0a31e2741441468f12a263028c0158019055e0ab410f83d107be2c543e38b9ea25f0ab41e8821e812f025c32f9134a24f126404d4097a24e02940518021003244bc89984b7095e00b40108019012e259c4b186650cda11344af845f129e3ae422a89570ac2254c21e8eb6a25f12dc257802d0042006489589670cca19b42b68579089a117c8975127896e12bc05280a3005a008400c807d01ea259c49a86650cbe19b4226895f12c6117c4a7807f125215b42bc895712a641e622a843d20f10b5605280a305aa1abc89386cf0d8a1b2436a913100fa03d449a913712ce24a4336807f129d44de05280a300fa03d44b1896f097e12dc257802d0042006489b845f12ce19942b685790afe11342f6894f12be255c4a9895b0b8e115421e909aa26f0294051807d01ea19b44b35131a26244d68958966a26703d424c809ca26302940518021003219943369131013a03d449a895f12c61ce405180a501ea08a410788dd0fc620f48998367125144ce05280a301ea092c0fa81fb055a24e2898c021096e117c2578019005a11342b68579225644be04d894f225b257c4b1895712a610f4763c4551d8d44ae05280a301ed44a646e89211025449e36b82d4a24b07ec123512391ba248441e5121851a19f434d42d5814a0b4c89082d505ce197c4b35121814a0b4c17389671cdf19b44a742d5814a0b4c73782d4a23f2484458511d8ebe1eba737c2e70cca259a16ac4650ce60b9c16e82e512c60064015821d08ca008404d82d5126939ae0518e6b050a399a735ce6f1cd6119c7364e678146399c1468eb485ab08a439c84af08ca0064016844d12be252c49c836103f6091c41e82d50c161f8c4ab88dd08aa193216ac5610ada254c494843d00fe3aba169c2d306920b5288dc1ef0479203e47a880ea2330c1c1c586f706a90c9e18283268f2f1e5c37787929eef0c1c3b2838e9a1f0d941af8d0e90f70c1c1c444298e521e5220dc3f508360cdc871887a884b10a419d84249a6334c43df8d549dc73ddc1468ee2a22f10243d85115824a444e0518055017944462aa845ca21f028c15284cf00ae02fa85dc8e9110f241c443454f8e76153a429c05921750b0e161833710a6243c431445f886a117a886c0a300b2133405f510b97462dd43e08b14a2130a6405f4141828605042f784bf0069441e05280d88467029406b80d9013602640a7841106f608ca882c4c90146139c21a807501c6117401a8515017a431c06b814902fe10442eec5dd03bd432605190c8a207245c42447d5815a1fc43ea8887088544061b68422a1ff1fcc87ec8f5118543ee21586210885213e21586210096110a3ebc7d7109d43e634384c2a1ef012c2158443040a222c41cc8cf107143d620883549097246442550f381924336866884aa1e3167c26150ef84d6026a876c377084d43ae2a586eb116643a648e88fc911f245c44750e78cfa1a62872c33710aa438e490885ea1c3097c04d50df9092245c3f650dd80ce032286dc2650135436620a875f2185435e24e8278a1ab1fb4869c9170ff1434648b881ea19f2084866c9190ff5432e47688cf0fe9432626480be906b241c41a50c789d60362468c8d311a1431628b854aa1871cfc2f087b084671d041198354a183103c1c850bf881e1dac1c650bd89ee037285dc4cd08991b2e39f86cb217308ec32c50b78ab6051c2c650b58c16188a859c0b5036d09a61ac82fd03fe0ea4189425984d209641aa4da38e721cec6d1420f8c16192a103c207041e00d23a3c7350e8d310e1ac83631885) (ReplayFast.packedGroup 6 0x1cfc204875f0f5e41848604f87814e028c7c381991dd53f6604b81b5078628fc3de8a5308121d7c8a941b58502029c051802b00323a148b387c30f7a45c45278a2f14a61e5c3af91690d461e440da821d14861cac4da8a2b074607fc7ec5171a2ce1f0c3de8e8522e22bd457c8409229945c614091670f861ef4015801922d645b4204914d13d60e8c8b7842106da086484f81f91fb145be17b896a9fb3029c0518fd8a29b1cfc3cb875f229945b614080a7014600ac00c89ef174e0e8c3cb86a3043a2e3c0fd8fd99fb2066478a516b814e028c0d95169805200643af87910e521cac0985167884a459617b895aa2c70bdc4b751618f7a0bb453e513387b60f8c899515f883221fc3ee890d0e9545764c88912865f0c14197515b92f226144c49159873a41828abc7bd0f7e2c2289fc711227d455636482d2a2a728bc529873f0f5e1b248a8c271144d3a1605383071d09453e17b892ca29b1b3c3d7514b849a1d2c8a4c84311f224428a3c0a3228a29f28a0c30506da0caa7bad1411ee9451635482aea2870bb44be51418f7a1f2458e8a610ebe1aa43c7513f862a44f642b913b8fb6242c3a551398726029c0528ab314c22c744c689cb05fa1c441e6810f15b60c547c2885702e21f6c5008815082a076c09a8158a26b0f541ef913394c21f24536513184e22a1a896d0611585430636482711501428e51f87c3149d4286830909f95861f0c569506186d21cd417e871103f2414e3a5831320a339bc4854f799eea2de43e28b089eeb1f0c3e48b189ee729b43e18a789ecf07e47c641e1880e076a0eec1dd0696078279ac19f1e67065477b4471814e028c23841418e7e0502797c6fd0f19079620a81e49e5b0e047e84ef98e561e42771c75f0f213b5617b80f69da30a347cd4ec98812109a40bc90f102d3a16201838883cb029c052814f03c93a0e1b68731060a00ac00c83d506521e5c35186a90439238647c88e09d0339f40ac48fb8fc623ec3754e7d902a39be48e88569ccf0cfc19d80a7014a076a5cfc76b0f612e4e3f1885f066d210648788409707248446e49a5805600843d787b10d921b042ab89a496c305645a6c33721c6204a58ac0a501461814079414188121d7c0a087b095472a5c536827115c92a6e5558a7d04e22be2549c3db03652a2e380835484930d9c1244a57908623e440c4141897e12dc05380a5005a00ac01080190bde05040ed4a4b8e5e0cb251ecaa3226a29d251ac15106a911ce05380a308e5269611e835488e70444238cf8503323ba216ac19f032a3be204bc0970dbe025c16a84730dae11c24c8c7e1103511ce25b80211546289c36d86650cbe19b422f8a9f127e0bbc17b847306c22a1a239ca9b0c16289c1148739151612bc00c802d089a00ac010821d14ae07ec123883d0fc623743268455152615b404e898100fe39aa238c097014a028c238847316661264079896683cb17a40f244738db6292c25b80210032119451a843b134a196c22f8b93147a11cc04e809b0e72089c05382ef05ee29d458a836107ea093441e88410fc61f7446e887f13222d8422a864f0d662e8c1388af114b70c1c8604991962a15a45ba87c70f822e7c3938991083128f6052846d08d23de415e90a8934b28d423286db149600ac01080190ce62e1c3a0843d169a259c17782f7043a29d40fd8a3d013a269403f8e66947b2c5425f84b70ac615cc5ba910b0f8e2e7c3af87ad0f5e10542f74a3588ca1b6c25b84af005a008400c8a3508be196c2268a5b170e292c05280a30056006410e8a7503f63b8c15e9060946b119436d84af005a006451e8a350896189c31a853712ce0bbc17b8a75162a09c45788b2917461eec5cf87650f192ca6183873f0ed61c1a52dc2ef12cd28f623284af005a00642268a35814a028c52d8a35057a3ccc851828d12ce0bbc53a4a3588ca0294051802100323dd4771846b14ea2ca4177809a88e3025c25b84af014a00b401080190db6199432f866d089a117c2388a47148628d45c1856d0af228f476a8a38970728d4051802100320274239893505de288c5478b5d08d23cd414690a696bb028c797828d21412a3e051846d08d63cb4146909c88e72a3c594846716b911c601084b7012e19b432f845f095e00640168665089a11cc238809d151e2ca45ae8467014a028c73e4b5d814a3a0c15e8ed09653029474082bd1d9126461c980a71eee1e3c3af896f15f20bbc1cb8a7c88e311cc1138021096e19b432f845f095e00640168665089a1b6c3a784bf005215b42bc857f0a5626445948e6f06c2093441e8841108a1f8c3ee87e11162237443f889508e23a145c18b4516ba2db439c851708aa17fc2a44e859d0a18045b84e8587ea1ce4305820f0c9a1acc22a8b5916d21f1c5b284190ebe0e4c3c74e6f814a2c445868b051daa2c02594c021096e117c2578019005a113417b809b2259264601684c10056197c33286150cda1cf45944473844e008425b866d0cbe117c01684c10056199430a84af003211343a7873d097e00a474289910ada15e42bf852b08e62ca65948f6715fa0bdc7374f678f8e1f0459b8b3b0ebe1ebc4b1c3430e0d11ce03e80a508e6255c4a9896312be3b5622a843d14b7427c15e8f7293472c340fd8a60932312bc00c802d089a00ac4c8899f1346296c305873905de0bdc10e897d131a)) (q (ReplayFast.packedGroup 6 0x1c342a68b8f08aa196c5cd497d963a26344be8a309333029c0518029003204bc09883e1036525f61b58735014e02942b7855d15fa2c1403f813b02b6204c40d87e30fc222c4489874b0dce152c2e185cd03ba28024bbc97d0a1f028c05381af0f7e25dc4f741cb812e06d40e5850e930325e4014801907b60f547c3497d814e028c0d789cb12ef3cd42384929850a3f123eed06112f91e4655d847313851ba656d8a8704e229821f8c6a30f2d0bee17782ac83971d7c053802100322d640e587090e1a1c3c38887910f1a1a8c5218a13133e2d14563856f07c20f2404e8b2d13be2ba403f81711d21072e5ac875f0e7e1d1439a82fb07e2103c20988dd0f5a170c2ed86e912f228bc51389f306d6299c17f91471052217c0e582b5066d1ba63af873f0e8a0bec46e87ad0bb6104c20783f116b21cd41b486e90e9624243f1885f0fba25dc4c08999044e04fc19b47dd8ebe1cfc3d685db16b2299c3ee48dd86961d7c39f84b700421eac36086070a1a1b4422f878d0de61ca42ad85888fbb0da420983f10ebe1cfc39a80a501461eb4302874b1212244c3f187e110be206c19b822702ba01f4079893e8dd3029417e82ff150a2abc3958e051bb21e3415e86d31c610bee17d8b590ebe1cfc39a89950f5e1ec435786c10d92170c30285db12520dac53387dd0dd20bf48bf872b0f1a1b4c70247dd814e02940518a31145e289c4f98a4705fe0fcc115833710be218c3f187dd102620b40ae8159039201f4085817101e606bc49642fb96b21d7c3b9840922ce265489c82fb1446454451742fb8e7e445c2ed9167081226542e187af0d8224a4533836b0d5e1ba417d82fd146a0db48bf46e98e6a1ba454f8aed044e0fec8b446e98e6a08a43a589090fc6217c45888dd066e192c374854b15c60ff4505517f8e6a2a04557822707f60bfc8b451759242242289cc7090e1a1c443c8878d07aa1a8c56349298e6a25e44bb8981131226641b4822707f60bfc09f833710be219c3f187e1121222e43a586e70a95143e287892893471cd489c4929836a029405189291346293c4d4917500fa2c444b55175954e45d41244aa7814a08941148227172e2a9c8bec6c108260b624d1c1b5012e1f143858a3113460294051807d12962c4628980f293470da439a874b12221f7c421914b049e08a44d1865b1621452e1b48735229524a604b892912d61f144a54ed591f2210a494c1b5014a028c28982ef01ed143e0da80a5014624a42878ed51271143e0da850f22fa459c49f517d814a028c76ac5131da94596213833d059d143e0da916522f60294051850f1da945ee05280a30042006404e917985ee03c28b2c409132a4406138894696b3029c05285e103b928d639f802900421ebc3d889a522ca178451a4995814e25ce183876b072124a60da80a5014600a4010801905022d641e883d7025a44044c28973228611c408a89950ade02740788928a2032d6404b801900520f441eb812d077e102405380a322ce0bb488084271cce45e455789fb138605c4238819f1ded45e61b5873505fa1c445bc89bf138e26c411383fb027245a619b885f228f1f8c89cc9090e95440600c80291f0f04b451589b516f3043c2384b59881244043c94a67827604e4505479381460bb43c982ae93371c443a54793814600ac00c82ed0d4e087c15441b5812e028c0158019036a299c51f899b14da0da45be8b590f263de4204916705da2a5c1138b79055e0aa421086a706da087a5bccb790e163de439a839307a20f5c1df909f13b62b9417e810f07f6439418a479394da2df44cd8a3f005600a400c875f0d521e4c3c6913522661c9c56189db025a087c5b6810f03fa3e1a5bed17116fa45dc8ab4a67836a025c3e187bd2272288c533916122d229f41ec91469447293c511917787b22bd6354879694cf44e420480970f8606d439a80a706d2299c53c89a905da459c553822722ea45dc8bc815d10261f8c42f833707f62bd418383bf071145e605382fb05fa0bfc84f8af507a20e228bbc0a5014601f403f8b3712d6144407a5175827604e45b281e51435299e89c84090e7e1d7c3d780970e8a299c2c3872922bf1b3c3c64a67a272102439f875f0f5e06d404b80a50146008400c8a670e52157c3c8878d013a0f6436986d101ea24e2533ca670d9e1e5a533d13307b2299c2d989b8a273025c3e487bd036a00a400c8f7914c228c458e86a906d21d7c3c983e3226a04b489c41b5812e06d48ab915f22e72c743e48b7ca2bf025c0da8f790ebe428451f8b0906d21cd48608ac30e561e443c6839307921a8c5728b6d07e61c348af490d921e2432860c3a920c1428604b8f790502029c3e48a3121422acc8308393073a3ddc56d50a186d21d7c39f8735097e12dc182872b0f1a1a4c35189a3161a1c343a5890b0fb6235c31186090c161c1c58886c10f5e1eb47ecc4150aa217ba0dac0971fb2428c0da8393214245c41de836d21812d6609d813916b207945075171a2d22df43db8b78a2d31f0c3de8ba6a18343043e18af522ce09c45535167814a0b948aa50c1881243028b2c02b00421b04364823ca18345942134fd9812e06d41c98281005600641ed83d5078608647ec9167218241845575167803200a4096915322d21ef44cd9167158545a64d68ad722cf043c0fc8f86a2a7276c3de89eea183) (ReplayFast.packedGroup 6 0x6d404b824f115e11cc4be8f7922e210244ca91670e7e428c1b483770e6a00ac0108423084e11c417682f71ee60fb4182812906aa206c112823d0cb61d2c48887df1086091c0fd895e92fb0584238447393b61f0c4f5447188e611c2457c097049e3de485180a7014606cc1c983d307ae427c8308f7286671cfc25f84b70dde1bd43d889a50bdd093e0da8097014e028c1278333035d206e385870f16a11f8620789948667029c052833303ba15a42be85730216048c3f0870f0e222aea3f0c7e10e6a206c515913b062b0bf405380a30629206e3f084b7004200b422e8735103627ec55d8ab7157e04fc28b874b1212242c3f187db116222bc862854d0a6a17342348455087a2b5c5658ac70c1a1b2c540885f844e452a40dc2fd0e6a029c051874b12161f6c18ac857062a0e4c0d943338ad215cc39a80a7014606cc0d783930216048c0b38b150fc20ccc55d82fd227d0cce3f087350e1e206c3a589090fc622c41998791157d206e38787e10e6a44f23f0c36906be28aa3c8c2fd06290cce2e18735218a0cc4199870f0e6a1d2c48587db10ae0c544a1424f836a15a42b980970e6a093c4da89d313ae0da4387874b12121f8c45887910b86431440d813f13611e460da8573049e274c2b489d70a2e025c38789b506d21cd42be89cf0e9624243f188b112ee1f844f5879108aa1edc4f189ef0e821b0420487b28a9301f40b6424f849e06d42b4857d0ae6025c014801910be25f423881670266152430385131415288e39f875f0f59282e39580a50da21b7c36c86d50f2e0b4c1e483df12961efc54d493584e22aaa368c73f0ebe1eb4368878c8a93170c3028b1512ae24d44a7854912a526b65aa87bf160115261b485170e1e1cd43a5890912161f8c3ed88b1115e152429a846908ce3a824c2c91d121525f6127847110be00a400c81b50ae604cc1bb83d50846101c20484250ad212fc25b85f70f2e1b74303485f849e06d42b9809708e2059c42f8b510f8a2c04505895290bf025c0da847102d225f40b385690afa26142db870f06d21cd459b8b651632145c3df874b135a24244858b59154e1f8c3ed8a1b10be22c4457813f07ee14d42a6833708d236b24c2c097036a11c40b38985135a1edc4b58a0b814a028c8bc49ad8b6e2e9a4d4c91d115d26160da81690812109c17b85b712d525f652787c50f6e28c45298409084e0bdc49a424f849e11cc4da424f836a15a42be8573012e1cd41b4824f08e6274c4e789d70e1e1d2c48487e3116225de28b87350fc211544f18741103626c409f90c50b8617344f7875f0d821eb240dc0a7014a07740a185e103b627bc20387bf13951f8605380a50a9a152409f85c303ba26c23eecf071e0a119c784424f836a15f42b9824f012d1e464f587c51395093e2578019005a112c12787c50f6e11cc4f789cb06ee10248a7842688e7029c0518f34849f2d444f580a70a66072e0ca8fca836b025c0108019036a072c3c887dd06d625dc3f087bf0f6e2c64527881b13d611cc2b7855d013a2cdc5b2807f02763a240878ad302ba0db43988819065a1f7c0fa8843049d11ce40d89eb08e62d4240dc0a7014606ba3f0c7dd06d61cd45298ba70e1625f42b7855d16762da403f813b0e96244c3f0881b02b925f605380a3035e2d545d385b713dd25de04b81cb0f221f740da80290032042c4bb8a53174e1f143858b1d12fa261409783d322c610924c2c36b0e6a15bc2ae8b3b16d201fc09d874b130345740ad497d814e028c0148019025a2b5c0d9839307ae25e68308a7c92ef025c0e587910fba06d405380a3005200643df87b71632293c4bb8ad3025a06cc1c983d720c229e24bbc029003225dc09783d322de10924bbca4f02160dac39a856f0aba2cdc5b2807f0276056c409881b0fc61f8445889130e961b9c386854d1716115432d8b968fbb26a43db89ac8f23025c014801912ee267c3c887dd141604b23eec99b130a25e44be839307b21f724bece85084a456c8a14791836a25dc4cf897d144e288c4cd898116f21e42513c07d014a028c588892c930325dc511899b12fa06d44cf852d0ade260403f8ab716f2273a511c977133e00a400c812d12ee00a400c899f14173a0c097497d812e0dac4bb81b5005200644be899f1416042c096812f02b60f541b6855d0846101c5334a0b92ee025c1b5897d133e029c052899b1416056c09a813908e207844d84a0b836a25dc04b836b12fa267c0e580a7014a282c20381db026a0572505c36b097e12dc50589c30226274c2ae85f7125a284e28986069417043c4fd89f3827205724bec09706d61cd440d87e1122625f44efc70f0e9525f64bb897d133e00a400c812f13a6266c5bc8aba93370c141ea836d0e560caa4bec981012e25dc0e581b5133e0dac4cd89ef12fa3a0c5bc8ad69337266c4cfc0a701462a4a4cdce8310361f84489836b0e6a267c4cd89c2933f157440d87e11226204c3f188b106d61cd405380a500520064741812d16f22afc09d874b0dce267c2a585c303b926064bb80a7014600a400c8a3913023a0c0d98f86933f15747418a6713f62afc2e6854a931b1cd440d87e112261d2a4bec10b0e6a15bc2ae898c92ef072c0da80970e6a25dc08589990ade15744be87bf06ca294c4d6898d96762da403f813b02b6204c40d87e30fc222c4489874b0dce))) (q (q (ReplayFast.packedGroup 6 0x143e57e8b33140a1efc86c8b3a88e326644bc8471139626c486c850e8f27181c0a043f185ea03da127c0970cde050412789df12cd0c560148019142e1092127c097035a00640a08029049e0d941af8315133e0bcc21283d5026611c44e1431593be252a127c1ad0282025c0148019049e15a418a899f06ea0bcc0978427084a11c4202840307b21b4218ac141049e15a43a181ad012e19bc05380a3133211c40d789cb0a1e1d7c2ed87b111ba288a127c465035a025c3378141005200642c489df062a093c3c982f3084a0f544f7424f805a00a425f852b00321cfc3cc875f0cc6093c48483f10fc604cc458847113a625dc4eb43f1898200b401583050e560fc43c64315812e05040d6866f08ca16244ef80a7014a028c4cf81b3035e0f8c1e78161062a26e486c81db135a10443ed87bf144e44c456d47db8e1e028c05381af021606cc1f0824f130a2b5a18ac0a3014e06bc08581b307c2255c4f187bf049e254c4a1890b0e1e1f6c18a49e3827e028c05381af021606cc1f0873516022acc38783150fb622cc48590c50b9a093a4efc2f5138f144c89549b98146029c0d7810b03660f845008a0713f61efc387824f130b261418a46d1937e271c13889b885d30664748424f8e6a093c3af874b0e121c34387878d0d462d12127c73513be2d520d6c1410ae61ca404b866f035a181c28986d1049e0bcc3c9424f8c0e144c368866f005200644b3896f0f7e252c4cf842507aa282c49641ad828215742b78729012e02940518605035a1aa4174824f0fc21b6c07b8939220224fa174c0970282157430284b70cde12fc2fb8e6705d20bcc17a87939296259c3df896e85d3029405180f712ce25bc3df81b5129506b62578019005a12dc260802108ba19a4226866f097e02943c6875f0bee198c17486e10d9a10440d642e985e60ba4130826b13c6289c3c98afd0f7e2cca513ca610f7e29d24f1c9e31675285e1ea813308e1282e096847093df04cc4f5c4711259278e3c98a7c93b7189438349a5827e145c2a6497da0a21e424bcc0a701462664238897890fb1cfc2ed87b10696156a42bc8570fb621f420c4979835e279a4b1c10f10873a043c847939cd62a3c5ae879308d20a1c83147df845e0b7c167479381463cec374c28520cd11ce17e871108e514e62aa85ee87e31c1c351861485b31c9c4d241b5880e109a0d6c22f059d050604b866f035a00a400c867105b21ca4395858d02820f6c09981b508e2210a0dac2f306f63b220a0c0970cde050436b86d522561e4a0a0c0970ce219bc16c872907e21bb42c6837b0e5606b438486ef0cd20e4c05380a3005600643d78349081e06d417f87df07c606bc110816704de0bd44ad8967226605043e48b0d03fe2aca0a0c14108e71cd41af905285b300b4260802b012e19a433186150cde11cc1a0837505b20fc2239c0970cde11cc1a6873f07e20bcc2134473812e19a433781ad0056006423986e907e20bcc1ec83db0442210c29c893584de206e1a484268a730f6c17984af0cd200640168671089a008425b866308be19bc25f8029084e0d2c20385f3103611c429c81329087454c4f3481b8ab6162c2c181670a891ba601684c10056025c33486630c2a0b66374875f0f5e0b644b146e98ebe457a239c02d098200ac04b86690cc6185433781ad060a0f541f8875f0e0e457c16cc75f097e12dc5118fd90f5d093e20986c9045e0b620d6c0970cde06b43958ee3049d06d65788adb0f922b920d6c0970cde029c7bb8097049e11cc0d682e105d228f437487c9154506b604b81b5049e11cc0d6802b0032206c1a48843067609bc457c669044106b60d687de9087028c8a247df8052006409987de9037453412747df88e2276c4e587c913cd1e4e4b3895b0f92252a0d6c0a7014600a400c81ad02ce04c2239c37508120bcc210424f812e093c1f8c8af221506d605380a303661ca40538f77036a3b8c04b83f10cde442a1f8c0970cde0dd425f84b7014e2dd45788acf13ce2e8c1cf82f30842101c50b85f30b9605c47f341b58e52025c0da824f85e610920dacee3115d050656187c91565025e0538097049e11cc1f887c9028222bc518875f036a3ddc56d8ef9156645ac4e58793073e1ca48308f748f272c042d989ca836b11cc04b824f028222bc1f887c9146206d455990a1226906d61c983690e6a028c17e871120c21d2c530890b0d521f6c42b831303ea0ab4177894a8283025c1f887bd08e61dcc12781b5014e0504529879313360f540918f77084a2be48b691608f271ef4529879315ae0e4c1ec897886671cd438790c50e9607968ba88b082830ddc39f814108121d7c0f287af084e0ccc369878c8f27029c7bb87bd06ee10942118409080a2be449a916087e311cc12780970fbe1e4c1278097036a11cc51f87df10860ddc0158019060a1cac1ea84250652206c1f8821c8f2728fc561897d1d0a1e4c572915914d925f61c983d920c229b2421c3770812108c1c983d907aa44b453647df812e093c51f836908e606d439a80a3115e2c243af897d13d61d2c48887df1086091c0fa89e31586430453686a9055a0bbc4ad49e383ea0c143958371065244d40fd89e293d71c2438689e396da2696351878c932b091c19b90e3107925f605282250452089c5b8917d152d22be8ab917290370a048b08b7c88e7) (ReplayFast.packedGroup 6 0x219644f84a490c7225c252433790ce0cda430c865066d20264318336900b218419b4103900a040a403c80902051f464038102802b1f4400a47d98fb200523e9c7d300291f3e3e780149737137c86e4b9780a611324a9c43312a525ae051896a96fb1cfc88e45f5886617d25bcc73f222d2dd61b48d0e8317029c0c54187814e061a0c6c0a70319063e053818e88c710d4231445b886a116a06ac0a501a92dc605290bc81bb029406e47ad8e7e1eb25b6c36518850e461838390871f0c1c1c747b58e7e1ed23d7c73f0f5d062605381888a5710dc29540c181460302061c0a3018502ee05180ba889710cc22547b38e7e1eca084c30b02110cae182832a96d31d0485c46598e821962134c71b04d1118621a846088bb10d422e461588721852224c433089111462198450889f10cc227444d886611320f9c30903e5036e05280da81af029406b4a7d814a431a05fc0a3017d02f605180bc8ab71d0c2ad40d989ee036247ac4eb14f923ce39a8da290a710cc42948cd8d72174c47988f511992d9627784c296bb13b429c4b59858a0d5247bc8cf11ed18d631386350e0d2d563cd86b88fdf24643f74b5180b608725a2c067085a1f9c3fd88910102020c06380c908ae04ec200822716652cde02282930c421f523f7c7ef167501ae0358b3696770a340564b3780da0d52599ca01010226561b38994965b448c1234b2588862c8685d86989633119c0228b190a012c7601c8b1c8fd721e43f54b1d81422c664528ad7015502862358500813f027c00b80a0962b1e142de4b1180ca2802584c3370dd643a4430422384c60d5210dc223003a086a06cc0a500e60b2c06c4b0586da0ddc0964b01839a0d52533ca6709b613748584afd8932026257ccf09032e3f3a576c7d7104921a619b888110d1208648c882095d30144132822295cb10cc262844a957f02942cf81d3157d2b8e78181991f912b6e3f38ad792321fba569c43300be1132567c77d2129286e0538a1a95970c1c85f4ac796162c7c3de8b169187230c47a888895871dfc5074abf8312008c06b4abb8346066c77e4a858ed20e22424ca8510912ade0d1819b1ded28be24e849b145d2ace6028bff0f7a30021c6c30707192abe19e82d0945f1e145174aab8c72087a553c667043d2a8e3c2869a945f28bc34d48fd91fa1baa54fc17d001e09f254dc055034a041c0994a97804a0872417c8d3105d2a4e01384c2951f16ec473c8bf1149021e473891911490216043800101092036483880c950f04040be481f903e2a1648b8882916b243c45a4a81845e0b421c5c307071529f6052806901ce035a53cc06901be441a53ac069009a037c04d4a6d8866014c247844c94cf298485484e12149298626b84d52155294e01884c2949f054c0974a478de21bf43ca4a438eca0e2a51fc4390e0d28f62fe85bc94730dd42104a35a206239243bc8f510ed1fde43c87f6917f246445f4a3187022fea517c8eb21fa16f2515c06901f5289e051806901be035a50fc433099a016431c844c941f00e45074a1b820e167c0c44a17807202b2507c49d13bd282e3a1873f0bed281e50384d509b218044d68f6500ea12a4253904108ea4442503c4d3140b18048194a018072020a411c8f5104527ee029809c93df0b3c36649eb83ea0ab24f1c23b05a1277e4dc80ac93af14fc09749cf8f0a0a540d1869b219602ba4e5c9851189270e1858309006926e6865869a91db233c476869a9363195423b845e935b18048144859808a21620b2c26d02ca02724cfc229041d261646788ec92d7133406145f580be113a2f8c5f5096617c24b3c6c70d7e130a3d8c73f081e2e7a1c4c73f0f610ca618383c506560ca41c4805b0412041c01a495380a6123c22747f9860a048c1b8832a8fc30c1c3f047e58ff2245c3f2494783323c0249fc7f70cfa21e4450c8a1094924e644288a492630114496c0ad10d713fc3f4c7f710f222b23f0c40d07111f7e48387e883c326140538fc7201e21ac212895303c2109c2018931127e251c0b88271125a0f5c49c41e183c226143ef837912ce25aa3efc7e108122d643ef8930930b271c0f0c0a51eaa029c7e3898503c2077480481bf1436283c50f87b9201d26164cf80a3014a03c407b8019004214444c2499f814a3d540538fc7133e06fc80481e10fc210243efc0a71f8e028c780802b003202944a3838102e2400449683d707a624e41388285127e3fbc3ef8218933f21ac498499987b610924c2cec906ee0dd404e49798ff625de48c88e6896f19bc2c541e1897e029c25b80a50be617b42ab81e092df15a42fb496792ce1edc4b7495788120de42134953814a10148b2438385fe05c41c1494f85fe0e0a4a5c33f0676076a435c0a7014a21aa48fc921123d250e2cc81bf02f123761a5842691631f8c056488592322212435c407084e0cfc0ed4859815611043f1c7f710f222323c9c19901551d3646489171145143e487885888e3044c3c843158a260fc2127c92110d506b639a874c8283093c0a081ad0a1a144c4a741ad849e06b404b814108e212fc25b899f06ea0bcc2138409080e181c18a85f70aca273a238c0a3014a025c1f8824f035a19bc0a087930b8611c42878afd16662c843df83651676176c59287db827e0cca287c0a7014615f44cc81af13d511c605380a30a1e15f44cc81af08e1)) (q (ReplayFast.packedGroup 6 0x185c902c7730d59480e3b2838ca403185c42941798cfa2284413885102f10b0e1fd82c2a2df13748b751ff96b2075c06b51eb8c1a1c1a0bcd1eb02f118ae2ce859b0c5547f602a84cd234147ee2ce84c2a3f3012c3108444a3ef019c26f80c6a3eb156422e4a4f807e11045278080a3e716542c9803f08d2115c040813b23e5293e2968a4ea3e71104221845708b214c430590ea9f0f041c54d8f8712d5085610a8b48a29f12448a751a1891a46828e6c53f239947c6513841114f147be33e8278a32306348c881888467120c278806f08be08cc22e51ed80de10d42418902a39301bc8e451eb801e09e28f4d0d323c9479e1af8748a3cb0af45cd51e3869e0b428f0c481124d477e03a9133886a44ca468c76b081e1eba44ec8d111394776206818ca29b01248a651db81d2476614f80bea3af168c2d0862aa3ab133421980a301c246ce0e9859f01ae036c2618023058e46cc0c7462b8c5618ec38351d39d0a43345cd51d191ee20028e7c37f0319473623a844aa39708dc30981f2a393121449351c783722e8a8e2c16b02c60d528e1c4e110c52d6606b8b59220d47061b8832aa37f10f458751bd81ba46ee0eb81d906a92d662088b58a373014403480e521c146de083818ca36b13d426151b38eda0e2a8d8c44b089a189c88b51af841600d28d6c6390be921ce43986eaa3571a0c13c4b0183a22c02596c229165a24128d4c7250ea22d228cfc099233e02728d3c9b10bed469602e91a38996468629f844aa33f09ac07b519d804a087a8cdcb93107a09328ccc65b0d9944de0279136a32f014404c809d04be03da8cac07906a9435606390d50155464e33b8698a14b1a1c05390a4a323103447c518f80c602028bfd17f015546360228b3a924f13bc493518b8bfa16e28c4c80f0fe5461e2159160a29f132c8a7518589c606fc0655183825a1cc40975181880a10828bfc7e308851a2634586890e0d45f6096812f0e622d228bcc2851d0b1a0c0f48e84a2eb185c221517390ce232a8b8c4330996130a8b7c68310cd45b611f808293af01744eb51678996459a8b5c02f0439459e31e8ad296a32d4419551658b421c1a46fc60b0452192c38c88df119e188a8b1c40b11f1456e8ad80aaa2c3067c2998858a2bf22143ef910ba216285a8adc7f10fbe02028acc28522af285c8a9c7ed21a62c728a8c4f7144d437602990dc80171fd43f687d721a6002a8a7c631172d45362998440a28f1fec56b80aea28b1f3c89e51438c6244fe2468852a27b1fb4058513b88ee113289cc05f0c7a11424edc62f13b544d620987aea267120448151318c46236444c50d7a1ae2afa58ec4e5163944b602e8631225714fc22851239046129288ec42b00ca11a43ec888d0881445e29b853d0e0d1fde3fb80aaa223115c220888f1105442e0228469162244260fd8442a147014c29f90a2a203016426684770c72113285bd0b7218d43c602b8299017543a631081e90d3a28d413c4f7580923dd2871c5270211437623c806f0131431e080819502f143161aa90c18292053401a50bfa1a6031a85ec8230ffe031a85cc72d0a8942de40f8dd8a16307a413c50ab8caa116a854c8830b2e218a13bc8a10ff6209c3ec8a8704ee0322852c4f321e1428e247844aa14301bc01a509f8ac6117284ac55508b5419e3fd80c8a0a719f40f48fe78fb222827ecc67d10cd3e1e097872f042a0dc45a44f7990c623927bbcf3b04f13dd634c90bb1bb13dce40888ee9e7721444504f35899a016405e465183e21942771c8fd11bd3a1615e82789d071644450417b8b2e05ea740c53b0e0d39ae0cf8041016118fe316863f0e0d376629984449a1f43442cb8d0f02f1368e868859702fa343e0088862950f165c5434c438c861e6435a4ba786fe09f25d1c10703112e7e01c80aa966f19f44314b3380c6031a328c6290ca2185258ec063057a032255fc0630191299e278807501b92986083812e9487099404e49b18ed6103c1c54009837e250c00480c6934b00bc096499f8902117a493c65508bd099e03a888084af095c1338354924313c403a80d6923b018c3f690d30191002e064800b04f1246e01c8b32846701a411947d5808a1f5248cc743216d245e2698b1c8143134c050490f88562cda0b2c04f02c9241e39d89a4920b1ce44cf490389da4442480c0a32211083e39c820e8c9b1ce4326464f8e72193a324c7390c91192e39c864a888310ac22044458856111221fc42b087d110e21584428a971cec2a548ff8e7643123a4c7350e911d2e39a874a8a9b1cec2a647a38e6e1e8a3d2c7370f491e8639b87a088b310b422c431185fa0c42189c2fd06250c5e17e831688af10b422b48f9860e290a44dc89b14cd234e27a8abe9137134c530488189de26c2439c88110e5211e4408846903b220440e4879921e226a404c90f10111f6643c87d890a321e4428483b90f220ea413c879104d204643c8810900721e440148679232219a00ac919002920ce48c88329173234c45c489591a6225246cc8f911b123f648e88fc8fa324743e848d7923a246a467c91d11ad21b648e886c820724840814829924220a2464c8cf124d1f4e48387d29127241c4494863922e218a3e7c9170f9d227e48b88c88dd72414375489d92061baa44dc8ff0dd5226648086ea894b2274252489791361292433c8990949) (q (ReplayFast.packedGroup 6 0x47c492b5265808a1102929c88f21a6019c92980c70a8e4992961c06508b14b063b39074a57f110446185b8918f132423f80eb0a291fde2de87f7118d240e21a847512054af603a92bb886a240a161c2c304f93dc623b8ad286630d747b8415f827e23fa0abc15f0662055a95cc4c9251d4aa601c92a8a32b01dc8ca52b7899a112a95ac04101561fa493750878926421a959c09106f605b2958c4e709d2156a957c79b0d694ab648a874a94730bc451c527d88da018c26c87ed0fe2434c3ef80c9018e020c93e81390802089c1b38b60a557016422852a980c61364917d22f0101246648c8582a54f01942348080a54b098410d52a3805e007409852a1848e4a7e8a4874aa53b02d4157529b85ee109294cc40725214a5e40c8316915322a427f486b90d602aa5b2c43516c91f9603184d916661f9493e52958c162c22042d22501094a4e03a84f108b942ae27790aaa5230ddc2114a5394a60632947c04d01794a3623684fea33b005c8ce528b89d21452944c2eb08494a1e02d8131005e087a942c4df24a54a0e26c84fea50306fc599527f851e02c25ddcbbb177a10f45e04f1d8bc2359620a87b287671cd41b5813910110ebe1d783b307463592690cd211a4631d41ca8c789a4734841cc839f1a4534a603a899e9a4331dc69083ab1a51349e693927f05120a0c78e527f8516349e93f8d351a4e0e54696527fa4fe34a41d08d22a4ff0e6c1d68d20a4f304a493c527d88da00fc040527b89b20322004d0d121a6138c004517f808a45fa93cc7310659106e113841aa4ef1364065527580ce137c066527380921102938c71123cd22c602288b1088149be2698500a4db018c041526b80b604b23eac42b0fa946168c28943a19e250a934c7ed0159499e33b84d710c517560dc85470ba949960dc85eea4c7067c33c90ff0b7549862cb85bca4bf164426a8866a4bb019c22c525b88220b4292cc4c901c602f292bc099013608bc8e251b383a646cc01380d6a3b701348ed525589d614524dcc9b90161494e0338456950f2a1c08d83a10b7d431e2cb90c6a4a31104927c8c30b7549363f48502a49700e40318abf018e280404084010272089c48d5229863604b233dc67d04f919e60209228837b019422b41bb807e10ac2cb88a51146229c442886721a61f7c22086790cf6031c04080830a6214bc47e81bb037a0d9c1138804a49324e42205247808a02aa922c4f7220d476e26791daa48713dc53c4483890602742b6845ca48308a4125523f8cca087240ac07f22951b9e09d835d02b2204c40a911f1cde152c3738790a47b167c0c5523b806a270c11a8354a1eb1c0437b823b21e91d8e3b087630985468e02e8475234548e600b8025044148de2c88864a457119c27f52158e221d2a8f9c75b129d47761e98422a2c301d427891068f431d543d050b580de11742b48098a133104c3648b7ca0ef1b043d9507592ce1eba839c4c5172d3ee609c8f7182260562795c4d90a02489c0644f238ebe0e2251ec591147916660df8599241e031a3f3c7f115ae221c87d87e708852c960218293015924062fd84fc8f6b12cc3664103a02a48ac0818e9a89a30a64061449d882a1ed213ac60109f9040e2158465007e040c13a849d09a2134c26b84d920e642647b882c901c2441c0f6801720ae02fc140829f212e1884592427584ea404a2d3c4fd0b521a5a13ac465120200fc21584430882453413a8f230fbe169a791c0650102020c7918eed911e3bb2791c36708b2115c09d815910262e0c88f890511fe16448b74eed91460282596c2bd0ff62e6a480c8870b4f229c05041ed80ae24020f5c1ed03d6169a3f3c0650fce2244040808308b20d9c5964dcd8fbe293a6e5cee312092356032859123e520fe189824710333b5442d4685a3ba2e8a2d3c247107e188a081c03f0856119490a810320e63c8c91b907522c209d456b8885015611042d786cf22de41da081d2150206404a28fc5a70881040e2328065007e10ac776810b0206372c6e68275110a110c22087190a5e3cac45188a7111e1f7c22c84570102020c305813b06ce05644098b8311f624142ca916e84eb019401f87e711222294040808308b2115c27f813b06ce056411485fb1026206488f8ed511fe152c123851f03d24472081c10b00ca00fc2159237216a2b5c44280ab015a110c22082850e3206642d9852f0b5e13fc43388a30d0a09d44478623002a115c46a8303027a040a776cfb91dda453444388a71e5713fc3008f2a9f7348dc8c386db1f7148de01f9235851a02b456b90b5914a0282467c247216a20fe467883e9d03150c74052338b3e48c60d28ba2a45f489427f4ba790962b5c33e828d10ce02b42c78005174e06320b9c84b15ae19f41468867015e02b40b9800504f948b625290fd0b71451614281e9228948ae2469010a453067c05551b389ea46ca85fd0bf1145489e40188ac91df04042cb9052907720ec47752258fd622b23e8c0150fa22012101c1e90405224e44988a6a44713d42f7522192ee1a6290fc9851156140290ec03924371a6486580aca4331fa405652178b2e219a90ac4d320252126025884921f5484e2cf81e2a42303a4878520f9006228250dc1d31435483625980d317453e1e02c8f86842b1cbc10a5123a24605f2905c0e121e148261c5876d09852bf60b38afca40f) (ReplayFast.packedGroup 6 0x180482051ab83d246aa9dac4dd0379470e2c8868323850c6612e8318a767165c2c88feaa1df01a4072804f21dd4ec6182830707d94ebe185830703194eb60cc8fc4a757035c0e68b58a753119c28053a788ce49ba9d2c02301ad471e0d391c6a747041c0d3805b063e04ca9d0c5a322c94e7e25584bd0d594e7623292baa737229496d53998db638129cbd24d01554e5600f803304314e4e27a80dc86330c6410d5391820e063a9c7c4a7096a1ab29c6c72f16914e2e3a1814f06a94e261f3818107dd2d562708b54a5af110c49cc939120149e618f821a9b47066c6d151b1852a4b5a20dc3610835451602191448b33138c2cc511d891a46c285bc03f2239348e02490b683cb1c440f243af875e348a241c06f09053ee61ae8fb89f0f3e1c93c523789aa48da13ac4d704e9475627a91d4a453125c914506f86be41ba0bec59702f900460098010a70f1c343a551dd86da4772403c303100d37660248dd8a6df133c9b7525d89be4972993c3ff264d468602e91a0a42b0d7c90a51f387fe47ca8e6c05d23992c865908442a66f13d40ec841301b920960738824a63f0f4c98f52b787aa4cda955c059256d49e626692aa8d1b0dc493c46518d1a19429c2c2ff06024e0e341827ca703309460287c5184d4dfe9bf850096a32d4410d537f9272110a973c7f50d064b9a9bec40525214dee0a181e2a6f30db421353778fae19ea9bac265013d17462c885d095fb013c57e522981de43ba0b4c1692451465e0b39196a5cb016c97248ad8c02140a42cc42b10b11f6626c842b06060c04031846d007e14043ec88aca6e713340f6496b80b225aa5cbc479172d41ce2459072a6e3134c23592c2a6df0a9c05f536d8b22498a870c05121c14dae3108f748fc71f8c7355369a38a02729b3c053092243ba530c52d14c14d960d88f34a6c713b426152b981d64ae29b0c83510994d7e27f8fd911494d7608f80349203135448051058aaa12048554a3f80ea478224fc437147d08d626480e3017e13ac23d8075093e4414490845f046a104416e86c505a14d6e0d28107149d48162de867524094d660709244a6af126c27f5355891a287a9a9c1a514354d4696280a0a12b121c4294c4389da155484a8c430be14d3e03a8902a69b122431c8ad2a69710b42c884db10c54d2630b8448a2570174895534780b2132c2448631089922a62dd84d521fa22a29a2c52d2687132c23a8631089144e62659138a683014c23c844aa67345340ac52c780aa030a8f3c5912385458e03480e52489448e1e6916283cb04ec8f381e50a9d41be99c905124e13d0e26780c29e430e043419122971f17ec93388bd258d2e2e0838186970f1c6c3c841418e260502571cab715c5057e2e4815e961b1cc409491c0835b07fc18941418d2a1d641d28786812f0da40d640198032025c0a08b8b161a3c845c74b0d8032025c58683750812109c00c906f012d2c3600c81411716025c58687c5170d3c863db8b878cde2e1a00cc019201d29c62bc812c92bf04ec0ac4019803229c4177895e80330064015c6db201d00660518f431e4200ac00c8281043a403c837c2f512bd3d0e14282871e853c86051906f051a3c8299fc07f04994cf61138246a6771c5c3c853398e220c4a99bc36d266b1cac5a45333850e3c32998c28d1ff54cbe3ac894ea65b104c3d9532b87be1e5a477c04711dd4ca62098f22a64f1d6c3d1421186de1cbc108832c849301fc124492788fa249a992c4070845435e3f690d30fea1f5c86b532386e60caa990d153173d4c7e398812b228143a61438683057a43a2006c00d01914c7614680b0912f221c44b495b92ba256c01a44a181d6128298dc3d708494c662fc85f2a62f0e14168531580ea00d2131c31904c60862989c1a522254c4645192daa503138c940530b80ae4c2a987c057054202fa986c4bb0d994c2e15080c2a6131b24370530786f609ba975c06508d64baa982c4f100ea248422e81b90a8e1742981c34f04dd4bae97580a0a6030dc419345d380ea22ac2e988f709461ad297fc4ed21294bf6037809aa3d347a445152fb89e22d6297cc2c901c245826d1c3810d06368a473c8e70b794bde25d8034a5eb059c04f52f38e4a1fe2922c2c924894246798828921212a5e00b8a96a5e31374961447f89ce11fc037845ea1bf0a148bc90df1cd54bbe1878beea5db1364031850125d7489404152e9850a02b2412c06914f9128602690c8893f01d453e4011893e0044250817d07022094973c7d704f905f61c0819b02f94b9618f8218a5c701d449352e1834e286a87fd0ff015d233606b910703720acc46652df89ea035a96ed24d0cf1174e27888ab114623dc44f85d30b9e06e42a380dd08c60acc32186baa5b717ec26a8502940f14045038504a5b3014c22752d78f0a19dc4dc52d589ae453449c8274a5a70bfc1fe8868a5a308a4967c60b0c994b361ec8796a597135c2814a53814e168c1c38a52a4a7137c9294ad3898a2b4a898c4d70a011a0633b868122610c8610e821b03e20c8438344a58cfa0a2c1c084a510ca208c3eb817d001e19ea87dc04b21f6222c3eb89850c4207a4143867d21ee19ec34e830d06fe1dcc1f652c9899e0a9c060528b899203b40f650b58c0a4a2a463c495009a03ac27390b5118d4b1e2c88b14a58b021c34c5257807e11b42204a7994f2))))) (q (q (q (ReplayFast.packedGroup 6 0xa34a1f5469851a01149e094678dae3d8aa32c14302d9518e3cc8ab30f7e1f0460b513da386068c89e54618efe4fea18cc29706314a861b492a0a8bf4864a2ec8f7115644c2a2dc5af088150463109410a8b313549dd4ebb9d7639aa916c4e12459515e3be93faa8ab261491b5453815a136456b88a511595146444880f0239513e3208672a89b18043be92cb010e510aa25c06f08c1512654b9132a45b1df433b842b0bfa16448f3922d11ca10f4a2154478dfe1e32854d0a9229951163009420a88719dc34b5319a63244c29f3c62127ce213a7a4d1331e91510650b8adb231d246e48d8a16a4f30a5c93c543f89b24ee248dc4e500c61fb43f890d30fbe031c064891b01011af63cc86bca87b1394a1dc2bd0017002c0565249a492140297ec48525f946c60d191b0a87306e45ae491b8272100415f891a8fcf01143f354378c421a7235ec6430d7918a631b86290e0d50d603a845ca8671cdc39c86b4a4d70c7c935542980d2039c86d521b8cee486a9ffc0450886499430b93fea783135c9dc526fa06e18847fb518d8b3e4f0288dc49921b53b660b38a428b8b17148034ebf88060f0c47c49b9833e1df44dc4ebd88d22c42086c10d01013aee3f888871bb13ae621c81f10069289e1b5874a8fdf0c1409845c5944e011421587ef08ca11b4233911b1d723af403a84f108be4aec51f86431d763afc76c828d0cee02b43fa87ed15ae23dc93388a50b89446e51387ef08ca50a488d842b201650cc8c68ad7114a1fd447b87ed09aa13c4034845f0c8649bc8065433a3da4022a14ca3f2237446c3f750e7852602b43fa898521cd49be33b92670b8b1714965521989ae50a22e2c5c50d69457e90c926e91bf2294453915f11bd1fbe51387ef0dc11f9e26987e68fdf28fc3f7543186da0d523f7d00b200a011493787ef1149436e02890da9a47165c691542f80ea13c422f91610476496aa16d14d2857470c44154298cee1ada34fc9cb0d3d301e2998c06a84f4fa44415421a29a230ca1054258a8e06e42e85423914624022d3c8a70b4d50862cb8533032a16eaa0fd1c3114550763c2869ea837229448054198c02141299cc785033616f2894c90522524ce24cfd1df1e7922ee45d881d26711a06278899e8cff19fc3405417855a0fbaa0ac5970949504e39e858a944f289c8035411888642ee85d869ca81f28fc81c540d8856223c46a8862a81317e42f753db8cee137443150eb8cee137443345318a6214bc87553d188121eca53cc0810106054c11f9286944f289c53c8f0127a24f6c26b84d3210a01d426a91332119501e33b8621050e2c829edd00b27a210ac9ed9009201a19dc9e4c5fb279213f29edd00d0a0210ac45288a3110a4fa48a69406a7a33a648059409147e4f6c80493d1251a17fc8075409a20a402c80284d32812229427e940b8c02403aa04c42b110a3f648a68597280f3e3c9a98fc68aa3154438348df80ca134c01f88a51146229c442888f0fbe495c22192c311be020aa02d133207d500e3009044a8034b4c45d53ff8a5a4a1a771c51d1dc54ff69a98e90a7b3015c9ec4ed980ea135c26a91331db14fee33b869aa7ef4fdc10f53f990ce16b434d53f580ae0a849fa53f7805e04ca9fac1ab063e4fce099802f0441043608687ce91b3236431151b7834a46da9f8d3bf22c14fbe47089109a5313c469449a39706268a57ec06915f921264248e4ea7db1e6436653e587ba087a521c0510932290a513ca791e02402c51393e51fdd4fa62cb9266944f013406f884f0096188444587d727d2403433b8b2105020a4405d80bf2002129c0d481ab144e4fae7e38f8f0372207a9f4d3bf24854f969f28f00a3c70d2c8f153e79116261434f4b8f8b222e3a9f2c49904ca29d29f1c5971eed4f863108e3ca7bf079c8f75149909647ba3a4d1490e914f761828309043d4f6e26984d521054f6615093d4a7af126453a53d5835602ea584c49917b51d5e3ab8b08a77f0acc72753a5893244da9b4c1a7031939760a183549cb712649b44e4f8cfa0a1c8584e3d8cee2c826ddc5970336129221fc52d087d36e620582d094f329e471e8e4b1b7236ec2348e5a9b7311b42338db89c9713c49df4e3d94f2393c3a1874108ca01a423084671c95373e27a81d3274a063a53cca791c9a119423684671b6a1c0c37a843b014a01a49ea8dcf1cba037c0268a751386099471e86410c4225829eac069014a10d44e1804d1b91080e33e820327a720ec34e4a7994f2401a98cd2671145088e12a82228d7319dc45288f125961ae43cc9318a7a32294215867d24bd29e653c911b88ce401232bc657223529e653c9006a79f253c9e6c86d10094f2e08381a5025d49ae08381a724d529e653c846d1d31496e490925b22c129e623284f114f23c029e4d25f114929e603480df009a29e29e3c1a517154f1602882aca787067c0cc8f84a35f085c8d7516b803645aa18ec3050612088212ec25d063a086a8b6c06122da2a5a9c8c1b7272206ca9e0c1d316e2008c0c753bf8e821d0c03a8462a77b068c0cf8f90a49f14cc927914ca5cf01140cb838125ce02c274ac5970b223a5240fd14d103e431a76dc5fb0c023b6a3f1c7e322994eee02293b9a43214022abc6011d51075e8a68f9482c3135c269903082a311b42338e9e820b01c40eb8557020a05840a853b78bf6) (ReplayFast.packedGroup 6 0xa4c33b89b920513dd614a829320a93cde072806926ce058c778c6db20493bbe18782049ba7374c77780471e2d374e02180411f4928d60439192893b0a749ea42c7814a0b1c91d4163a8d605ac0b180e500d20ac6135912682c7058c15880511dfd058e0b1816b84d64f5a0b1c16322c60ac478741638dbe09ac1588f0921ea119c0728465013e05ac0b181f50db610ec24e8dd30c423bc415982871c9e28d48c94ef181ca43d4232809f02c605ac233843b03ea1b6c24e8dd30cee188415891611de20a1c7ba4dd38db60ac403480e51ba64bec79b51cf80964f8287ad0f52373012ca0350f5856243be36d8f0ca1af0144a0750978b223c2a835c11d106f203c41b4ef19de6119c7784ebb8bf63c2a698c04508562b5c442886728b602c2693c7430b0d2a2e0a181de8563126415846e9881a0e421c5d1cf27050ac636d82b128d246e4a3d82b128d243bc7cd87e305631b7c15842c5801e0812158c2b101ca1194135809f00d205ac0b182c51c9613c4490916108be4aec5ac841121ea077c36d86f5060a0b74172878d27110b1636d80e508ca09ac04f816302d60ac48dc843b07160b141638a8b093a471418283070dea0b74172878d07cd127639e87410dda1be4a27438b81ca119403490ef2372458c88384f5093a0e2c14686e898f307f4239449d88ce40bc819902d245a40c21c5d26f1d750c9e81a91c320710ac623280e500d209ac04f90ef237202a48b186db1a62392c278892122c250d422f888d058a050c20882b1226605ac2b685690716471419390f50dea1274172878f1a4d2a2e37b8a8a87170c1c1c586f7238923e647c887b1a4131d686b901491f331d40c68c7911f20eb46424d51a49a02b2698c6db01ca1194135809f21de46e4022806922c634c406a93bd25320be414080b10fea26146a89037202a41ac310941c9aa3011405887f5130a119c81784671aa218847fa4d5188ce40bc8c990309a63119487780a9036e46e4072826b013e05ac19386db05624ef41728d31111b0a344464d318f2e31d463c8c85075a407480a84670efa425a693cd27203a405486b8d311aa13aee75d8f96a87b0a2474d4d25863e016c6925213a42606329f9c3dd02612236144888ca4570a2480c510b83464062692c4430882185c29693f2826f1b6c09b4cfb99f607f46924ead89a648aa697c2891d59237e3008f9e8cff134c94684d3008a229445188a715ae22143ef910b11be110c220940d0e3214bc33f4bfd9a5e0bbc1768bfc9a5f2f6c17b8d2e826f04dc8c394691f3500260cc8008a7ff0d9c0318abf018e089ca4050d7a03a17fc80b41378db604da7c0c1a31ead3dfe4808f5e9ef7181c604481d903a056251fc781147909ce2ff8f6483d7135c7bf413784e604dc0f5826b147e51a4a1f9036900f09aca36451b8d0650f20f5c13704e609ac51f94691ef601140568ad7114a3e0209bd47f04e651dca41826128d20114a208a1702a61fc444393ff063e016c022944102a622c4296842b142e1fb403181f50fe21f7c936888708860d9c38c81eb0f9e03f409781370a36042c05490d7100e05bc0d950d7808a285c3f887df24da221c221944106ce22c438c81eb1daa091c11390d6a8ff1b7ca3f5483a8d23a9229cc60509ce14e2a40c13908022d82a3fd47704e651a4752810b28d2011450b87f1110e110c714926f1c5a49f2a3ec7810b8109ce14486df04e551be1428e96a0b30a149d647eb83323f4a3f3c16724d509cea3787eb20b209aca348273206e51cca3a427384d601143f3947304e602ac56b88a5250651c630082851ffd09ce13584d9008a10aca38947d114a4a0c2d985ab0882220c1398862a8fb09ac2158885088216bc433827384e6032403093a4a8e31fec8698885114611042d992828fcf09ac14087e728e151ee1428ffaa8f318cc54b8ed8a8e718cc93c546f8fd63d5ca34946f04d649e43198f608fd71fac82cd4690db64062756c2851d59223614290588fd751cc18f81f5050251a402282610436185c31984431106223486987eb28ee38b475290371c5213649255477a8d23d82a3ac2851fed3e0636b91311f0151ce36d9471850a51a47fd546f850a3d4a97ac49925e951b603793a4a0d71b7c834901528c241aa51fc0ef147d1fbe18587eea8d7039457e54698a3251a4a18851928d2458c1468045121e3ff49e086df1fed51a6a3486df051a19f4a1e946b0dae40e2a35c28d287f0114a1f54698dbe51a47ae4ba3834e2e8aa1ec045287950c624c91b8a81f0c141848218a5e313d40e980d6a55f1df42e04a3f892a4bd248dc49521691f9e97280251db11dd68c38fa88d03404c9a590168c2310e430884c28a331b7c28c4647860a50c228cc5190fce3a8228cc6d7123607d43f3868120560a3481c80651c46387c022842b0faa22c4056861d0c321fd43f687f1130a223c9ed87df25e2146458880810c8e0d9c123903b107a4fec3ba88fa92371f9c4878ff68d031f9c48d940f0d02138451f4681808a0a3405687f511ee1a0481d4a3fa3be40d2340c67700ea477c34090350c864aba3f3c7e7147e0a3474f804522bd516614693c08fcf28fc022828d015a4f043f386d72061195e0398656947f246c1468a3f008a4f048ef9459207d246ea358ea128d63d741468045121e1b5c70f8e23123640e2a35c04528d2)) (q (ReplayFast.packedGroup 6 0x123422749a5850642c241dc05b052e098418f883a90ef132c89648758c7a132c895483b826600bc972483180720c7c02d80651622020411f8153134a4b92340c2610c7249e2298c0e1064f015424e431984c251ca163c31f007e110c2208d250c2e14b40c88a7915b6491a100c2830d0614c207fc4f500b6097410e8a9722d607bc16391bc8173039407f80b90db63a9205cc0ff01721b6c7cd40b986320c9c41880ff040200f4235806501c2137421680b9221a1a0481284cf0d0607a405f80c1002e20ec0d48fcb0202165c7f3483b81c24434341901105063eec97890230fa7497ca0d4681864e03fc23586db1bc1106e4419174817300f4235806509ba10b4140829f053a406434187d31fa602e49e4903c81730a7407080a509ea234c05c91b2840311ac07084dd085a3e347fd8683099e0a7c05f910d002e3fcc10090a91f890806978942d1ff103fe41883270632038407280ff1d2e07a41438201053a443474e8467239d080674b8e89008e3a6c18782010c2e188489f8e9c81ff0c9c418831908d619dc070842d083646e407f8f931e6a4434143829d1f2206c43c291d527f651547cc40ff88d6106c8dc80e101fe4434143887481ff106c140829d08d646e401e80650cee0384216845301fe3cd40d891d510761a04a119016907707a401e830f1d1e08068c9883b040903fe0f48e111c2a404418781a127c21e149fd88e511d223ac88187cf106a21dc72780ff04013eee80887d31f95106e33b80e1085a3e3420d8ff31e6a4434140829d1fe206c43c291d527f651547fc441b88d60384216914d1116220c4c2888f24ce4fa48e193b50b1e3f147fc854709ea106c4694e8f8c2e44fa418c31901c24dcc8878327085a20c47c98f9b08ce3a3c7c293e9114609d47cf4e8f81c2443c7cd920b03523e4414593e11f3d20c618c80e126e60c9c07288311d3a119c96a8ea890630c640709373221e0c9c2358831204a378696a904490630c9c235831901c24dcc905842d1062378480881a91f9640a49f488a304e937861458875a7c240a2418c46b01c207b425584a7241610b48a692d51116220c4438985111e4fa445393b51202151c7eb841b8352378480b83bb8f0a0a2c9fd4327864e0c6407084dd085a03947cb8ea11c3e388c7fb80650076191434181e91e6a44340c88281053e0a7481b9015061e1f4c7e791d5206a16443c293db1eee414c472883110ea03fca2b82018402106c1dd47d383d21f4a193c31901c24dcc88780a901ca0c9c30b8e8f26ce3a8481b8469229a222c4c2941d20753a3e1938617063203849b9910f01ca3eec7478fc108d200fc221888b130a50747e14de18352074c8d38dce864f3e5c18c80e103da129c1308299152e035c0dc9373015210b435780e526ce3a84234914d103e220c7e781d3064d0c6618c8de11e1143d62f9855d0bed3fb60e980dc9bcb1df48904de186321b6c81b8f97051a39ac3fa89852289237e1458f028a3313d48ff43218b3e074c911431986423ba4937831886430c64233832101ca461c744432188ce039428c91d91bc2379423388df0cfd0c667f690f51e0a1b6c786863900be12342278537089a12ac13080e51cca11ac6e18dbf085a44c497d88a511460a04145916f27d208748b58f03212e3bdc0f78319064246ec1c3818e9fdb0394a0686db1d4a19dc0728e89051a01047f6540d8db600e42358d3128b23e6a998cee924df119c96a8f10a3b3119c8c350f5a1ea3fdc0728e971dfe11ac26e91d90db64cc28ecc039277143d687a91d924de0a1436d9332a4df11ac93786db25863c329f0c275010e515a97dc46b258744c4452897728ae3c42937c46b007a49a626e93b8a3b33c24a3a8f091f2e39ac3fa89850db640dc8a2d457207543d636d80e51cca039475280430cee0a4c7448fed93723aa2698c19f122d191693790210c8a03846988055093a40547f690af899e47627f6c4dd085a1a0c14190af0a623fb2857c68309ba10b49a98107034a42bc8898591095622840c6885121e934c6a20846901c210b435790371f2e133c14f8533229a07a405f90b71106005c08092fb064d1f4e08083810fa6213482a47e385064f82322d02124de1f8ca208d311e1114c62cb83811142214482a413d8d06019423484dd085a1fb43f8888f2386218c3e7888725864ed42ca84410c8a04f42984d31a06e388c9cc804b085a1abca3a8d31032206647e78a1b064e49a2698c46909ba1a0c6988891258619149da8065009610b405891450fda1fc409e91c310c6221c2ca8531088149fe9cc901508d213740d1927f0fda223c96187390fe2221c3ef868328191f8e810944108d23e5c78494750fc5510e2999451229951060728ea0a86b167c0e98188a863041c9b453e187024152937d3e10dbe0394750846924dd50763be9442a80f003c13f53e18dbe40829ebc2911e514f561b48246a4df1a4c7fb926f109e222c143898523254d9e810928b1e090396a1880e4a60b23948c9516388ca4c120b5c1a51e690396072806926ce05ac8b18163204d4e262198053138549fe021927e82d751ac0b552fba5e23f3a926c053091e471404c5127850e0a3478b4f3794ba07f4539416b82d60394034936702c63cdc78250f586fe41560f493829e6f058c072806926ce3e4c03480e51e6e058c9b38dd31fe6) (q (ReplayFast.packedGroup 6 0x38ac029826b155637fc59287f321fa1fd44c282931a62185c33e869d1b9f1df471b4d31a29e38ac4a98a790a5a378c71b819f0c024aba555c309060a2aaa5acce070fde2fb47098dbf1bb636bc01c8b59015634c40cf8dff1622378a5acd15316b134c61428a1697db36fc5f68daf08da04da5f6cbed1bfe36fc6ed813708ce38648e4826b28da38cc6f1819f248e34be3fa87d722f12fb66df8ddb1a5e11b42338daf1c322fb48e482810a3638ca697c1371b7d2fb612f90d68fdf381c69780e51b5e1fbc709846d014a13e41a18309068e0c141858d311b7e03849228e330172386421a9161124244cc01a82b303be015402b8de31bfe21247158481099e0a7c5f680c1061e06a47064d3181ca36bc3f78e1308da383c6e78e191a6244cc7198e2709ae3c5c6ff82851d2624c278bc7ef1c2603946d7846d1a6238cc26b805b1bc6067c28c8e938bfe38da6e7c0e51b5e1fbc709846d28d238ac27c8dce9c1f03946d787ef1c2611b4a348e2b014a13e44e184351c32373e05c86d31c6534c6a3486d31c5534be70384f900ea386405c8b598dae38ca3f7c0e51b5e029438086f508661fbc0708059221a42bc4e1829d1c5601d47068e1908d612343ca878518151fbe0728daf060a0c2c6df80391a5e005c03080751c3211ac6988de30a7e2d643f74da3833e4ad2697cdbf086603946d780a506120c2c01a805d1bc6067c69789171c3134be6df80e51b5e10cc0528309061600d402e8de3033e2e7c56b88a51206389c26a85030bf6389a5acc13302a606448ad48df853a13348d0936490d7156c322c6070b091466020886a89fb0c241858435214111462cf8dce887f01a49c4441b809e059c3f743bb8b8a05f61538f428163011414480b125ce1fb400790d102f90e2e097837102650d2e8659192858f4f5c78b421ba7d23a4a100c46d28d104f6083838726d103fe49082e714cd02e6072842d017203fc0708055093a42bc09e8ea11d363a94145878527f623948e193e927fa3a8a09ec0ff017247f409e846b01fe02e402a80e1215e127426e842d058e409480c803f04363fec14181e9069608047e9434b8d064d4c08381a5207a444c91b84ab0fae0e2a10dc0ff0172015407090af204a38bc24e901909ba1abc90581ed0532069425384ab095a3f4c10d8da308350b1e09e846b01fe02e402a80e1093a0b1c1a583bb202246e47f8434b885a23944c293e9115624041a593531f8a46e47e5434b9ff246e481142c7827a11ac07f80b900aa0384857849d085a1abc90581ed0532069425384ab095a0b1c228821b0c2e0a2c8088fc9007e509c221421b84c2503c052825d043645ac54b821d16b20c940958eb901ae07bc1a5938b10f614ac3cb843e88a30a2c707443f8a321c1c3d98770858f10b426e80b901fe038402a813d08d619dc14c920b034a07b425393e1058e185c8c988e527d23f2c01f8b20858f098454b821d220e079c15993e31fad04f607f80b900aa0384857849d09ba10b43229015206e482c0c881a5282a3f3a07fc0e5027a399475080b901fe039422984dd058e3a743408e970db63a94149842d14f2185c8c988e527d2470c74892e11d450b1e072815128d23a9418c946f277503fe072813d01723a6c1638ea510ee039409e8e651d4213742298e9d02a203fc69793ba81ff039409e8e651d3a011474d82c71d4a36bc6d980b9085a016c14d82610c660874a1e8033227a03fc75142c781ca04f47328ea10172114c1638e9d14f218e474b804323610b1e0a89468827b04f405c82c7087e3eec22884fd0d021b6ca3d44fd851a3eea228c28d216110fe1638039027a02e4216843f0db640dc22893db0fda2cea228c5910b2e40d49708fce887f1a0c7128e210072017426e842d014a4054144843f206e132c31884510a76150c0d18689227a02c481a87ed09ea13f4431443fa02a0a24341803903461e1498e87f5130a10fc34e45a7a7f6261445580a0858f3c24235813d017221dc78682c70d023bfc14392c289fb163c8b842c79e0611ac26e842d11be1e149fd88e5130a223c9f491c327b622ac9da8ef71e16163c27e854703a613d4a04413d827a02e42d38fc320a63f041639025050a0c647f942c7858e0c64142939908d63804a38867e858f0a04235806509ba10b47168e2928f6098416386830cfe49e4441861710c616ac8bf4fc188d63f0484b859725c23bda7e0c42d22de3f02829cfbb1e0a3eec23584dd085a1a0c82992e11dee165c43388a52751414e84b8f0b10ce506a7e1c5a720a63f0c858c6db24553f0e8298f03027a169c7868dc31b7e0a0405c842d05063bfc02d863304c208747e1803322de03fc84b50538b4e04f47dd90ee9f8711ac7e0c8a504ea3c427ddc03908d649a22d3c13d01723eec2358fc3051a11ac7e1867709ba10b4782803f050e3bfc13092790c2e110c4458883110e26142d393da9f773f042358fbb25853f9e8dc8efe9f8719dc7dd8f05007e473c5908eff0c2e098493c4fc1851a237a7ddc039278104f6322902108d23c24a34903701720c6409e46458c8a3fda09ec46928d240dc01c8e231c3e02e493f90151fee068c02d86330536098410e81e7051204f40584f91a7d2228a21fc61714f1041630b843e81ff041407f4e1588ce51a2708c67726a1378614993c0962318e453cc05d0a7e) (ReplayFast.packedGroup 6 0x191a689ccc903b533962038b8b15c5254e4a9816c95770a2c79443b9877231a463883a518c90ee62f88abb19ca0ee41d18d12a7330cac3798108a427329c65687bd196133269098186956f2adc661ccd519520e946404c63874a2232630c4032521303e2db85b5181d317e62f8c61198617346684c618b9617246644c5f98c2317c2e38c62a7274e2c5df85b117794e2e5e28c110b6630629c4c04123614db663f8c850b6231f29aec56b08be156a118c12726b908b6118822ca6070dec959809126054da62c885fb25f54c169f49304927324e48a653678d920b4251ec77d14794d962e280f8a6c70644155896aa6a70a9410e48bb89a600fc23480651d5a44ac45288a3114e221444787df088206f4041852f02760d9c45d854aa6a3013406f80be89ff1364441888721a6223c45391f7250a172427f4a01a1a61f7c9ff8a009aab08346aa422d845a00d299ac7670f594c7613292f4a62b10ac8e152fb8a66498a977c781201d0b161878047058a046a87cc0a509ee43e2973c4771b7d4b86233914c86970d2c05752c787b61e5a307c60f03e54b0e0259410a56b1bbc37e8640a55f050c956c5e103bd2a4e2758a9314f949fe21a84e7098549be2498c0a9e2706ac789526986920cec13752678992124c85a491b8992246a904c59f246246dc0ea8e0f2411246e075891a837706ec795526589a62c628b8d1f7244e3ab2279c68709e645c26e6c8851b9908ce06f8232846b015411a5245a4ce106a28cc19f0a3147ee02c8f15099a13cc7934a35946a4b2a8e2c2871d0944f62ad858a91df019c4775125813e026c03691c49e4f10cc8fd911c9e2b12b489e4b71859a2dc2292c5270a4a0632789c4cf054e4b1a6b9c227224935561b793349a9f101c0f14d4d841a46a2675c4b3096a1dc2673cf271e2533966728d4d19ce17346aa4ce59a9e33942e38cea9a9f17242e58d4e911b406444682871e29197619e834f1dde05b232bc06f08f2014c86e809b0ac61974a2542339ae608ca12ac2550cad3e1e0d28f86a2df10b48b7514981c64522342c1070d09327e38e8c9ea46f125ca144e21840638825a2c4df1689233627088cc8ba713842e9522f8ece130a8c2c101032a4612915c4cd23994896215941f1201488e03191ff857a49ea8fec4d900c642fc94651d9885a4f6a8dec47b257946ee233943ea36711e403782650c7227ec84fcb9725b2129c84f4a1f8922287a8d3cd3101be443a8bac059180d456e41681c8a29303842e25145857a3caa89fc501244a463a89ec68f223944ee45285a9259544d610085c4a21300fc3ef8887221249b2896c46d239d44ae269846b245d3bbe02e8eeea1c70a34a1d50d788ce4992867c7852039432e9f2821ca1630124a2150a18d9244d2797c7271e5e190284bc01b0046026a836c1fd20a71ee48364fc3804a007404d4fc1953e0b42170c2e11501225644a89129ddf121c7774f17837e431c86791f69ddf14fc572413d8b4604f2086c03b02193bb62cf80a7086a4d8a749c06925e138de037845f0cba026a719c1a911a538ae0d591129c4f4bc40e9845100e636e406d4e19809a4dba709c03f0885383e0d4930a9c1b01a49c94dcb82724b4c9564d21862620641254c9f86ba044c18b4c9d8e72182c6e543af9a420ebc64f8c9b072e327264fc3a9073a327a703c05b063e08820a2c143028a035a0bfc7b718050526a318c1a824305240bf812121c537fe8a487fa9bc70a3428d4a9fa20e104406b45df8bbe175c261414b8a52052c08444d180ae1342428c82710a22a7a6edceed26e1373e20484030ee12e9e56b84d9051a2cec057800703222e9a0b9cad71676001c0b94dbf80ea13c422f4dafa19a46aa6bbc0a509ee2a4c5b8416382c604da184c309060a016c10f4d73814a0c241858435262934c607285c4980f132c6034c45891a459a603c63122752fc630092dc97db17ec9b64beb8fae4efa21fc0a5087d2d7603a939c945713dc5b88a2b01b52ba6151863315d12d66183830517d62fc41d08c0295570e8433d4a318c2e29b24e1c53f25551fce23381368fdf07a43cac0471ddd13f614e81b08837228c965439f8512146a101c7ef0fe6381c10186db1c55080e6ed84d90406384c20d8daf08da0e7c6f1849da29a221c4538500873f127402a82031c26106c6d7846d0d261c0437a839f053a06ac3c693b0873f1a4c05187010dea0d141a38307060a38343ca878509fa270c03d84811aee35cc1ce839f1a7e02d465c44fd860e0c1456a8af7073e0e744f680b514f5127602a82031c26106c6d7846d0d26028c38086f5068a0d1c24e8e0d0f2a1e144b68c0b138610a6240807a88371a4c3808307060a0c2c074804d09fa059c20d849d025a10a470681a50f0a28c46f744fd9c26028c02684fd1c32119c07486f50e0a378c24c8545180d080e21980a300b2270c6ed8345068e2aac03d847510a6185c955852d099a47346f18aab068e0ce40b680591b5e10cc05189c300c219f4101896b0322373c5ac869d050e287c6ff4b5989b2239447590d321fa031c2e085bf037217e42fd858f16ba389a101c03b0d261c0437a830505020a7414c8e0d0f2a37fc3c2830f0406311403f8d729557133434987010dea0c1407490a326e644346f18dff053a38343ca878525dd1fce3f78e071b7e2fb47098b59229e)))) (q (q (ReplayFast.packedGroup 6 0x302e9b68c151816354a60ac5b70b6a35120a8cc1502a216d42d88c6a982b346468d85b318e130463e187b91ab1303ea18813d22c905460a88c6c981716cc6a444c189824bda25fc4bf097200d25fecc11183e10f46054bf9a6663bfa5fbc40717ee353a5f9c08d17ae059c196425384a62f5a5e4c08b07a60f445f98bc9009a3d0a5fbc0e5084d2f2604583d507a20f4c5f98bc9271e0dc436d86d9084e101c2028bf509322f34346823097eb03dc04480dc9793022c1ea83d117921d249cf938f17ea101c36c896e979b09945e5ca9721b5040e39e8743020637ec72f8bcb17992fd61b886db084d2fce1b8816d0252022c1ea83d1273e2f243a4938f07a61b6c36c842717a2101c118896f92de181a5e4c6db17912f4607d8f1302d92f3e0398bd097972f2c5e78171177e1f0c5e24bcf97f61f0c5fb4bcb97961f0c5e74bcd97862fe40b88bcc97cf1f0c5e14bd186920d445e84bd5895212ec3564bd1814a48ec883423184624e4a5e4c37110352ef60cf86792312047257cc18b02952ade66a8cbd0b62332a116c4af095208b21c1c3fd070500664f080190069279e258930c812f243404b49d3977a1c3c5e140d580d203524dfc70d0e3232fa44acbc5178e1edc5e1461386d2089c125446f86d235ca230c7c30f72336a0a0c141196e32fc6698cd9190610f434a907c82831d1c1b4891112163b5446b824b044e32446448c97028231ca1dcc5fb200d0e8e44a846e8117022c21242c7858e16cc2da8d9a858f365c2db8da484b3452407c42318322303c9c541519a2e16dc68d410395f2040c5e885c71791040e2e485cb1829022e17289bf05ee040c0a8856b058e31845fe8bf507460ee49d8808b0b0212a42578259161a1d249d482ed05e608c40fa8bd484630dc49808b4904621bc40f944298c26120432c43b98206022c25382e508c108e620381de81170b940a88bfd0472022c0fa82f30b0209645868f6e811705441dc808b090226fc03d43b9961a09645fe81510b020bcc11c81f505d60b8c1dc81030ad60b1c25584a7241601cc06787490bde317c67293a8877331f4641423985e605440458581058e2ff45fa825918c22c341b8938d16924adc37687090472274c17589bf0772038421449d3937e0dc45a486ed047205440458103094e4a6406d84288473101411c864687470dc408f939882070bcc17282ed06e2040c5a48709256e46a49c68bfd07462fd412c815118c22c342be83b9a53215ac948840927522adc65183b913a616c465383a518fd274e66c8c85192e26d60fd8f74842b1ef466e41ef999a333c3db8cd082074a6410a8bf302ce05442b5857d13a61d140fa8bfd07462fd412c8c61161a09844f384930902040c17289b5046208240f78c7d0e92317c2f882891dfa0e049098f3e842b09844e9874503ea2ff412c8b0d042a2a5c1758be6842b4df41b8821502a215ac2be89d303ea2ff41d18259161a31f4662840708124ea462f85f119cb0a247854cc5961a09645fe81f513a631845f9816702a215ac2be8745023e0e8c7b78cc5019e4ec2662c61708ca18e424980f300e61d243238c5f0be237448bf8e5893cf26dc4ea89e70e1e3ca4950822913c931f66328c7d1d8a31ca4f3c9c1136e3b144ea49d397fa09640a885810afa33342b58cc5137e1d2466d85c718c232b45fa9291080e4ea42f88f2c937f0d2494849b593a6279c4da8ec5137d2ff65fa812303610e8e1d184d105d64c0409380c297eb31845f9812325322e2a5f9c15106e20c925f3c2db1edd0966176819102a2318412c82f70cce4a645f38ae31716061c8b5930097cf43c405d812726012f5e0f7821c84b30bb40c88c6106e20c14178826126022d2409386ed0176339412c4461a53203721d1d0f122264c02192c49902d90b1e2be815186e20b1c1958167064a318417682e506e20b1c5a487f905ee43c40fa832b05e62c3420b86df25324a445c5840917aa15b42bf86650cbe17c42fa8a9708c205445d98bb704e22ed20a8cbd702a22ff41d18bf297af2f7c1d18bf697ab3dbc5ea8bd717ce3b145ee83a317e92f9e5f083a317f12f5e5f383a317ad2f565e983a317a93dd611392a09edf2ec45de8bb517863b1611393d506d21c3c94f4cc381723a7a609cf0f01723c1a192c32506e20b1c19582e516921fe417b90f10dbe1b6c36b863925323c0c0a98167203240546618c13007208048498f6f1d83139433b90e29987458406a80db00c213d463a8cc32032405489a80392256423a661cec501723b0a192c371058e0cac63082ed16921fe417b90f105e62d4454b81ef03e21d24661864705ee4a645c582f319ca0c942b6857f2751330e39e888c98273b1473f8e691bc63b02446c7410ce50c9657186df064a4aec60943258dae196433942c78e561cbc446812705da0bdc09180bb161a113c1928c610db64a645c58ae3058d304e3038c75177d223617982ed05ee0dc49808a9721c205b2163cc1317660b1c4468cc3087a328a163d0251eea0b1a651cc7d19460e946604c13a76a223463d4af99836304c2e68bca82a31f7463a8af9032e05447e54cb184e232c29dfc781159e40629ddc15120694ed665c8ca1074a31ea9d8c4071a254ea62f88c5f202d4e7606d845b00f514ae29587710e0d1d2639f84090c8d09161b4874904893ca620287410476) (ReplayFast.packedGroup 6 0x325c11282290e92324c64c87410f6e191c20e900e90bf025c116808b07a60ef41ea837110be09c45db485f85ee109c204900f10be24343db8cb0921b09c4657488d921214c242fc2711959025e116808b07a20f4c1ea8371012e2ecc17b8c851906109c2048c870f6e403a361c40505c6109a346c40505ca109a04bc573045a022c1e883bd07aa0e4c1b880971a12355c6a48d2d17c61c3c17b84271d92101c6ad8ce90eb61a3204bc5b7012d1a361c1886f121a14c61b4874a812f15cc116808b07a20ef41c9837119fa351c69583690eb21a346a587b7012e0e0c8f98ce302de06640ca840703b63c447cf8531084d025e04b886e8d1b15cc04583bd07a234ac17f822d1a8e1cd41c983710e9215a429282251a86338c1fe8383027e4f32292c4090bc22fdc1c48239027a05b2163c08502ce0842129cfc5050e3f4a116c6650109072e0248dd90a6651420a8c9bb1e0902369e182c6810b02142bc808502521a3404583d106e2023420e816d02a2097c2bb888d0c8d0236042812906e205b404583d1010a0234398857718d505460288252815f015c05d408d811a0214094852d02a60c347c78bcd1e01023604583d1010a04a4959868d06e205b40468bd70e922a5c8b580930ac61cc41e983bd12d6030c53a8545094e12ac9d8852508ba17dc7c78f551f8e401478b9008811f072c7c9408581160f541e983d106e2023c093811f063e1b0c05780c3137e08b44b78085094e12ac264885f02a2113c5e4816701f24524824485f90be109a4dfc2f70d8508b6048822d04dd25be057808b07a20f4c04781270186132425584a70d860f541b88ab710be254e17b842690bf101c204896e8f4312ac2538407081217da057c6c3011e022c1e983d5015e2adc289816705ee03ea057cbc9015e022c047831f010a049c22787a082a3302c0fd81508d871b0c047812701160f441e980bb010a113c18f80af17920f5478287a11e12059c732846d196a361c2db8d908d87023c093808b07a20f4c05d8085089e0c7c0578bc90d861e867868f050c423bfa361c08f024e022c1e883d30176047c0578bc9077a0f541b88305156e18147868dc31e22120c3be82391dee33dc66a81711b01120e5c5943127622c0425984b9179d095e0738d30811f02141b8808f02da022c1e983d10282254c12b80af07aa120c5fe8f0489071df478842c79e663ba212bc08f015e2f2404583d107a60dc40b68f0d0283013405d408f811e0dc40b680af17923c34074900a811f0dc40b6808d12a64acc042808b07a20f4c1de83d5060a023c39e87250afe095c2b6832d084e45ac10e84070812061c0f88c7d0906302c0a08695156d05060a08cd51b4a16cc6cd414186e2109c20484070cbe05046608cb9198e41e466b41418be205046bd8d9519ea36646cf85c702e23f420a0c5b31b1a368483c8da6811f0dc40b6807d12a64acc0428bc901160f441e983bd07aa19cc79482f71d921b0c3d08141058e054434a81fb10be1c347ba808e90bf36a42d98d9c8283217c4df8695199e336466e8c710f7a07ec0a0485f98de334c66a8c910e16217a3d0c3d107a60f5460546c385ee3b240468513084e181c37084071c1a1b0c07b896f0956030a057c0851792022c1e883d307aa0dc45f98bbb177a02bc959816d12a60bdc3d049bb833e3e4a3d0c07d0ce63ca43d08c8319023194639870d10bd1e860548c0b033e144c3d18f92815f2eec0458371063e02bc04882f1126902be5dd82f7010a049c227808b177a2eec5f98bc907a20f4c1de83d506e202bc605819901521e8428987a381f634c407b47a19f96109c2038b8a815f02bc6418c81190a31dc4dd8c650fda1c343ac83690e963b244848c87123e1edc1ff87a323861e825decbbb1792022c5de831f01520bdc6734bbd97762f241b88153061a254c1468bbd05ee3ed25dec041177a14cc8124bcd80822ef25e0c28d28f52eee0428bc901160f441e983bd07aa0dc460f8bdd178205b42b48127023e0c7c2278bbb197e2e2c9d8929328f60a4c7f78ff31d2e32f47fa4bc181160f541e983d117ba02145e492d902ce2f345e04cc5833e3e3a5e0cbbb033e3e341498f9a97772f145e08bbb0d2a409265fd3ad05261faa5eecbe3176616dc5ee40d5880e101406a4cbd88d251a265bc90b0e95328e12f8bca97e7022c1e983d50afe08c417b808b17e60dc40b6831f0afe02a45e483d107a60f54636cce718152fce0428c6d04af1c9439e808b07a20dc4182841d04ae191c5f98c6a98db1c9439e80851792022c1e883d3077a0f541b8857f0ada059c196805118da02448b58bd70e92191c20381870be24f0c62f8c0b051a422a63ec4b3096a14aa636c72501160f44635c37102ce2f34196408581160f4c1ea857d04620bdc0424c1f81160f4c192c3d50461023e6b185b31ac10216047808b07aa15f45e483d107a60dc41928085183e01f40b6811f18162adc0fd815104de08b4503c0c319cd02162be846502a6281c0428c6a864b022c1b8831f064931ae6358eaa983f15f46368c7d183d023e1b88127011e05b263ec57d09f2171424c80f9046131b62be848d1d6e31ae0498230983f307c55b4c618992030a60fc621210d281e249904c810b13e403e8c0b04622adc07d80f9229225ac0619049140e07ec0424c1589b244fa55bc2c7156d)) (q (ReplayFast.packedGroup 6 0x12946fb422d81c6132427580a50e061c041a283430e0a185c36c8e55045a214c28a8e470c4238ec02b82d10d22496406d8a930bb2060c2d2422d8c2e19c4244822d06a110fe3418e56861300840bb81e1068a0d0c18483b985a22092184c30902ee36d436c921d1ca90c2e23d8dbe861305dc18486d91ca90c260108177061210fc91b8350861305dc80786171b6a00e418583091c76188472384c50912113402e83b886130c241dcc9b91bd10c2e6da817700420d1419c823f0cc619c41378dbf15a6392472382178072120c056402182ee07840108e571bbe0c741858db5042e0ee48ab8dc88773185c72a822d1c76188484a8e46842f377c1858db500c6078472b831d1caa19dc2728217019248843fd430b83c2085c0f08e57063a395433b8ddf09ca00840bb830b1c9211fc321865b0d6e0ee483988f11c76391c310845e8617395433b84bf1c8e0c2c47286990c2e18841dc8e3a861710b4183830b21a64f6c93a858f0372063c2cb8df6897f019c72a84e520e6185c833845f8cee488218ec6d902ed085e72b82bd1bbd00860f080211cad081e02b82a1063900860f081770cc619a433886d9097e4d34182820709ce117c01092391c8e10ac10b82a10a45085e72a86771bbe1394807817703c21c0c38082171c8a142ca3088e510c6163c348927e840f07840bb86630cd219c436c84bf04ca4d341a2834305ae0d141a3807b0616377c7238e491b6a148c23482bd01462a341038d1c897f0d1419c826f20e612fc0758e570a47377c723851b1b9112fe1a2833904de41cc1a187010f5e0b5c72b8e3b1c8e39543108c1d17d21acc610448395b63af220ece3b26d6391a1dcc05127b90d4671d86211c8d085e80787010dea0d0c19c8307060a10843c78e450efe085c5ac432592e20b1e3df8968848b433493d4231885a137c477422d80ae4f7210bcbef072a2fea0f0c6d50dae05de1018e4c829717a420a814f07121bfc2ad41279102005c23b90ab095a1a3c225844d0a4618d2057c46d007e018c26c85011e56305497688a3044e0d9c8698d73018e20f404bc40102722e4a045c1770cf50216300902080530dc404583d507a60f44042872f012e00a4057816d024e04a418f814b084e1b0c20481e11e86318406184a7095a466437041e181f63bbc0f0862518d9078636c864083170d34213414b85ee02ba084c6010bfa40d2081c5e31509035660b8c190f6e306a057c08b07a600a41b8816d0252025c192408987724022036c28d1e4900a604b822d010a1cbc04583d107a60ef41b8830506a20c7c10b80af0126022401480a30186484425484ab084e46bc20380d50316052c2c14029815e0bdc057808901260dc4361806d01160d4418f8097045a021439783d3077a0c14213834d080e1e8401480d50b06120c04640d58a4e12fc08440af80da022c1a8831f058e025c04283d107a60ef41ea80af01aa101c08180230f41040e10b809b0aee08c206ac37101aa022c1e983d106a202bc036831f077a02346648023223501b61b8808b06a2021410b82c7012e0f4c1de83d5060a09142b1857703c2035404d9097276201b40c387490be2317c804841d020644920f0c37101160d4418f8245010a1cbc1ea80890a4a14a48d782f703c114a621b84330a8914961de831f0e5e0f4c1828527021212fc4a944c199d617b225fc34d080e062c2a285a30c7d09161b8808b06a20c7c0428217012e08b41e883d3077a09140518141018648440498089095212ac2138583235e101c57c424586e2022c1a8831f012e08b4042872f07a20f4c1de83d5060a091436180930112160c3a18953080e102420e86d10416052c241c529247a062c2d18483256247ac9ae420b842e082c3978305235e130425f811e8907022407b8bf514ce3834258855b0a5246ba122c351010a085c1638097045a0c1412284050932160c3a19124848b022c1a881f5058e01f404b822d07a60f5412240d581ca03542134245976a2ec45e289d317862efc11387c304890d46042837102ce292a08fc771093d025e04b86690109025e2be848306e2022c1ea83d307a215cc3468351024e14d404b831f023e0ef404286a10e5e0c1429284271d920d24203860f0c4a196c2b481670a5631f49ce84be8a4b1b6c04b448386e2022c2b98351024e0c7c04280970d4a1cbc1a686f9084e15f4225878686a3021404b83710c66292a04bc525010a022c1e883d3077a0dc4304812701160f441e983710a6a02ec18f811f0a4a025c1de830506a2120c42f435186e215f41a683510c8e109a47dc59f2861235e0cf8ed090bf41645fc46478116107409383d107a60dc42b9853501760c7c2928097010a1cbc1de86470df21e1c22584ab286241646e147878db61902304ca4b0ad205b410b86090afa02343c3859f247a06342038953212d1e860c3808c8a6b0bdc2898167084e03ec2b485350185120e5c58483080e254a3c3cbf70c0e061c28990968c13050407492b90186109c29ac7a10c0d14961b8868d01160f4c42f8c670a4a15f464545258ae6022c1e98c8d045a32541ea8c970e1614c448588d71352244476a8909223e0da439a83bd19121d6417f80850e5e0e4c1b8890d2296091c03e81f502da15a40858c8f0a2e23ec29a8609087611a432089070d26316c3c385250f6e3262486c3d507a6) (q (ReplayFast.packedGroup 6 0x355a4ddcd5b1a6e1f146ac462ba7e604ba279c62b09e5011e148830f008e464c7b9811a93530db41ba821e8547250c1518bd492df268c107494f8afe02724a1c7890f16127a49fc5910efa462a494c72b0655203e08085970a664534441888921a2203c87e8a86923b133c02a81a5262622b407c490d83520a744b548ef84561acc107487190d2245490a4147828e4d72417c3fd129e072441788708d771e6c5aa86bb0946190c2e785472895237e26284488b73222444390fd114e4d5c2dc48b184d64bd2456c29f1e851a7e3be869f147922a62fd85911151228615e828723a51fe612f8ca31f86027c10c872f0ff1220633b84d9051a0af40058005000209148f7485f8a5a4d22412c107174d201e14c822c8fd717e451a41f1857a49ec0f88dae8e0b1d641c146f589d2142c26146d181a24552352cbc117f117d64a192808a8718e424685f48a77119c441888724a6229c2fc8eac84a7121c8b341f188da018c88487fd24f5072e54f81de815b3f1c0568fcb04a63bdc0f88e9101ca3d3436f8fcf02c6119c7e691c91faa146c1298ef7039624a2129c1f11d22072c8ed825303e23a44135804d01d24bf47e680ad1f961b7c7e7846703963f148ed8fd3239e1bd2056c1f11d2209ac0e58fc5092202b407492ab099a443479a8853013e14b4140829d0322185c0a991151f9207a47c2830f0f2a011c83540ad83e23a4477b81cb1f8a453c7e98293008602b456b88a503e23a4436f8fcf01ca3d3426c87050a0513f607484fc8397072c7e5853b16223e120e5c1cb1dee07c474880e5026e14ec7c281f11d22097c36f86d11f9d14ee0e58ef70a763f2c33c87f5130a07c4748848f22ce3f4c0e58ef71bca3f5a29dc1cb1dee07c474886df1f9e461c9b484670a75072e0f88e9101d24dcc7e5921103220a6412f805109324bd46518fc3013e3e1430b821902a60c340e541f183e23bdc2a18fcb26aa1a923d0c67d05162a8a352c6f50d4a150c7e586df1f9e07c477b846b1f9a45d47e9846510a6185ca268fd68d4b1a9436f8fcf09ae07c477b87eb1fa61e84140829d1f921e1490f93fa8f431b7c7e785431f9607c43d08ef68fd71b7c7e781f11dee150c7e5829f0f4308b47a68749a262018c45190d323fd1a967e28fd50d4a1b3c7e946a58dbe3f3c3528f4d09b2018c01e8ded1be24bb47958501182a090412188a5114625dc42590d3018e100409c880510da19f414381e904fa1a6c3c2932e8d4b07c477b85431f96038446f822c8a871b7c7e786db1fa6150c7e28253225a1bd22a1c6db1fa619f436f8fcf08da00fc3528443111626142a186968d4b07c477b86a51e9a0a6436d8fd30cfa1b7c7e7846d0c2e1b5c1308fd5152e02e47e687a1114a24043a447a18856497c3a4d1331fa11a9636d8fd30dbe3f3c236803f03e23bdc6f68df100c61a9493d87fb0ffa212c44287df109e110c9368fc50c2e02bc11f805705324f7c10e46a5857a1bd20f8c1f10db63f4a0f8c6df1f9e07c47a684d900c608047e58693091a1d247e686a50fea1fb456b88f721a6229406381b90dae3f5433b92cb25b617e46218fd08d4b00e405480ad0d4a2e7a3a4c6df1f9e07c47a684d91bda37c42358749114a228c4538ad721a61f7c592924a8e931b7c7e78f4d25061c163008fd683e31b7c7e782011f9602a40f88b9f15ae2294382848d25c64d3c7ea8fd10bf64b2a382c0a11f9913f688684fd1e691c0e49f8b3a8da3119ca368fcc8d4b3bdc14687ea83e31b4477b8def0e0607c43524703811a1b447e58ef70a7e01743818fcd269e473423a8fd1099636fc22785fb0fd6185c51a86551fa91c0e77b80e505d23eec37ac6d71fa91b4677b80450da21bd405688b115ae16cc45289011d5a4a0c7e88fcd23be3d3237acfc70da23bdca3487eb011a2b8c18c90588da33f1c0468ef708da119c17488071f9918f618f8ae88a871df47eb453b9fa247b47e641f1850202a47e59059278637cc57184cb227218f42a1853b1c0e1a240f886ad0f121c1a352c28d1fa50eb617e83f721ca0eb2350c3650e1e3ee473e84708d1f1024542464797ea03ea31fc31f00b64fda31ac70f0a2e23f2208c4112189183e2088e5c875b1c5c1d683128c130dcc3928b51235117c62ce85ec8bb30f8477c45a5827605720aac07f02a914d639293228a571c941b9832c8a4f048c1e987252381149638d81fd252e092a291c3cf2405139e0a9809e897f1e149fd44a589ae22b2241c0e103d911fe13592fc88bf136426b8ee6887f11a409b441d8d06137445043b98cee13944504351851607a4310867d109e4b0c87b888b07424dda1a2c2850a350c7615e830980860a1400542358cfa190c26b86b6840f1df48074021846a0c2472a802105020c7471d828d051637248008057040e19a4a07431d846a0c2472a828700410c2611a831c8043008411ac6df1c4108b6070910c83c3247450b41778b524762010c02102ee07841a28343077205dc36c81e102ee008421f83091b9208b46da8e5506a238ec01e845f1c8e2c842348e49046a10746f4445f83c205dc010843f0612372472a80e30992395c2758f350322122480792ab0a2a14b42fc877d28ae272c2e043519caa038c2648e5709d602943818701068a0d0c02b930f05a21a4492d92591c8a036c5498e490322163c0c1842d09ba) (ReplayFast.packedGroup 6 0x34541ad857f1b1e101420384031abe33cc6bc82270af215b42918d891b16057c39d940085e30bc41758d1503f23502198c13b0661148e09c813f18a615b46c5418183021034291450f87be35520e2c171038a20b4415850f10da1e4437183828baf4a246064587880a100c6af8d4104e235e2285c361045207f438d883e895f1cec19b88b90a9d0796917907482bb05c4417410380fe077a067c81702b102de1ae933a816704540888986805f00bc17b840925120f5c3a7873f0042109c19e8375019e028c15380b3016e057437086c90d7e040c25781e480971104939804b1f1912be2eb868e82070bdc94480cf054e10243a783d7005e02cc05b815d0206126407c9149091a400a223c171015907964b38d77004e396c07c410385ee1b8435f86c901461024213837521da079408189671aee009c04e80f883cb0bdc204842706f243b42c5415d8146102417b842706f20cfc87685110a26057436a87af0dde1da43b381e487f726dc4e281fd13c105763478b7927a21bfc3b38b652279033e20482f7084e0dd401790ed019e0574288917b07f61a3c5bc93d10ece1b244b38d77004e007c04e80f087f70bdc204874f25120f5c876802f084e0dd41bc80cf02ba14448bd83fb0bc6144c2c543fb87f612ec96043fb8a221bd4013801f03ca027437780f1214235dc3d741e58a26144437a8031003e1634096852882bb102417b8427067a00bc07d80f702ba4f441688e0c82bb1b2451540cf805e0bdc25784a9095612b428586ab135203dc51586e0805f4a241eb83bf08120bdc213833f1cce079435f802f1a26353c01885e712ce1bd405b80f6805f079436486c108120bdc2138e6706f20dd41ab833f02ba43b494483d7077e1d3c39f80cf005e0e242f385e9231a23cc2c3844707f50b5616a8f9287f71b2436082ff12ce00c400f8433025a177c4f289d912ea27045c589c502760fec43845df811a0a9c8a4808e8b0f102417b874f25120efc1eb90ed084e0cfc1ba81e5019e00bc1c485e90bce170c73383790726161c4b38ad1134e27a45b1810f0dcd161e067840905ee109c39f84478a1602dc35580fb278a0dd419e80211cb5077e38d81fd1a4100be36386bf0ed21e9c01781de83cb102417b842706f243b494483d70e9e4f443d78f1d0bbe17a43778031003e161a0aec5eb02ba102417b84271cce0dd41ab833f21da4a241ec83d7077e0e4c3a781e50ed21d9c22381e303be033c069802f831a294c00d802f0a1602dc35580fb055a2a9c04e444785ee10240ae84270bd60d5c876928907ae0efc1c9874f0f4e177c4c58ab115d227220f2c3890f5e179c2f085e903ca31044c58967016e1aac4f5847283cb079464d8d6b0276111a0f2c71115ca1b042e18caf1956329c6348ca50f860794837845503fa32843338ca88bd7102417b815d084e0de4876928907ae0efc1c9874f1ade3134656810f0bd60e242e185e90dce35f22f5d2890726102417b815d084e0d5c1bc874f077e35bc1ec8d850e2e43b462683d7195a043c3c8885517062bcc1ba8d111cce0cf419f86fd0ed21d9c5a88d830bbe1abc3d38967120a078c0ef850b016e35fc067818d01f6199c00d809c8bbf1d9c3b4840905ee109c73393d10bd62c820aed28907b20f5c1df839305ee10243a7815d0bbe258c6b78af319de32b46c28af105fa0d74087933b10aa263437e87690ece26a46ae89891b062d4419e8ec893530bdc36493d10dea1b8435591b505a5263685087af1aba1b046c189898e7226324b1c37905ee3b222efd289077e0bdc20490ed02ba255c626444786d6258c6b885b51ad9057620482f721da111c3d786c121420e2494483d907ae0efc1c9874f084e0d5c1ba89891352144c4e38b110bbe05744ff49a99352326c57c8d6c93531cd417e8ae9195e32ac62e8ca719122e2c3e18097121249c24c6c22b012d26264c58c2b1312177c57c8c488bbf1afc28985df016e28ac07b4447a5120efc17b84090e9e111c1af836b1881111e3b387690dfa4a241ec83d7077e0e4c17b84090e9e26a42898427138e0cf41ba8b51162226346188c410e22262c3b4874b08e6242c0fa81fd1cde312c4e986a7256a311c370844712cd26360ae8ae919d9057609c89631a1a35c4385898d02b20574088807f1ad215bc6b34b11993630ac6558c5d18d208a438882fd0e6a1d2c239890903fa025c6548c890d4e4c2257ccaf9162230ba57cc5b519e235c409c89638e22258a4d4c74525120f641eb83bf05ee10243a789a915f22c446578ba78f86403a588cb110b6a313a57cd28907ae0efc17b84090e9e35b46538c49021e04e457c4b1182722c442da8d70971708a41158c668b0f04b4294858696b31b84288867296a31b0483b8659086a13b4590c4c30dea1aac3704b11821e2be690a915d02b126a66768cef18ba30bc67883b715d118de24f863713512ba63888ae5821e25f490a474f86da0f44210444b8996112a1fac3f5044e0d848cd45518b1a16143a7855095b7121c26292548473050c11c4ab7899a037c71542319fde402c7c78231015926fe0298ae4937726fc4dd4aa38ab64ac42f945158e86504a259c4b309561452307c22f0c1d2a4e0218285150f13646a84a75881e0e4222dc7430e82116a51ec33f0676078a4e9c1150f2126fe4df8d350f6e34ca4dfc7bf0f76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x71434684270d9a46641a684070cc6198424f8b710e6603e42b9809c838b0f640178bfb0a2600c41df84b9031a0f441c982f70976007c01384b1067a0cec1ab837506ee04b40e286cd23321984572809d17f2302c1fd41c5859e0314068863715761edc57b8a1d15aa26ac4f683ff0272043c0e24abb806212e40c689e915e62a562238a188c6f00c425c818d15f627c42238a2084c717cc5d88433005612e400f8031152a109431b868d06ee0db4131931b077e0f640c6812d05aa27b44f487b713e200bc61042638c6e1a341b6837706ea2da45d885f3152a109401584330066007c618826314ee2aec53d87c30f6e29bc53f8b458d924284370850d256a19ca55dc433003e00c46154637976217cc54a84250866007c01384b100622aec88380dd080e109c8768341067a0dd41b68637186229dc5a28a7b18570f6c4de812d02a12d16010802b003e009c3e18a6f0a26396c07d46378682008425d84b90066007c1df83d9005e1dc431b82ac95772ec42f98a95084a00ac25c803115764c6c1e883bf07b2063461080f7005e144c5fd4abb886630c452c8bb30daa03dc49e4a958866409417682f705ca0bcc49e89411576449c9ca83bd168917ce5d88433204a00cc00f866f0be620bc54a82ed247e30aa54ac5f3105e009c1bc868d0962441c337865f0cca2ec421990250066007c2128ec913ce01b45d9912f14b117ce1bc868d0cbe19b45d884b9086610dc01384b1086a0bdc19f8ec9084e279c20386e101ba144c5d985f315462a344fc8aad15422a6454a85cb08aa426a417c4a9003e20bc05f82ed084930c62198bfc985f27b44f487c313b930ae893893c984310cc00f803112d225b449787b705aa25c409683771d91307e2f087b0983b007c018812d0ae604ca60bcf31050a417a55dd091051a2aea606c3ed0806109a605c433011d2ff6036902497f72fec5fe8b810f6e2dea5fec7bd0f862ea25fdcba1174a1ee45bb4bf9886610d482d905d08d63aba5fbc7290a892da621c84350d8a2da25fac1711fc92fce79b81f903f62b225f7c22922952fa63338665138d20ae4158b3887cf18bc319801f004e199c353809d07ce0fac1b8812306592f765e78ba90f822dea5e7c7c70f762e0258ccb1917421f245bd4bcd8066007c319821e97930dac9c34bbd974a1eec5d04bbb882a2df25dbc02b16321f143dd8f1d17492ed60158b1b162e1edc3e18b1f1e3a2c2a5d9d07f057a3da25d8c6db171710cc8014b51836a03725a2c27112912c864a1842496331f143e38b769623269c3e2898e95f329443dd8a5495e31cfc3af849e95d312ec25885e306ea1a343664ae5966a2ce43db8b3c9513148c5444aa7954e2942515ca2b17312a9e51987c5149928ae5ca87c51625271e57f8b350f8a2ce24dbc03908d6285c56b8b44935312ec25c83791b9e108a438cac50f822b62415c07f135500ae415802b208920ae21990291352403c4db882b138d20fe3988544905710d481988711055150600f80310a820c8c098482b9056407441f8f11034620fc788903b08664994814482ba07620fc788882b086640a471c84d30406461c7cf8a2b015a066458c4a2b803e00c40b381a7027a460c24f49eb803e009c8cf46c789721b1a4e3ccbd1d5126de21a903293533c4441fc83f131640ea49ac375126926362db8b0293171b7c80749678ff637343fe48dda37e2c0a438d00f003e009c914483fa01e1b6c41f43a5874a0e5c1cd8a7a874b298c1d28b1a90db21b4531839d156921b61cb839514b9217653d82711551210e4218a5f076a2bda421c39d074229ea41fd00f09f2009c21a9033208a20fc7b293590172411a41fd00f107e0af436b9046907f10d48198433205220ac80784a90066007c5cd88490ff63ffc44281ed04c20a6410e80e90c2e384c754482f8952007c05f83d7017920ae21984352066119c81448198066007c3199352902f025c41e8246901f17ec8b844df89be2c623d3c6330545064e0c98049101d1bf64e68add074e2c6a37ac04f01d2069405d433f867e2372373c2bd24ed1b8e77d81951de51b1e01881890796063a35fc60128f91aae01891908d1f16442fe92be89e713cc265844c8c5704c431591a88c1f11dc85545eb86f6183a2f1c37505e63b222ebc85713a5161e1ea836d05ca46020cecf93033a3c1219ad3bd066a0684774452395521f145524335a77a3c0a18bc5e10c0d05561ae871b03fa0c5c292885d066a26440aa4311880e101406d42f18e1e1d2a16dc367270d057e1bc831102be357c20282db084d057e188852302be314c1bc866f1a2a089c2eb836707b20f5c1df83d11b2632ec6bc8d75021e02dc42a885b049e3b54382824719e6101c60682f1084d0c46337831085bf101416f8426862330340af8c531a2a0d9c1bc85230b0e35043618d5f0622364c2f485e31ae917a638b81f90bd20c4a188c36707b60f5465d8d75021e07e418885e990324cf22f1c271077a35e22c3c5870845177e1c984248a470e4c0af8c5306f21094992842319e6101409c8d5f0a4635d429a91a9021607d41308d1506ce089c0ac8a57048d148e1bc83930846100c6bc839d0bae35021dbc35d021e1c5c1db884282bf15fc6c7815f1aea149c65d85790b6636220afc15f0afe363c1bc8579084636242d98cbb0b620f6c6c9415f8cde) (ReplayFast.packedGroup 6 0x1b458c88af177a296c137806d01da06440e283e9073109be0768191005601b458c88af177a07145d885f306460e641f5831f0636311c78e852305ba1c6c209822f0dc20b5c47a826e8a4722bc2f98323188e10cc0c880270962148c06e8bb305de2ff455d4c478dae0ab21ccc0ed032200ac0368b19115e2ef421983991e3a1b5c801439988662b2c3e28af307322862565c43315ee0e6450e4323887210dc565832316512ef625c8031031a307c0c448af977a1f143df8ba880db01b44578c4701da06445d884a9003e312499580c2989300c4076819109722ec43c7818d0be5311e5d880ed0322071401584a90866007c3cb83df063e302c06183fb0f7e298a605c3050e562bc42548433003e0f7c18f80c307f629fa457c8af181530c639f875f0042127a457c0ed0322007c01881330e5207145d8802b0f1a30743af8a57115e2c2a605c0ed03222ec425c84a90866007c018879702a2030c1e6818d18152fd60c884a90866007c16a80c3053a10cc0ca8fde94bb10cc0c884a9003e0b54061829d1f5d0e661cc8bf48f1f1cac3b283c90f1d01b601580ed038a2c5c6188191176212a4219801f086e1e5c03687290a8a30741ef831f01862972036cbb10f2e03b40c884bb095210cc00f84b1204a31243b28a53188e0f7c0618a7705aa01b441d83fa988f064400f80310266311a624cb4f17621e5c0768191086600cc00f80310f1a0b643958b8915a204cc08a8c47079a088453b81ff1f49311e2198191097200c40c6808e9863295c5bb873f0ebe008424f87290b662d3a5fec7c512d929761fd8a7694af295c5c087bf16ed295e3e487c1174923b65b787c9171122be3de8b1e81db23b40e28bb10066007c0768c4116361e5c1f083e314ae22bc10c4a57838a310458d8bb10f2e0f8c53183e1156a10cc7978c47161d26ce019801f0cca19bc86540ed988203b2475c433086a1df484e487f88aa159c5af4315976230c217dc07f1d8d03b64768bb10066007c07682fb0f2e0f841f1887f115e2ec43cb83e3005610cc01384b111d60fec53b87c90f7e29bc53f90d92132037418a893c91d72ec43cb83e3005612a400f80bf035623ac53b87c90f7e29bc53f8513167e181c17a87290bb64c0c338858891d710cc4d98287204921fe17d88ed17621e5c1f1803307c20e4c076802b0866007c10c8f2f074a21fc019801f043228b46238a4490ff10cc47543a594ee297451283650f7e1c445f98a7f0626426442d8a591daa4cf217dc0ed11da0bec1d2820d17150e960158ba10f7e2ea45d88433204a29ec1d288410a4609845fe828b04e241c457b81a914b5210620986c905c10e960fa802b17421efc5d48365038a10e4019801f086e294410e82190e5e2ca432d8af714560fcc1d28229048e210420cc87f08310bee5d88433204a12a400f82fb14f60fec05f8a5705ea29447f98b45887210cc0fc81fb15aa2e34397864094af0a1c824471b88660b745b48b4487bb009c25880d7220e1b2478e42fb976225b405a82fa841b0bbc4b640ed91da03b438d820d14ae0f748d44a57841a19bc56a8bb1124a2e3452881fd136710cc7f94925887210cc4d9420d8cca00cc00f820d0cde087a106c1f507ba083429a92f314a2042c4d583610cda197c4158b9902ae295c920471b8066007c38d86650cde087238dc0ed14f623b45d884390866249438d89b38e421902492c433235214ac0d583fa8e3703b45c68a7b188e2b52076c8ed176210cc019801f086e1e5c38f878d0eca0f841f180ed0cd60884492871b15922dbc539866f0afe0fec52289a1035607e42a28fa502262d1a38dc3e107c600cc00f871f0cd60884219871b0cde28b4475cbf31fe51c6e1f083e30066007c38f866b04420e4c1ac871b1366311c52f866f144a2fcc189867d10aa1a6c12788eb23e643f49304c47886607fc7f949b388664092335c439086619043359394924b1c7c5d8878d0ebe23b43cb83e115b20f8c53f80330e8a00ac219801f0f962494812866f117e48fc52a912703f206a49308fda81db1c7c5d8878d00661e5c1f183e10ebe00ac2548433003e17e43e0887114fe4094337923f14aa449c0fc80bf209203b404248ed838a2ec401589cd136627a447687c70f8227b44f88c438e3e2cfa476cbb1005610cc4768c2b13d923b647689c5136627a44ee857f0062007c2b8812f0a6a14ac254930b176210cc01983df137a2ff4610c261247d23b64ee89b313d207145d884bb095210cc00f8437096200c41868c2112ea04b462089ed0f2e1c7c2a2878d13aa294c3b2811307ca3ef47c482810b2e16f4462867d11d931065d8802b186310cc615c77d204930864d9857f13d126ce0e289cd176200ac1b287c50f921efc4f689dd13e22cfc86c87291366275449785130c0e170c2ed87db13b1305e5bd85b316a52fe639185288e6715c409745f388660b521fdd127182d098e254801f017a0bac06141c5976200ac2548433003e40942f98263105e0bdc2128393038a030c1ed83c107a60fec1ba877d14a229ec56a9061174118de5378a4115322b142f48b7a87f70bdc010802b097612e4258868d1d92109c5fd8771069a101c289849f0dc2181c8cc90f50e650716131882f05ee10942f98021176200ac25d84b9003e009c258931b07a20efc1ec82a1005e2fec3b885130dc2)) (q (ReplayFast.packedGroup 6 0x4fc28b84550a9a15fc45b89a11daa4cfa191c7130d2a0c8c21e8358864728dc546832316610d665488a3b16960c8e1b0822703f6233a00cc0cf012601b4019801f004e00c42bd832313a2199400c843d0ae22752191c0cf012615ec01384b101ba0d64337832286b329941ac8950864715c4036832312aa10f43328960864715ec036851306460bbc1dbc6650ae20eb6539843d14d10c8e00f8027129e03e20e2ca15087a2822076cb310cc628da049c02b0f8a105c01384b113d22c6445780ed14320c8c0498af30ed61ec420790a10bb61ebc54480dd16c61b0409f8a2b0456071453b896906b3144c17780b501ed071620b88af081e1dac58c87c513620e441e381a915a20d641d6896903f2144c1f88aa6812703b401584170f8a0e6c0e28b1100560fec58c837f115e10e421a83b70d96104c1f38a7705ba01b401384b105a62a0406b8513016a171407d86a7012619ca1f3c02b115e2c6420b841300da12ec2548281108225a428982e705a6478c16885c520020cf435683e717a10ede58c841709620eda1fdcb19115e105c25886c9076f2a244b48513076e09c453b43b785de02d432341c585fe105c01587c5163222bc19180ed14320fdc1b18139038a20241d8c3b10d821b24515822b15110ec6112802b087210d432c8a2b045608a45448aa708260b82191c02b087210d439c873b14562d8c36086590bb60d243d941c580561f140768a1906c60e6c1fb841881db00ac45780ed163104a60ee8a1307b903b62f08bb70daa181a067c02b0f8e1f1420b801f006206441d880ed0216148c58c88af177a04a409689a7025e0c8c1b18af305fe0fcc0678a19082a2edc2ae85e120ee1b245b18a2b11e60fea067c1390e0a033c4374129832200ac3e38523163222bc5de810b07621f141db8a19038a0fdc0948ad106b2215c99d45238a4615e42bf858105aa2caa291c10b032200ac21c801f086e00c48c1812f0ae215d42b08bdd133a12dc5ad8b290cbe0d8c520873b02762b9c5b9822902b20bfc1f98b4c87f72a2409d822b16c10ede20a92ae85f7105486140ed81da0bec0158b190f8a04d42ae8ad10ae62d8c4d3813b076d0bee01587c5038b16dc5a740ed81da07145fc83b10056197c33786650efa1dec2db8abd169628ec5a383592676182c0fe88d910b50b560368b430cca0a8e21e8b6e838b064439e802b097612a425883050e4a14ac29a849f14a6071439e877d03323e2c33282a2838b12a40c883990a6a1cf4182852b00561df43d38ef481db03b40e284a903220e6425d84b10a6a1cf41828725093e294c04641c5832200ac3e2841700da2c644578bbd026a2d3c0888b11038a1cbc5c4843d0afa271a0e2c371032212a48e0832d2616023209ac433086e20fa076c02b0f8e03b45fc80b30afe2b1408a8b4281db1f1420b8b1915a2043c08a8b110ae62d3a059c0b3157a043c4cb406d805610cc5d8813505aa4094036877d175101b6036802b05aa0fec33280ed05f61eec1fc8ad5171a0d641d581c51356043c42b8b86838b01b4015813505aa07142bf838687f70b540e28bb1005610cc6158b1a870f2f7458f8b1b0f722c2a16ac06d0e3e0e1c17d80ed032207145d884bb095210cc25887970f1a294c3b283e505aa0a745fa8fae870f0bec03680ed0322007c01885f285f701b40768191038a2ec401584b9095210cc00f803105f61e3c0c6879707be030c16a8c0b063e0fec18d8a630f8229ba18dc01f006215fc39942fb863600ac09a82fb00da19bc57c865f0cda10cc00f8027086a2ea459c8b990f822dec2bf8567013a20ac7638b6686372ec4219802b026a0bec81284bb097201b439e83050e4a127c3b880ed07622f3c567838706350bee036873d060a1c9424f813501da06440e28bb1005612ec254843309622c7c58d87b916160c6c8128a530efe2b3a09ac06d01da06440e284b9087210dc01882fb026a2c6c29187251652063418d85b58b6a2c2a2f9ca710265148e0e282fb026a2c6c03680ed03222ec40158439086610dc9df83e916521c8c4c642fb80da2ec46214135976210cc29180ed0322007c09a803100da0bec2bc813308662b545a983ab022a3edc2d98b7b177a297217dcc4105f5148e812877d00550bee0768191026a007c018812d086626ac56a810f1f2504d603680ed03222ec401584b9087210cc00f8437004e00c421a87251652063418d866f0cbe19b43158135013a0b5409785610be626ac5b38b3914a20bec5cc413580da00c40768191097210dc21c87251652063418d802b0cbe19b431584a9176210cc00f80c3017a0e64177812f0a4615849df8135159518ae076806d176200ac2bc856d0be6305a291c4a901da064400f80c3053a01b41cc831f017a00ac01884b9086e10e43928b29031a0c6c32f8bb10c5615842ba81350be600c40c884b9031a2bdc2238a1c826b10540768191097200c421b843900da1c94594818d06360dcc182873d176200ac01980270cde197c368823d06aa04d429185f38f8e23ac5ad8b2b08aa2dca291c9ab16722944554822704910e66295930b0a690c6e03680ed032212a400f80310afe15c4097852b0a6a4c2c2f943158e562bc2137ca57158d01b60e2826f005601b418a8b1a85af15cc4c7426f81da0644254801f04de030c05e82ef171509be07681910056) (q (ReplayFast.packedGroup 6 0x109420c82ed05ee0bcc3978a77105e2f5410e8c6282bb0db4105802b0f6e2bcc4f48211084e0cfc20380291432269c09c815c84230bdc4b4420b86da100c1de842282bb1d541d3815d0b9a2d8c2db855d169d00b600c8b1b070e00b41e98523084900b6105802b06c21e6400c8b1b070e0db43468bfb005a143425c8027096200c430385650bee101c9928427077a0bdc8838d128417006458d8523067d00b62578b5300322c6c1c3836d00560d843cc802100da10e4219802d004e00c4572843d171a1cbc20c91dd042200a4213842306a61e1c1de820a842327b43978b5306da007c0168027006226ac09781112282084452583bd14a20274105882b1b5512be00c8b1b095e148e17b896c895f1e64010801916360e1c3989379083312ec25c834d0806047a1cdc40721e90e1e1b08ba100322c6c56a835f070e0dd43318b990cd22e349c38909170623bc16f8aa8870f29441c38b5306c22b5400c8b1b00561e645fd839b0ade29445c681fd17421c441af8673270e2da4488890b15523b54737846f062629ec4b6839325110e6e1c38b5306c22e8456a871106be0bf4015879917f6196c3338b9915ca08a439b85730aba1d2c4d58b67121204ec22a8b8317261e74327438786c22e8456a871106be006458d802b0f322fec036839b17321d2c4848b830832294411484af0cce2b941c38469105625b432783770d861acc55444af94a22e841af87110e96242c7378b8d0ce607f42be8c9f1355106601583610f3201b43348671171a10f4572439b80da196c1cd440f86920cf44a9439b971a10f43308b38870f0d845d0871117dd0d86336866506c22e343cc806d0972007c01384b1086a2ce421e8b53081e197c33785790ac22dec5cc8a51013a20ac5b385ed0b8e115476643618cca00841b0879900561ee41c38b6f0ae20e6c2bf8665159215ec5978571168e007c0138031086a268409881130cbe19bc5c2809d148a01fc43f8e8c870f19b401587b90f321cdc25c801f004e12c421a838707f6103c5a185790ac226743378b5b0bda197c520809d02762dcc03f836708aa08a49688db71d9a238c3cf8868881f00841b087990ae20e6c2bf8571157a103c0fe8418881f15c42b38b410cca103c20cc66f1475103e4cb8033003e009c21a823f00fe087c04e8eb108aa197c5a543fb965615c4591438780561ee4010836106f21e64036852d087a2cac32f866f166228dc1cd8ab9070e159c593438783fa0d6c114806d087a1c4c3aa8517070e211c123439b8e7a12ec25c801f006215fc392849f0ee2100c1de91dd025e14d21c3c60b0e6e238c37588ef05fa0bfc5468ab915be0b941de918086c31e6400c806d00560e1c2b88b0306b319942bd8b0f065710f457f401980da00ac20b80190f321eec1c388af0af615c4332820d9672033e5a9843d1719006600c8ba90056033c20b8ba106ca08345c6870d0656268c191432b80322ea401580cf1632105c5d08365041a2e3419589c70aca2d9c38687351e3a234450e8af707ee0bfc09f916900560b543388aa686572e84036802b087a2d4c9c38909122a2e0c88f83231e3a28744688af7065615745b3432b8e6a04fc9698225805610e421a82250cb228ac11584551512153c2e1932c86471abc36486c1151228ac126c22b041d0836106802b082e033c00c8ba90cb628ac58c8ba106ca199c3348aa705aa271c20986c921421ecc78e876b0b86176c50e8af716ce0fdc17f8455027e12ba106c02b082e033c00c8ba90cb628ac58c8ba106ca199c3348aa705aa271c0368a89064629ec195824d06b21abc1064359908e245441e8b830c961b943a5432b886a11b4234896d0a260bbc840432386ca10d4191824d267a11b423481f5168a1b6c36c908086470d9442389150e9610e421b870904e22ca457b420d8d4e0834370851312d90b56114822714562da454440cf8cca00645d4865f17322e340368439086e19bc3368a51167210f45a9872316522bdc114873907e60bfc2bc89ab06c601fc2b08b6702762d342d240938e460caa00cc02b087210d43e380cf0126006419189dd17ba1b2c850866516e61bbc3b58b6f0cde2b9c520839b06c208a43368b2b05aa15e44ce807f03be2b14195c37302560cac4d9832c86470064067809300da15c4332857b16d20f1c2b384130d92428478e87b30ea61dac2e1857f0cde0c8c0e283f707ea28ec5a5899716820d6457043f5887a29145c289a116be2bac1acc361045204ec22a82ff095d0c8e51b8b23165e264c5938adf16620d84114871502761cec28b82ff07e64a5200cc0cf012601b400c83590ae219bc191857b0cca0f1a191c06d0ace307c78e82fb0ea615fc2bd86650d5e0c8c51b8b23165e2c9c56f86c10e2a145c17f83f1993a2cc2191c6c107ce10f454e8a45170a26845af832315d50f9e5488a3b1696265c5a08ae106471ce403f813b06450f1e59e8b91087a2d5a1acc02b0f8e10d45ee8a9902962d6c3378a4106c2089c32f86650cda2dcc5b78b2b05aa11542bc92cf133a238c423933e8033033c049802b0f8e006454c8a110cde29040158bdd087210dc32f866d16e62cac39c82d50af21c8c4ce8b29027201fc573832385fe0fd200cc0cf012619bc06780930ae20064332857b00da197c1918b47153a28545978a45170a159c1b0822716be) (ReplayFast.packedGroup 6 0xb5e385836905ae089c1788ec9084a20541c9836d130e17a44bf802f12550bc617b881512550b5e38582d705ca260c550822910290b5e1b4870b1d9210941b6839305aa2a0c4c1874b20c2242c52c8e6f07ae02dc08789c085ab3b2419e840926cd00a612c811f012600b40158ba515ca2954385836900522b6416a8aad05ca1a342128377072626bc3a59061121629fc73783d7016e043c4f842d5805a0964015811f15ca29540148ad9174a0da43858093044e0b541bb82d7084e108c17683930bd229fa16bc3690e6a101c2018a2115f615a45b58531027e4b4c48a42d594aa089c16a4029805a047c5d2870b0042024c25d84b906da082c397868d0ee22ab424f822706a600a416a4259823e024c016806d005609645d283c715ca295438582a30d1a2ab4113857305ab20544d742d18ae626ba151cb91174a29541bb836d135e2b645e4807f03fa24443398ed516d2184c5564259823e024c15182d1003e009c049811f05460ddc04e806d05aa00bc28980fb17aa096216ac42507260a8c1b68969126e258463c894485a3024c1b6835705da0bdc172841f136224dc49e8941128a210c2f442a38d1a3b2417682f712d224dc4b0893d12821c2c4da411f812600b40368379023e15c4332857b078e3b2417b815e844b2fcc5228a2d03fe28920efca9d148a29cc0ef8ac882bf25844a8843d12a9048e1518b42823f024c016811f02462e040af85750b622d5a091c3791d920bdc3368950823f024c1bc866508ca048c08f8ec90bc608940b8411f8cca008439e8093005a01b425d84b9078e2b64391820b023d089611f8093095200cc00f8ec905da0bdc5ea821d017e1a9449e412388ca024c1bc868d0cca00b403681230a5a10f41e38a9d08123b242f1842305da29141c981df14e5048e232809306f21a34332802d00da048c2bc83c71522102476485e308460bb451d839314d2077e1ad85e88247024c1bc868d00421cf401681df0cde127c09189a9135e260c4bd83931d920d6c2f482ed12fd077e232866500421cf403684390dde1c8c1e3855116f1048e1ae809306f21a3433280210e7a00b4337849f0cbe26a41c981df02462e4454e8ec90bd20bb453941df94aa3b240b8c2f7126d048e1ae807f03be040e11382291541024e016801900da10e421b8b1f01262ad409186650cbe07e45878b13131e0d740b8843d16061c8c594866f15ba28cc1d08229020505c600c812302e22c2c57f85750b622c0a0b8c123003215c4581835900d9048e0158019162e1f0c585812305a904a60df80ac824700640158b170f862c2c0498ab506be1c5c17e802d163e170c2ed85e1160e280c09f812915ba0e84091898f02e2271c16888ff04490b4600c8b1706be22cc7378471044b15bc581417180322c5c17e835f02522b740b888b9122648520b8c019162e04fc39a802d163e153c22a8b131b961b041124129827e006458b8735005600b458f8439086e1dac59488d121421abc3608a89145610041158861066e238445c820f11fe2c3c3968b02824700640168b1f00562c5c3e18b0b0bb62c1c2f08a03027e170c0498ab506be15cc1998b02812700b400c8b1f005610e421b8093162e1c2c3e18b0b02460b4459481290bc205c2094c019005a2c7c0498b170e1600ac3e18b0b02462ef416b812914050b5e21b8439005a006458f82d11652024c58b870b00561f0c5858123037205c216aca1312990b4600c8093162e1c2c01587c31616048c4e687311319048e00c8b17005600b458f82d11606048c4e38565160e0b54377872f05f62c3c501813f0afa263c1b582f1066624242e18b8306461eb216acb17138e15945838735060a1cfc21c8437093e2ca43a98add05fe2fa43388661161e2a9c515860b06d218d465b412380320b440918b0285a310cc21b812b107d048e00c8b1700560c140168b1f0e7e01b421c8437087a2c3c3978669093e2ca45538add05aa14c44888ed505a2263c0918371065a07d495042d1805619a455382d500322c5c1b48735086601fc6e5824b140607d45da86cf2569024e00c82d700da1994336809305a22c3a16bc0190cda2bfc00c89cd00da1994587843d160615c42da42d186562c0a0fcc665161e01b42bc8b03087a160457f415580fe05520b8c01914062b743ac802b0f862c2c4e686fd070621bc2db8b0305ae0ff417f802d00322c7c01583b1076505762048972805b0064015879906c22fec01687b7162e057401587b7042205c42018ad10066007c0188425084e0efc1e0837506ee29dc4f48a4d0432269c09681f9021e3e320b8c02b0f6e2b443aa8737097200c457983ff0422109416883d713d206341c38a4d06ea198c574868d084e2e5455284070d6628640b88fe2870f0cfc1d0835b074e2a941138387084e101c54a438785fa0cec1bb89a7021e4cec42a8097070e2e4a1d3c35b07420bf42028b690d1a2e541bb8229134e043c99d8855049e2e4c1c18387827628642ee8b6285a300ac3db8af304220cfc56883a107fe1c5c17e87550e6e10dc21a8a77074e2a942028b690d1a2e5419e835706ea0ddc1c382d1149a269c42a86af0452247c3d28b930b8604ec2ad8b62874f00ac3db8a7704e22bca1c3c35706ea0c4c0fc8a4c82bb0d8400c802b005a1edc58b879900422fec019801f04162bcc0ae83d323ba)))) (q (q (ReplayFast.packedGroup 6 0xb443a5897f121639bc13441118662042c30b80930066007c18a8ad1134e1cac08889e905a20f84494832f06de087218ac3b500561efc18a802b076a1efc1de43158042024c4c38315135d0ef6049811112e224bc4a2875f0bb10cc60108093066225a420e83bd15e1107601583b50f7e25c220cc3df15e90cc64b48719076a024c3a5890b122639bc4c88269170e0e4c1d5833113b20b44535433181260cc457a897e87fb0c14395870687f30ea452f43dd8e7a349a1ebc7c90055043e087802a87a70fe41f98afa876710e421986a30c810d760958528821f043c1d9894d06ba25721d9c0930e3e0ecc4ae43c195b204ac5ab43bd8e5625121dac10f12990ece087894d01261f041d0cc3112e10d763e4896886b71b643cb42f3960e171c58f42ed803e00c45824211825a1512087c0930742043c254801f017a10941e183d9129224f410882ed084e1014138894085db0f641ea834106ea250c9ca8ce68423043c19c8343084d043e049802106ba1ca45788971076612c417982ed0042024c1ae872915e20844015801f074210e4019843700621ef44b4873d0cca15e42b0923f0e0e17c495b8225025a24ac1ad8945125e043c7d543b3842225721d8c71f15e1084610889550742024c21984370e52151460e83d50db61e5a1d0c09307421b6c96343a19332024a1b0c3db0972100c203939085cb0494172435d84222552172c7290a510b2e3948af0849727f43ed8ac084230e84049824b04221abc049875f0e7e10e421b80210d821c1c4b287270e3e1cac4b08969128a24149f79214849725c4296835d12ba01b41d08093087210cc1d3896906d20b9439386a30c82199c32d81f512a225941658229121224445c18ed5049611a403f864f12561acc1bb868d12810b96296835d12ba01b44b0815f05ca25041b088ef0cc225921b0c2e5128214b41d389690742258404988e3108e11bc8bb893c85cb14b41d3896907421c3c11f809305ca10142c390ed128a0d844958c9f20a2289a1d3c06d0cca15ec0af435d80da00ac3de89690cca19b40af435b86b60d721d0c52d126e19a4036867102bd0e1e2f69008870716a4431435b8b86171c1ad895886c324dc4a281fd12c10d762e5893286b710dc21a814f0ab50d661b58363162d0d5e2198435209a412c2339048803300640148b1a805b00a40168ba8866f17245b5433383ea2d12195c40908310c8e390866a862f00fc95343138e3a274a17dc35d08e10bc6216841c85bf039474d42d786d6257a16ac90d23a90b461f18af4859f18e47b842cb8e1e14c211bc2370851095602a93ca849b0b2c12a4219891626fa108c40916f900a63b980288417126c46a41df88ce19fa0cbc39311f105c601f927c82bb01044dc40b1832e02c208fc0431bc102de21690ea812725b4014c0930056047c01480b705ee057205bc0b7012600ac08f802917f6178c764836d084a0e4c1ab833d08124d9c0b88a4d14ee2a942f48ad082e31f0c31b415d8066007c013803112d21f0c4ad40b7812600ac08f802917f6102425c801f00620bb498d802f0e9e3b242128c2f105e0ddc1df812d012f06340464029805215f4049802d0066007c01880b7012e26bc0ae842503be29fc0b8840304160f042138ad913e204b41ba810f14aa08647b34171805a024c05b8097005214340ae81df037201b425c803115f6063c22389f1042210143468171067a1714167421194fe09c455641df884a06e498d83bf0d8e27c42238afa812f02dc0dc8029023e024c1088425012e4c6c01783bf0d8e2524223892e812f024c08f802904220b54212809703be2bcc53b82711549077e049811f0052084416a8ec906da178c1ab870b012610941c980290a1a1984333874b17aa077c484890b0dc22e0c73786af05a229241268a2885a32fcc4828313159908462f182ed05ee0b944b48937128224f4333870b1eea07ec4b040b78052143408f8093016e0b4420485e3177a477410882ed05ee25a449b893d128a0ed48304211977a109416a931b07820c5c10842d18052047c049802d174a28840ae8407084a109c1c9837506da295456c866708e607f45c8425983a6181a05bc0290a1a024c016806d003e00c405b8a21080e057419f8425084e076c2e2817106da05f44f8812d011905c604984270682109401084bb097212a421b931b07821dc44ed86ac82bb0bdc4b840b7812605c405b840902ba0cfc16a931b255a08464fb89f904e227fa0b8c09302ba02dc764842506da0fb401783dd129624ca05bc2f712661b5c78e409788121dac1c883c1177900a608f8093005a01b4010802906ea0bcc2f1866305be109c5d28b9d155a101c20184190e6a1c2c1158a2115f619a41e3873115b20d7c6e582d08053047c04982590052196c1088a4d149205c43858735086610dc764842505aa0d5c1bb836d072628a44bd8a2d04560bf43a589091216025c73789f5016e11c417d810b147608f637785448423084459a836912a20bdc0178ec9084a0b54532836d07262a342f48ab88423196c204873f004201b4019802704220ddc2b4868d1d9208f417b8355028625a4385857302060b5c88f888c85af452c23489591266241c4aa42118cb60b5c4d3836700fe084432d8b9504523b2421282d506da0e4c5528ad10e2e17a46908a7703ea00bc353882f0559) (ReplayFast.packedGroup 6 0x3e41dd8424812303b419b810f06621ca40898439086600cc00f84370a2a151408580210e0e1d9404889a702be19cc5268b6900fe0d9c55282270a4a2b4420c821d256d057e04982f700420dd4331868d13ce2c8437040918056042c04887bd133a2f244848b8302be0dd4331868d16e623bc54c415f9792244476a836b01260bdc3398a4116d201fc54c822708de1494537842507a22b12048c09305ee26bc57d836b17920bfc48489131322024452a82a300fe06d41894091935e024c17b802106ea198c5ce868d13ce2ab43708989128628842038a3880fb0cdc0878331022603b40af874106820d34339826b084e024c3a0867301221d0c03e8729086610dc2a2802b02160d620afc11302ca057c11cc26f0055057e0b28331021e1ca421c843700421c1c3b28113012612e4254801f096200c41b2856305ca0ddc2f6818d04720bdc346864702be10921b2c10f06621ca421b84330a8a0cc400f8027013a099495b826b00622664096416580fa0cdc08783310e5203b408984b9086610dc01384b10a8a15742b9810b02ca44dc135866300560d64213839b0c0d0d661b68365174a269c5b18b9506b204ec22a860b02b6204c5c1911f0c921e6c2a743658e1a0d943df874b16d60da44d7436d962e2c1c4c7813b06d626045e44337821e0cc40898b89066e00aa1b4c913027626440ad433797221ca404984b9086610dc01384b10f7e1ef45878b6f058e181c17b854502ca06d487a4315862a2e0419b8a20862b0c5450885c714190c562e585cd16b50c4e4d783131441062e834846720c9043e089802d00560c540108113078e043c0768093087210d43df87bd11ba048c17b8513081e0b1c3708659084a19cc136818b12850cc6089802c862b044c01680ed02260f1c08780930952007c18a88dd05ee00ac3de81230a2610941ed83d901861b3c3d143158f7e00aa189c36b13e509a6134846908ce3b4a134cecf08da429a0ffc439086e0ff20e2c021059506b60468396822b02449834113812600840e282f70052044c1b48ba1022a2b541b68ec8822b024c17b840921da00a40108369135610e421b8711242a242c737811516521cb45a989b107260bea08ac093005e00a453d88430bc641845284113838a00a404982f7081243b401780ed097612a408986ad14f626ac5d08b8d06d62f2421e870d12162d4c737811515aa177c0d64115812600bc0148a7b05ee1024254801f06da4c7c39884210186339c18f85288227024c0e282f7081243b4017802101da2bc416587090e56043c75f83a703fe10f418a811514e648541b58113073a25f20ffcabd168e29a40ff839d08e5071601080ed01260cc4289801921322bc4165836921b21c2439581c5021e23741b283f707520c4c55e8b47152209a453482ef0d521b8435786c1169608ac4b7426990ae09a2189c0ed07520d943958709012610f408a874b08e61a8448581f5062a39bc1898791072e042c168822505ea4c0a1d4c72b076a10f455e83a907560ec453443b5822a0ea41d58a7307630b441cb43a795c210f4575439793aa10f44f0433180420cc41b4801886630e5c0768021161e10f41988b02872f0084076802b16322bc4165872711da10f45a187c9169d0da63938af086630b2c00c432580420e5a076c021064a03b41988369072f0ec400c436981da0c9457f8b2b07ae2cd2198caff16562cf43e0802a864b03b4192833106d21024876802115e21ca438f858c86d30cc419280ed165600cc59e802100561ef459a873d0cde19941b483d515ea18221b4c4a90066007c10f842507b60f644a18a0714c90cc6192809305c60bac5468a651d7e09c456f432580522ce2088c727186103b60768a37064a2cd41b480930a2600ac0148b3902222cbc386874b12223b5419883970d521b8433986c1167a1efc57f83a187b24a221cbcb35146e2cbc532846f151a2da4339433181260b9c1778a8d1ae62992192ca370126144c01085f90872007c21b80270e7a15fc332856707f600a404e8b2f164e1c6459c85170e3e1c1c3b28adf058e2bfc19282e705de2a341388a64864b00a459c873d004210e421b871f0e0e1d9456f83250d52250c532839720010c960148b390e7a008421c84370e3e1c1c3b28adf05fe1d4c3328b2f0dc21abc32f83f0858f024c28984a9003e0bdc21280fb07b6057e1ec80c281db03b43378b3481db198c04982f50a2600840148b3902222cbc0768aff06ea109457484270dc20d344a140ed8e1a00a459c802b047e03b404982f500420d943df874b167a2424485909915e22e0c7378a8d0e5608ac55c820f04d21abc53286a90dc104460498513004212a439386a3076600ac5788b3d0f7e2bfc17b92c70f464c2c212410f82be2d3a049c10f058e04444aa802101261ca457883b5064a00aa163c571074d057e59a843d17110446296806d0222043c198857f058e057a198c111021e0cc42b383a1058e14b41da806d005625841e3843d0f7e2cd21d0c10f012610dc21a875f10f90b1e1da802b058e024c39383a086630444296810f074e162218ac993087a2682088c3b5021e15ec2b2857d02220d8c1b289a68223024c08883150e4e258218ac3b500560c543df866717110c56010809315e2199c5c841158e4e1cac56441118e320ed40498331022204540898975134e)) (q (ReplayFast.packedGroup 6 0xbd43669395076608947218e3f1c8245c405c8ddc8423048c025802b09724ebc018818d0eca07fc08784a9003e030c0498189019e1194019849f0e521c9c09982210422250c3d1860705ea15f40e98225016604dc775421189721aaa0ffc73d0e3e127a091c0930742008409181ff12860d041a6895283ff4a6c0494123812612a400f80c305ee1e8a088c86d15ba0fe4558404b82221e5c02582110e7e1d7c0ff80cf0ce2199c112802b272a19b41c981230c023fda091ca6f158a29048308b768097084439f875f03fe033c3388667044a00ac9ca80210596127c336879908ca1dcc25c80310bf243642b282390726048c1ed83cf031e181c2be85410b86092c0258b6d16ea2c5a125cfa928423f72025c505114a22ac44288c90f96012c239824a824717e401587990952007c01880c302662ef40918505115623243e6841714ea0f9211cc1110f2d0846088873f0ebe07fc0678465012600cc00f86710cc2199c33682ef043e0aac04982ef042200bc14083cd0ee61cfc3af81ff00420b2c1c9849f0e1208e412b8031003e04cc019821f0a66092212bcabd16062d1c2858a3a84933ed49f38fa084732d2c5668aef172a2c4c4f2835f07e6175a108c09307c64a720fcc3ab072a27220e2c71f0f19044636d80cf0ce2071406784b9096204442b5857d0d9e288c5dd85ee822304440fc873f0ebe07fc354822483f70f8c85941f980621cfc3af81ff003e04c45e680cf08ca1dcc015904d03163e820d6c499019d062e299914d0c0216e2091c7751e3503be091823911b9033e03e80930422033c049810301dd033e03e832500fa033c00f80270cde027403e866f0cbe07e401980ef05a2007c10e80ed00fa1c7c067873d012610e421b80210e0e1d940c588dd035a0f4c1db85670c0e170c1fa8b4714760f9c0fd82e706ad062e03e871f03f200cc07782d1003e087421a80ed0056024c25c84b10ae20d742b085ed044a4eec124936504d21b5c916818a849300cc00f821d0db60d5a0fcc66500f9033e03e80cf03f21aa4049802d00320bac4ab41f9819e01f425d84a903f21c7c39086ac83f307e4067807d06fa03bc07684bb095215fc2b682a1004212e4258843507b62bc42119325084a17b41b0831523b64eea067c07d01de092412b80cf03f3098c0fc40cf80fa15e4014873d01da10e421b80210a4e1c1c191871f019d098e192807c84af1cf40498439086e02d43d182eb0042006438f8706849301f42bc802901de03b404987010dde07e45788019019e255c29382eb064507e603e857f0af203bc33281ad805a00ac0768093078e048c3e088dd02070f6c94d40ef8042095c015807d04921c7c081873d01da024c25c8439003e10dc01380310e0e2bc43b2818d04c603bc0d683e50cde0bbc9b2809d0af215fc0fc40ef924a0c8c14b80ee835b01f438f80ed0952007c01883d90186076c09981ac84c709243cb825780fa092438f81030e7a03b421c8033003e10dc21a80210e0e250c12b87650cde1a8c354821f075e089480a846720ad095e01884b90e7a1c7c21c84370e0e1d940c6894301260de421286c304c64a2457189bd138209c44e4424980fa024c108c02d12c600620edc433003e10dc01885790421040e03e8093087210dc1b987250052040c01680191652255c3618af705d62172081c07d01da076c04982a326ca095c39e8305087210dc39287070ebe00ac049801f00621e5c1ea83df058e0c7c18d812f0ac219bc32f82e705ca2c1c519898f0276040c12442e5803e12a406182e50f821a9453f42e5803e12a406186a514dd0b1e00f8033184214aa12bc07d0af215fc12b42a3860a1cf40498943235219bc40c86db01f5095e03e873d060a10e421b87250e0e1d7c01580ed0f2e0f5433281f983f2048c11cc7c1078d076e03e873d060a10e421b87250e0e03b404984bb095212c40ed823904ae0a8c52989eb02ce15e40468665072d0a8e0ed80930472095c03e872506e6009c5a491970a6908e603e8239054614d43378027226d0a8e03e873d060a12ec254894305431994356423980fa1cf418282a1128608e2150c0270a6a353489b41db803e12a4061807d004e076c04e8d4d0a1e08e61e8801883b712a403e8167073104ae0d4817c82270d0c19540ef8b8a024c25487a301f24c2c1508265025501f603e8113005a1c9c0158093097612a401984b10d460ecc33480ef05b21e5c048816514a64c2c08781b505de4b9404641b58f46024a0b2c2d102570f849ca410f93e227a43df89cc81df01f4089802d0e4e1a8c33483b30056024c289826f01231e5c96683d5272901f60898093097210cc21b8031086a043c03e809101de039c015802d0e5215140b3851304de162c212833f07860f6c9d88aa2812301f408781130126144c219801f086e009c25886d90dbe00ac016826f0e520d6c966854507b6318417680f10d862d4203ec113012208e4089809100560084087843306621ca421b8545086a03b403e85730aba0cdc04984b9087200cc00f84b10c0e17dc0b286730e821c1c3b2812b05de1b5c36d821d0cb21e5c134834f0692303c31081db031602e47fa412b8126007c07d80f90b8a1aa47a18819025608941ab4165821610d4331835908da11a4815409180fa0cc4163807d0662043c04882e502bf024c00f82f701f6) (q (ReplayFast.packedGroup 6 0x4c4801413585020462098c13101dd04ce40f80ac82634e9c6ed88a51146229c39c8885111e1f7c8068e05041645ba097d10f1fdd04b6269846b274e4bac9bf92491bb6228c45387190a66182c44787df0c4606f418b88db02760d9c40e412383462c5208ec77d0c02283c28141118cfa07a44bb883310961a745558204802b018c26c803d25da30542808f2b0482090c45288a312ee212c86980c70272100440281e9050e19f433d869b0d321d64389861b11fa10bc00a85211fb103be08880ef1fea40c480280ed1eb604748ac8f06823b401481880ed1eb6018c0778ff5023a11b480f8119228640bc1438ff4823b401481880ed0e923d6a08cc2bd048a3a12089c53f1f0d03be077901f007e11b480281f51c36385c0889031226203b40878f5a82231b5c802410f80c6136445188a721a61f7c06480c724da463c15c82b502722652077d00526aa03ba081c50101eb22944bb87a081df3c1c07a8f5b020603bc8188875021d040e78380f51eb63e5407790310206043e440902e820703d47ad84d922ce1194502851881eb03b481880ef8da640bc1468a170fea2614890877d206503b627c80b901da03d407080ef203e08b49b984cd053e0a747fa902f20263a3c0f4919311ca23a4881883520aa1e541c08f95262602b2077c0ed01ea13e405c803f08da03bc14c829f1fea44b481740ef81c203bc27c80b90db640bc71e91cf0c2e3fd40f68261094e2a5c88340ed8d5e13e40768103182503b614084f90172135c11680e1203e11b434180ec820702a407a86af09f2304c05c828d0db640ba07ac6af09f2304c05c8a1715ae2294252903281df0b7427c80b90d060b2406781610566443480f846d01da03bc7fa910f205e4f8481940efa21a407c23691ab225a21348178887215e01540eb40ed885603bc7fa8287050640bc80984cf1c5603b496440ef885643c4887902f0516404c9ec80ed83523e5485480ac819f03946618ea681670064083805d0069027618083030f9d0256398836f0659024e0df84e303324352045c67d03d2213c44588830fae218c04587ce812300fc222407da0f617147b5406d8032041c02a91b703121a140f18a3d028605348c183290259012e3dd87bf1845000e08e8003023100ce00c8a85245e0e22018c947015900be03a916109e20acc11a8462805b0f145864027826615dc096401f8522400200cc06d003e009c00c402b89a63ab4449845880534c5445140278052007c0158ba1003e009c391811306f2254c049402b803e009c3a2807d0ce215dc52889ab0cce2e3416d891112263b544c88661173208a401581350abe042c16b8b668057007c5288b8d15aa07f49ea4027804e007c049802f05ee00a401586650cda0832015c029003e024c25d84a900fa2e8433886610cce1ab45ac86c914a22d4c5548a7b06663b12013c02d003f00c400f849300f9007e01386650cde024c17b8031092603b438f80330952007c1ad92cd01220f6c1ea80c303b6339c1d640278e3e00cc59f802b009602cc0198031012612a400f80270a22144c337866501da025429685790ac22fe404e810b019e2c7c5c889af14aa055443883c108320c7c0618a7f0dbe339a067c4b9096217b439b80cf15ce2c2c5ad899d14820bfc1ff807f06c604ec0ad88131726089c1148a9916d22dca067c4350f8228cc4c78b0705e601fc766865f08aa2c4a04ac0ef01d9012e3cb80338db200c6067804b00620254019802a81670c1c3b281fe812b02540818092812b02540678031009600ac137849902bd025633680ce806719b41374031812a033c01983df0ade15f400f8031016624a4168812e81670254067857b0066143c0258093097612c419e833b0cce0bbc35486610b8a27bc5ac4033819e012c04a80b3006215f400f856f025e266c25480c30e5612e4019857b0cce00ac0878671043a0cbc1e480968167033c04a86070b860f843cb85f909321b6c21a90071d3222ec8024095819e15f402580930972007c2588031012a06b42bd856f0aca04c40fd802b0c0e17dc0c080b307260f6c08880210ce219843338165044a380c4a1936505ce03d45688af3174a2a945268b8916c62e5417e871d0eb61acc28b8c9c81eb11cc55a87bf15b102ce04981b10f2e074c36d80f8812b033c2be804b0246025405987650ade27544e289cd12ea1c740fc82fb1cde242c2bd89e9021e49c2059c0cf0062007c096856f016602543b286ef02463e3c04982ef05ea0f949ca83b301e9025601080950246012c06784650ee6024c019801f03fe00ac087857d0ade307433886670166087c0c582810d520bbc124418b87ca03d2088cb57169e1efc58140f58066007c10f8111044a3e8a04ac02b060e07fc10881230096033c2328773012612a400f8027096200c4087809505de0b9c17a80c3272a0e441a6840d093e03743948727026e04cc11286e303163baa04ac04b060e048c10880cf097212a400f84b10dd20884061809508160e3407a89431416181a07ac4a9003e030c0da4095860e07fc0498027096203741c8838f01ea0d341c98095093e250c9ca872719ce0e945314221a2461aa41104211897200c40c68211079a4642110c6e10cc2279a108c4a9003e030c25c8031012606240dc85f90422088412c80f684431bb43a0804b012612ec258843505ce) (ReplayFast.packedGroup 6 0x20e440690a3058a3e3a007c4cd20021e1433b8491143e29b49558fef0c2e14b400f8a350d2e239447490a323b220d47c785ab001d060e800809d09f203e40a1802b20164014801817b81ea4e9a023d0052006119c04e8f5500ce4514806402ba29e0064267809d1eaa401403384f92006119c0238687214a022480491711d5a00ac27f81b91146190c8a690d31f1e2e6c9e39231056626c43da4047a01a011c252900e808f4034802809d23d23d52007c795001e011a0bcc5330b750586913890082b312948144143813a13e407c80ad0286453c802842d201640042698dba828702b404e90051eaa400480185970336119c807813b8f0218044739282826306fc40740dfa17a05ea04ec081013a13e436b80ce813b027408f9243056645440dc84f723e201a409880df1e6a0644266910d0502036402c813b156e4dbc98781a9015a165c0a181591f2a3fd48638aed1c9d056621684d302f1050e1018e2f249904ee04e811f01be04c4886813b028604fa09dc13101be3cd40d88131099a428c08f4131823e013406f84f902764dbc098413b813a047c27c90031a62469c267813a828700648a884cf21f2060c947413ba6a21b3c155409d81be04ec04e811f028640120aac0111b75050e2168f35032244348068143015a3a4c0d49009171e40020a1c281099a28c4982413f943e0aaa09dc4f9013a1a4c098c5c52005027608f809d025f453c805412da29e410a08fc0811d31027606f8081200a3a6404e80a188ce400a04ec42d09f20274805900301420224804941f1d590276034804d2086027481384cf26de4a3c80d819109322bf404c8f9d02a60c3c85840df8102037c74c41118c2e03be9e987ee8143133c80684f501424dbc05f80bd20020a040c880ed1c4e02b2076c6830b2e0e0442882f08143005c02a92df25e24faa04ecffd221e410a045c12f2015020609886d70101020e14982911e05020604080a1025a03bc235808301160274235811f226237046de813e813b00f4269846b02c23c3a045cf63023e3b72041c143010304c436b80a1025a00f409880ef00ca134c235842d01060a1c04591cf2262169c70892eb1bb6229445188a70e26186c12082430e72223c3ef81bd010204ec0768f2b016e0274160851d0ead03b6269842d02b23d62045c46b1c6238d400a8f6281070284096803d026203bc03284d308d610b407680e11c62022c81384cd045a3cd414e901b0106240481f91a105aa06c2041c287007a0194269846b085a229445188a71fb2044444787df0b26165430f9371193a020a045c28706a2022c80d80ad053a06a487d40a1814204b407781551e1a00f40da84d308d6500c49641b583ea1a92042c0852051043601e88a51146229c44287df0886110404181f7021906b61398f5e83170a0c08c413f807a134c235842d114a228c869888f173647dc9b881bd25d60afc35882c1027e090c43391e70359053614187ee814303bc098812d007a4bac12186d70142228c869818b029906b6404859722b5062e27c914302b7410c05c91e51ec1053623584d30142228c44781bd00ca229c3ef80810276434c45288851bb61ce4975842d09f202740a680b923ca45bc1058f58829b0534813415992ee3f643d085971eae2434056412d825a1b5c098412d826204b4077846b0286056436d815b2262228c8698181007251620c0d1e51db9056e2358f0d1c5a38a47b08039021e09d482241599e1e38c471a8f630db626dc1469042828704c407784d308d613e40768c1300721b6c821828d277104b6096813101de050c9aa8ffb1c0237f4266806508d6028445288a312ee434c0ac8f531e5647dc0ad803b23423e320adcddb045611ac9758c1506ce205a0acc22d053a1e847f84143a28604b60968155204a05647828143246a03ba096c159025a050c07781810cfa134c235842d01424f24452815b117506067168e291e1a500c0ef412d82b2050c0778693025905660aa813102b203ba0adc8850a3e3f620acc46b09a60284451888f037a434c0ad829900ca10b427c826102b2409436b9027017219dc9f48f591e5647dc9e48863058204fc0e48593105a22d42a5415988d6134c05088a3111e06f445387df1bb6015c032842d007e4dfc924831725d6185c1b3813b0452087412381e7108a2644086815882b73fec7f984d3007e11ac0508ddb25d64dfc45288ab1146229c114861d110a232444787df254206f418b8fff02760d9c3be86010f9605343cd88ba82ab1b6c098c0ef09a611ac098815b02aa00f4780900b02c30a4c9dc41559e023fbc805803908d602848af8917114e0a0414a8191198a1f7c0aa415b826203bc0ad81612015059670580a3040613e48fd808882c305847048e05007a0194269846b25d6028400a82410486229445188a71096223c3ef81bd010204ec0f482870cfa0b0c72741619c12381401e806509a611ac2169131114a228c45392eb111e4fa43ef8241048606f4040813b109625dc14391ab20aa45bc3d082bb0eba4f3a0adc0ef0262056c9aa8fee82b7134c235815b007a400c805815f8c424dfa0adc4f9200617147aa803f1c123814235810f01410536894937e826303bc098814d08d63c0443b8da31f1d05564189000829b03bc0988f012006382470286932816077a0a1c039007e3c12098c6cf2286))))) (q (q (q (ReplayFast.packedGroup 6 0x3b72018c08109f2022c018804701de4092023c0310116011c04080a11d3a040c0728f59165a03947ac8ad7016e3fcc18c86791f2502de42591788143022c01886d3016d00c6045800301023a640508030821730341f74031a006461c7c7804f02ce502c75688a515ae221492390d703222984018408b80063c3436d80ec808f000c04080471e0a3a7481290112006022c081c6d3204d022e0728f5903460a248a391e4810b2b5c0ac4047808e000c04084f90116021436d80ef9d4a34c43f940b788ce020427c80cf026d021674c808508ce02da042c4f904ca021407b92f4816f461c7c7408b808e000c78680ed000602dc998808a81db000c78040b7816e02040018e6504be0a6ca3c40b78006020473284f9016e03dc98e40b78102000c732808580d23b62023c0b700063c148088047033a134c6e98084817f0a0c742408589f202149cb40b7808e000c05b93bd24c902de7818ee908ce0cd4299914d111243f435f8f10808f011c7788047010202dc05f80ed08ce058a076c46709a6020474d828f0aae24c205fce971fe203940d184df1ea502de00180471e063bfc00180811cca039476e80671e1a0a0c08c808b8da63c3a023c0030552047c7f78047014240041418b08808f000c08f8fef0102028427c80f705524004141804709f203dc034804f020e0aa41018167274a022c136819122f9022e00c8069009e0294083803502de03140858167274a126461a826d04b6055c0f988130df21bc44148b011692338495181390a5a22a40e3404780d202b457181b3070203b463b87e110f62dc4806402b8cfa0a0c077400f86a23ff2001c00f0306013401584d9008e4434140808b26e642bc14e80b71fea40bc8098155015a05ac0018f94816f022c36b80b680070c3c79a8191221a0a04266826b092229b404f92ab0c2e054c29687ef106e000a05bc02b00ce003c0c1804d011642bc023910d053a4dcc14084cd09b202dc05f87850cfa0554056816b037a3e747fe811114d902fe0a18ff0816f3fec09a90428117401400780471e6a4434266802b01160a9c715930f035208c2045c08b001e011c886813f0305022e0e4804781161b5c023408b801e060c0268047215e00ac26c808b203e40bc818842b016e0a7419381411f2a06440d48533009202b492493e902021194405826b09ce045a05bc42b001e060c02690af205e387401584d90406404c3c280b70206119413588b1224a425c7ca81a1171e40b42cf81d5031e100c20582f921d20a647fa40b7a02610ac0078183009a42bc817802b09b236ec056408b809a42bc045829d064e050405f81a9094e12ac05685970262409c05b8159914a0562098c0ad085a119c098817d013a40fc0ad8f9c82fb119c7cd903d02b714ec8a6408b809a42bc0459011204a06f4813408b809a42bc233808b02b6059480d83511ffa43c414c84990ff1056e23384f92032410c0ad8683057a1fec4258885134a45347fd8f9b05321bd2045c467009a42bc21684d9015a022c04e817b9b76406a04ecf912261022e05684672032064c4588f9a808f401404580470056060c0be9002811740140459003200205ec805408ba00a1b3c0158067001e060c02684cf017e1a4c0458135201900ae0c1804d001e02747ad842d09a600ac266910d050206d49b990af053a3d4c7b08f5703d236ec33e8a310f0a02b434e816b11d23d1441a87948393453c0c1402b813a3d6c0c1800f036a072414e8327028206a401580ac83933d64233804d215e3d8426981031ead06d604e8f548307003c04e80811cf23a7c0da8ea7030601648868e99215e0a7475281d71d35060e73c81b51d4e136474e84671d32060c193849d1d11060e73c81830da63a920dac1b51d3a016474c81db215e072475241b589b2119c74c81db03063a94857803700aa3a242999248801f020400780e91d3e027473c81b503b7076c0efc6d71d4d041693c81051075076e0ef8ea502ca22840ed84671d2e3a243408e9c83bf3c4c74481db0da63a9a0edd1e50ff622148b78597015a24349708e9c836b003c07480811d3e027473c8e9b036a3a940c18e9d03923a9c0ebc7851b66028c101828b0cfa075c23288530c2e47ec34e8ea3269623920ebc4d90205072674d81bda3ca25e43d041839d3636b46d88182836b1b6c007418388ce059433e828b00ce134c21693a71e56229445182b512ee3f6444786990d36497494286190c3a083c3bc8ee282cb479491391308287046480d400f813a13e407c80a30406003c8028e0b1eaa10b403381830286402c0be900302ca19f42cc91fb201105960be90030286402c05681a912d60a0433e84d3099a059453685030c2e4b120bec143201605f4056867d08ce134c21693a7279222944519009110a434c2cf914d23ee471c7c7417d88ce050c80584d3085a165c7ec88a52832403a0a1ce0b009a028c1018f1302fa3e3c0d4900f015a180478b9009036a050c80141b588ce50820c1c09d1eaa401480681832016011c50f88a11fdd060e2698f13229e3e3c80185330092119c92440b7a04a02dc8134143891e13ca015cf591e8a3d942339444803f14cc21588bf110a219c2df8dd90cea481a007c09d09f203e40a19005200200ac805878503061334007900d0922287c536816525563fbc30b852d003e4d8c2e088c51182) (ReplayFast.packedGroup 6 0x3fcc0019011241601d43c2819125e204fc811428f81c219dc14e8e330352482c7f99023050e24ec0ac4119850e0462142cf5900c60af4795927b08ca200486988f71146486496d864300064bfc8114271a20a000a0aac28b02a9054689985550b3e008c2fb88d1031d021678280851d3904760218d2f25d102160a8811d010a285c1428ff2848b1ddc9978431085e21ca08ec2451fe64094149811d164905460a882711e0909f633b89ce84e33a741399011034609c2139c6d7204d05460a88f051d3a0c7c14b803904e60c6495290250c2e0a3490d42738072409c3679025051a047459d41519e0a05448128e9d1f260a34735811d95ae229408e902882a309140a88e9d04e302145cf426f8ede040a122c6cf204d04861228ba2806b048401a426589ae3db20f5c4d503d509362ff824c84c71bb437d854507b909661d18bc884af136426a8ee4849b0854281424b89b243520f5c4d903d5091e1238f5484934b2c3f48b24848f02bc96b4239a1ba01bc23c8238848b1a149bd926a848718847fe42398472195c2b18b97094e1172120d293284a299a11ec67702b1048e0d190ff024508e69a084a700a611e471b844e846701341194235a04611b4751423188ee50ba116c03f08da4dfa115c6c3080a2aba114d3350f5a1da408142159156228c47b889f0429070e27880750f3613542ff88a30386174c44f82b30c86299c2ea8462844f4c5445e41c389e201d42ff84e10f3622ac45185d311ee227c3218b5508c6128c0e1422588da24c2059c42b016508163c082048443164427281e90d060af41418f76843f483c58e40b38d060562053c0a70165085627086ba8423135c35c420f80a21fe2106c42b2151082e2ce84c0822f029c08b420583461fda101c003205507f63038c09021304240fe41ff807e01240228e6283fb4edc81d41499566518c0a487c9184907ee5e28bbf0f8e2ee20fccbe7178907de8ca91f506a905fe5dc8bc30f7e2f1a025d381009605fc60041f3882a00ca0f7c1ef08c2085466c41e580ea07946df41ed8aaa17da0f2c55f08c5072629681c883c71e2c383403d837e00f20edc1a11d11075e02a81a51e85072e0d0924e839311d495541c7882a3c8a0e1c5470b9d07060d08a3e837f06fc2fd91fc821b1804086928c807b11b4215803d00c617ec48091fd114a229c08681c1038622143ef9257088649b42978243048207dc3e841bd8396035a0dac465120106768b18900833347240014193a396118a0c1cdd9118605e20c0c5fb0b222a3c96d417d8f2602b20bbc6ff047905d60538107006905ce05391d7020505ae267935080bf029c083802100be0a5c18f816b1d7218b491c416b827a3a049d141659f82441a0b1c59726710576023900e82b718cc54b40fd8d1603f20acd25f2735055e33e83832241050e2ff8a868283114c001413f8b2217ec47392da826b1e5c5e24105853a06ac4b540fd8b3a040a077c4f51fd903b630b830d2549033e0d58261020902863eb910311562394898919308ca4802040c0e9053a06a40a0404181d222c2018c90d035203e479a402d852212fa001c02d019e028480f802d01023a7c0018f07006203947ad84d901de3e54020819f01d903be040802d1d3e00c413580031e0e03947ad84d914f2059c9d2863900463fd44eb8043032203b609c9032814300b40018f07205e0a34001802d1e0e02040508e9e819f1b6c01840a1806203947ad8045140a2a1a018d005005b00b436b80ed005a020427c80cf006204d4050863914f203bc44090471f3a19f4146815c81df3d8c7b2828d008d028609a8031014203b48a7802d010213e406780ef00ce134c2168bc1027e010c59287f50fda07a433e87d721a61f3c13e886323ee03f40ba837f0b1e06e40c780ac827f22047fe40ef9ec603bc7a9413580620284076914f09a604d431c8a79208a2fc47cd4135806202848a7802d010213e40678f6100ce410c09a80ec827318049cb41359ff62f0408c40ed80063c3c016808109f2033c0c08f1121a6228c25240a1805a020427c80cf0006399473c8ea70142220475240a18db600b609a8f5501da020474c8031229e402c1018e0b014213e400180f7005a3fbc021829328162a1a09ac0811d3201a401880530406028427b8e0b01da04d42a182650c7209345218ed90a5a29b472d85630ae63e3c5f684ab16e210541c34135826a03b42698fef164a2b5c452940b0a0504d605080a501da00c404082031d32382c8058053091e13cc22591a5201202de2968bed1f1d028607680b701423d54098c8812019006600c81e4825f0064860411f8032104208bc0192411044600c8762820700642614035803200d205bc0a1201a02040768e9900d203bc7f7867709a63b647c7804125ba19e414680b681df19dc0218293164a277c3f68ad72276476205bc9df02ee1fb2050c031010204bc74c408b833202b2016c4910c721944132808b26ea29b496c8bcb233a12ac2568b0d005a0dc41ef806b222e1ea43b8408b8922436a043cf11008f515c04384a48063134c0408031008e028470a8e9d01ca3d640458e15114a134c05b408b851a2b5c0458e6b1f2502de4d68502814300c40239003051a1a4c27c85c523763d52045c173104a02b2023c003006213e43ee80811cca3c0436b8f051e1e13e43498d3102ca)) (q (ReplayFast.packedGroup 6 0x4032016d175005700b47aa806309de13e47108e0b0c1e1954093854700564414804402b89b217ec2c8802b262100b6780802d1eaa04c4805402d9eaa3c040168c07002e240c26582cf211a4564827402da34602dc9a1402ba1a6227c06485cf05664fb2009c4d904c9001e003800280171e0c1224007801602140098035010a002c00382670025001e042800b000e004c753934f0db639941748e951db600aa003c4f91c4202140058013000e4d3c0098ea71db600b426b8e6525ba3a22018c19f1d1100b603a8e4b00be029c8e592e6800f3a9c0038031269e00b2018ce9b1cca4e24744402d9d4a3b6c00381b7066a13c47258453099611d49498553010611242b085630aba33346168cb304b2332a003d34f010e3a6c7328ea3034646c40038b8e8027077c00984f9005a0a74018896b0322010c73c855709ae140c45190d3120601848ff40439d2a3b6c26b8503114a22fc0e485ba805b004c26b9175005a155c7528e9b0a06229445f8134805b004c8ba80430aae00b473c40c783b63a6a016c4cd005a406423a890325fe214c030860d018d00b626b8503114a25dc752802d26aa3a5a09ac1630159010e26b922b08ee4aac2968edb0a06229445f8e891d3606840c085c10f0a3b5a009ce650026055c09a86db02e6155c02141358aae05cc36d813509ae06c496e8a931d1504d62cf84ed174606e409a813900bd04d626b85031146434c37381b08087135c09a8503000e010c451821b1d69055e0098edb0db6055c76d8ea30b223a240cf802b80563a920abc6db0d02055a0dac1291cf1055e0ab81b19d0e092473d415789ae220475a813f8d060c7209ac2e9272d02f696d88a3001b434c15e800d2385004e00986db1d4a09f474d401380260cd427c80f3036e39a436d8e730f0a04d2009ce650026021e8d18ea480bb135c0aa402b89ae49140039396802709f44408e7e801702140158003001600d4042802b0016000c02e80bd08ea4a4c2a38dbf269e114c04381b900263aec78592cb0e9a04fa05ed34f0db63c3405e85fb207902f636d80bc82331db413740bd89ae4b747cd405d8a7e11d46df805d0cb6113a043c64314ce0acc90c88f71156129496d90408107132c31d80bc8017000c0058083010e13341678f53050e011c7b240119eae02b40088f52810f45d47b040838016016426680a30006135c27c8e2100c6020c23b82cf255614b4043829d12d606440c0811909da155422d8f27223a12f43b087670eda082c2fb85f9037242fc965411980c604647fc408788ee4aac29688530c4e185c26682cf0106018c02c80a31386021c2768555018e116c0d8911d1e4e030c2ce876705021fac2f640c78d26135c35784ed0aaa023c2cf8eed03721a443b380c70bda434c2fc841a810f055c51a828112d6021c0c8818082af13e42fd8c7503163fe2043d0171ff20a440239040810713e4041829d006204144b5819108ee4aac296917500b213347178f9b015a447491182bd0b2e1fec8c288bf104240f42dd90c70b3a06d2041c063099a45d4167901903163fea005c00b010600e4043815723623d5a0abc00b0106021c7c08b9f15ae229425286db1f05021e001800b0106114c00980030016020c99083352346442a041c4f901e643bc78186930f0a020c31c879714f2055a041ceff0106021a0abc335036e2f12005c003001608d476e80630232055c77f817382e6240a11ac453002506d62fc9438801743bc36d8f610db600e426b868324460af48ac87fb00162b5c5cf817d11ae38bc02f8ffa82af135c91190d311463aec28140138cee135c01c828d1676277c02387f50fda2b5c3c18777130a23dc3eb88a528664e1428192db02ae004c218842f04f24e0c43c8899056e248c47093270c9a1ad20b9c63904c20a5c54b40bd8d1205ca015c085005606d400180bd1e1e00d623b8034817b02f49a7903f0bf61644091901b046a3ff42a186810a5a498c7ce4235964a1fd45f5819c817b08d423a80350db63d0201acdbf00ea02942668059100e038495580bd239600d44904235a0864d3c8d1903f1f3a4d145f641b5810a00ac1338002833b17ec26a87ed15ae227c45281b50481054626a85fb0b22067209fc4d50bf61742015c02b010904e623a845a82470a54091402b80561b5c36d9042805700aca3386d71e1e00e4001847502723e7429f91ad1ffa0a4ca299046827300e426c819f0272411a047c4ed02a100ae01584cd28ce000c11a8003032a04042fa86d7207e11d4429865b25fd00ae015800300b21b5c6039042805702b4047813f000600ac2668235a39a1b5c7ce402b80061e1423a88530c2e1b5c0158ffc827f4404001408f921a1b5c80d4085810a3a72008c5970d061f8c14187d700222192042c27309ae021409f823501c202b40479011050a0554812408f81c2000c49081b90d0602b426b8327011e343c451828f2526119413a9028851f13c403a85590aaa06f2142c29f099e42bc0608055036108d611a8272827f04fc11a80e109ae000c812807522c20a7c267910f0d064bc415980c11fe6408c0d481e90b224044141893b1eed08d67ac868324460af440090d311ee228c26b86b722624b6c3218465046a4bfc001413f89f20a1407080b9051e04fc15088a525b6000c8ef9022854325dc425802d27e2423a09fc28f01c2) (q (ReplayFast.packedGroup 6 0x135401a4085828251a49238ed7033a3b3a041ce6500063a8c0ce924680fb010c74d406da7f64c54472403d8336055427d8a2e806b39cc215935e8053089c0bc4015801e3a62009c1910c7d003e009800f000e13e400a936509f21714236843b007a022401a928d114a22148a6802900da3e3a014c4f90b8a00a47aa406d80aa028c0d29313017612ac036403d89f217140018f552016029c882900c802b13e43678013001e001c23680850112004494688a5110a453400a80f9221e01f401e808280fb001c0078013010a13e404480151e26247403e9000802b11b43678011251a2294442914d114600547d9931520190056236803f0d9e004494688a5110a110429688a70fbe228c267814100aa3c4c800807d03ae09540d28107153602dc98982a5071601849068b4902ea1bcc8e5814708c6005203ec6cf00224a3445288a30086021c03e8fe0810f22fc2cb92ef0b79021627c86cf0026003c003900d013a03e48878f55010e3fba014c029007e11b47f08df51bf20212014c063087600d423681bf1ca2394c014908a807b3ecc6f58de7007a3e82041cf6b12723d1a03ed3151fc500a680781bb2831004e0078f01001e004c00384f9011200fc236843b00521b3c2e28035044a38147048247201100a627c808900224a3480680292011004e00780071e0209c4702846d230e01f404e8013251a38247aa88a3114e018c50092a880fb11b48c3803f0006403470484d723be3d540b892470b66492201ac4f909b2135403e4015a10a4c54841401189ae1354846400f802a0044023800f002a004400384f91c42000c36d809d08da00d404e84f101c2028c02a808324160694087408381c213c403a8e4b0146015407a810d2755003e00a8011001e011e97c8002801f005400880e10146001c057800f053a0c9c02380570906482c25381a9024d011e01f846d008e06a405d80c1002e129c88382b3010640fc12192d68107050401f846d09ae46e4a2f92490c8614cc6948fa6801f001c00a8011015e038423684f9001e120c14c84a701aa000c81f85fb0105049e001810f80ea248414781bd08ba118c11b812e81ab00fc23684d7226208b445386170fbe45b488382b328be190c6948002801f001c23680d5001e406a086c4f100ea01540d28107071605d48e581e481eb01d42788921037a053c0c9812e81ab46e489880f51fe102be008809da3be000a023c46d008e000c8b08921056606e409988491f59011e215809d0159004636b8010806b3e6c49c903c80230054003803500223d8c0f5846d015e011c7bf88a5114622148a693151e95011e14f84cf007e11b427c8055123a22b40c88f7f114a228c44284430212185c02380d4815f11b4057846d2262228c33b842b23ce3d7a06ad3151ea102be9128f7c802300447b1404788564a3405788a4802300442368f4525aa3d92008c04709f23c4c48e8010815f22fc2cb9205242d004614f801104c218cc06a401189ae0042023c4d7015e011c14c8261007e05042369249045a14cc30b8a971e9102be0238f6104c20a6402a803f09ae0504236842b013a44c4924822d114e14b430b87df27ea45b412e8bd7015e167c91991b7039e075488c40afa2663d3a023c46d1ec246e47a94035802a001c2368063008e02bc81f8035120202b445288a7110a1f7c8a680b71f3902be00386db015d02de02a935a815f029c01f846d1c5238b4042903c808f001c00a8047015e410c03184d9016e11b421580031f3a0164823810d1ff902de003801509f2011c057904308da0154789891d115a064480d80ad0b2e04ec82340af800e005405b8261053200fc23680af0886185c06aca972266000a05bc007002a011c04386db1ff502be44388a72261011e05780b70532029c01f814108da098406a8443229a011c30b94491f7d035644388a72832411a023c261053200fc236842b0882110c067852d0c2e2a5c06a810f2466011c12a410fa2663fa206ac4d902f502de0538ffc815f136401f846d02bd029e26c803f08da10ac33b91312632492411687d9114a22ac2d6897711ee4feca1980ae810f018c0f840158dae0052042c901007a043a02fc6830b2e066c1c094071e41005602f8015000e1b6c821846d028240bc8ef92252079017e003846d026e017a041c4811ef5017e00a90ee80b30a6c130815b2265011e0dc81530fc900560018007002a011c100867d00ea11b421591330fa63cf2023c201085619dc8ef81591e150056003820108be00540238ee71bae37540fa803f08da043c2804047800e080422f803f002a11b427c913126fe2294453861712ee1f7c240804722da44cc07981fc808f19dc1408297008e433c34d4015800e0804236801502823ce48dc8f18802b001c00a8201007e11b47f38f1f0c424b5c4cf4015800e080422f846d00b237546eb8ee7002a3c7a02cc03f08da10ac8dc867722623b7c6e28dc726fe492445280af12ee4fe2017cdff019100b614a8ac280574a4c232945d005d001e0038e99000600ac00390028057001c015826708ee36fc016865b10a500b627c802c8087066c056402d81f608c2015c007005a13bc0158059099a028c27c8e2101f211dc30792ab08b615742b091051e2a44740448b6502221da406a900e806b0584940402d800e00ac27c80f9221a0a04016900b02ba) (ReplayFast.packedGroup 6 0x10ac7414139818a10fa057c61d0c3217042df80af0b2a164c44e41378daa1b5c0044135a7420c1c0c341338de6511a098c6dd01e104be44a851303dd003e274800e805f018c06a4005a016000627282bd1d820a340028001005d04b65d6851318a904a60aa80ac80f7094403d41278352031a091c62123f20a4485d4121834e0482006c4e50019043e171822a811f4414047410d82221e3207ac42b09ca19dc07a40f7857a078206ac4e501a903d644b91f881cb04a404e40d5857a43cc8e240cf8c2e002a001c0032765031e00190148183000c81c40bd8006387a05bc0031c4502ce0018f088163000c71240af8006180a053c003206d02860019088813b000c81a408980064082043c0031f2d02160018fb08107000c81d407d80063faa03cc0031d9501be001906280db000c840405f80063a82023c00320b90116001904c806f000c759403180063fda014c0031c8100560018f5c8013000c80340079b72063a001c009000e126427c802901ca00540018dbf23da4024044859125f63e3c331946c8013001c01480e5001100a60188044802b001c023802923b6005401b4047800e011c0728f00808f00a400a86db1dc1011600a8f5480130024801401580521b3c00a8031008a4024059900c808b136401486cf0012409c05e9022807b50ac6ec40318db600a600384f9007a34c40188045005204dc2328f610006136403791ed23c240f482182bd208a0934003402980520116018900a807b00248128031800e00c4023800300de011427c8d31007a47b48f081eb16762b5c45281ad0a05011e0048007008e0394801404780123d6401ec003006200f400391c900de01146f1828d008d00f600380030062472401e4047a80a050c823403d801222048134037800e000c1198f54806300a40188007000647240049003201a10ac11e4035a5de4002018c015201200a60188029000d00c600a800709f200c469882571e16000c76e91c9090a3c3c75d8f110a060af410a403180123c12015c0e924220a64107402981d2013423f8002802b001c8f680028013001c0cc8008801702fc9b0814c8013000c003914f00160024805400b800e00240968007229e002a008c13f1ff1002e008800701ca00540f58009000e03947b091b30015004600380310012453c786400b827e3fea004c011002a07ac27c80090112140c45288bf12ee00a407b900f000e11e4955852d001624fc84640298472001a005c00708f2214c30b941d201d00260038011002a00ac8d98e3103d6001c23c806f006a3d8c81f8e351ffa17ec2c88b2502461fb4004826b13f600a430b8b250fea1f5c4c287ed052619f40f483090cf62cdc34e82b9001500d600380311e1d00ae00391b3002a00ac003847900de09ac4fd80290c2e1a4c0038bc1146a0d2c9d285fb033e3e62018c47901d2214c32b92aa805700540088693000e00c401585fb1d763fe47af80a11d0900c614086a501d24432015c00700de11e451a8617005227ec17a90dc805301bc23c909e8023001c07280150022403400380e509f20224281900f0386402200ad1ed000d003e2cf8102800f001c00a86d7001e3a9c01580350cee003c21581590052119426b80031d460af497f92bb0c86018490c91d1019100a601a803100520054007913123722294442914d1d2e033c744402b8056003c73c402b828200a40188015053a003c0708327006a00ac0d48e3321e202ec0608017006e129c88382b3007a119476d92cb1156228c47b92190c8636fc98a8ecc807b135c00791b9249214cc745402b80620054070803500060a3c0154035801e00d475240318062000a01ac6db002900c6003800f002a00c436d842b1d463b6c2c886d7014d00c60148015001e001c27c8e21006a00f48828465257a4aec030804700ba07fc04781b91cca00c41258e78808f3994215804502fa1fb475380ad27d23a9201ec6cf006a119495e92bb00c200f40238e751cc2117c0478e77037242fc252404788ca4af4023405da57601e400b802309da116c47d81a7070a05a40fb40479cf201642ab8a931d2d00f6732804502fa2b5c45286cf007a3a9a01ad1df026e3992014c0150dae011c01a8015001e001c02e8e791d4e3a6c00184d9057a00a4752828b0f0a4fec03688e512ee3a8c869859f09da032c0dc82108053017473c8e9b1d4e0a7c0eb80c71d120124299805f1db63a8c2c8802880bf13640018ea72492119495d806100b2062c74b405d81c210ac753800300ea1a0c9788ea3262a497c45188cb02a1011e00a800f000e011c02e8e651cf250f402294531d51017674d82c91cca02c40d18082808f003c74d800f000e399475381a3248e2b5c452803d894a3aa201ac035001e01f400a8007085600f402386cf1cf23a6c0568ea509b25052023c007001e005401a803d085639e47538e9b015a13642cb82bd0d063cec02f403d81c20b7c14280471d4a3a9c02e80ac806b003c03e8015000e13e40d9803d013a02bc16484f90d9e3a5403e8035010e021201ec00f002a001c05b80af0d9e39947528e9b015a50f401e8136816f001c0078015015e02c63678e651d4a000c5ae9468815f39947538e9b016202b2053cea5248a3a9a04ec0f303ba2ebc0da8ea2810f11940a08edb25c63b0c0918e6c810b11949718268806b02147388ebb1d2a)))) (q (q (ReplayFast.packedGroup 6 0x9600284950002231c013861710a60094018c42b085a407a012c001000a246c015802509420a0433b91e711ca515c4c5402b82b60012013c001000a246c46381370002001495c819109420a040b08027085a40b434f9032804f001433b802723ce2394a0e898a804f0014012c6df2011000600080118dbe0012006c8bd11ca507442f893e800300047804005800202cc0048157002200340138059000a022426684fd00be018c015842d04060b3c012402b80560024008800d000a022427e805f0076018c0ab802700b202b40ca859709ca051a002c157004e016433b802b001a02b408081950b2e0024272842b009214cc1dc886301ea20444418031023600146ec402b8022021a013c011010e055c15e800d01ca000c27280ad218e208c41387ff004e0334031805e804f0034008800902ae476c27e80a702aa0222006c02701120044043800d018e055c246935510a6033c0184027801a031c008808702ae009c04e82270382020a013c011010e003406380bd016e01643c285c30a6606840ab828b004e00ac232914c801b0044004815701022434043808900be018c01b809d0b3e003201bc1570d060af42728036801b009c232914d110a0032008c0550022031c0d58009053a030c255832701d20414022815709ca0314053808900be19dc031803f00820af406487fb110a019c692812108ca009a020c0090022031c19380e900be018c0ab8045014e009606a8030802301140ab84e50726010402180a70cee0094018801102260222008c785024616bc008402582ae011402080a70cee010c083819100aa0024272829909a248444b584ab00be02249188063085606e459987fb0ffa200c44288670fbe04ec2d78a4f013a0244232861700490106022800902ae13940538785008204a2008c42b1ef20042020c1a5020e029c1c9828b0082017c03180d500620a64268813f1909011602a80090d263c4c14f91db115a031c0eb819100be018c0ab84e5015a01641c080e501bd00de0a180c88053291c0b1402789ca009c15e80290ff600dc8f680c923ca0184026806d01d20ac201bc0290b3e00363fd82bd09ca2afc006402b8cee222c444898521fa515c057869c80530af402c8677004e25dc42588851c9e01140148031010e02248a68dd90c2e009402f802b0011009602b80b11c4211a410192bb011e009403b81d50446087414c80088053393c2cf80c500aa48cc8db8107034a06e40ea81cf060e0dfc13f827b03ce0a0414581750176031c02e816900521f9c972807b01f100a6014804700de01ac0a08036808b19dc26688530c2e016c34e8785018e2434707804480b70a04145812712d5016602c80a68057020401540598012055c01391db00b2017a006c683057a13943fd88f101924794065806100f206e4276855508c61af400640598d060af42728027053e016c03180c90ff601640eb8067811202b4215921680b30af4272806301921fec442884b0d06016c0138087011210ac8a6921708ca11a405682032576016400b8031025602fc063405ba286009e00080b280230a44a1b4005853203b2000c0010db20012006c4ed03d9001600486db0003000480580010dbe029a000c001026e0044753800d02ae00147ce8eef02b100360138011001a055c23d92bb00ee008c97f85550c0a13a400280a9018a3e7436f80f10966197c29c85ed11a2160c2c58415024a344a013d00d0272057a008c027026e0304013811d00b6004412f8027000a51b4043405b80b6009c101405b80ce016c2728027000a021c0568167057a49ac06381a30512451c064405b8022097c013805b28da165c101916f1659016e0138005010d009e36f8011804e004402d813701420d14022405b800a016c04280278db2009a02dc05b026e4034800839f0021016e31e8027804e0a34805402782ba146c008c009000a3e3c7779002801b05ac000800d002205ec0b581732079003600680271dde00448124027802200140bc8f9a8023003400882531dde00147c6816b22b205ea008c01100b605ec0b9816a8023016c03e816b012600147cc800d02d6139405480c5034e009c0084093873e405a03ec17b007205ac8a9817c80b703cc056817b02d6139407b817b007205ac055800d000a02a4062819100fa024c01386db1f5d009e083805b063e49ac9d18027024215cc09884b2812705ec0b591591fe501f61449010801b01f4006817b0072018c04980ac80fb003403e80f382f600e40b591530f250036006809c8157454c055400d82f600e40b580f3018e068c00680aa81e705ac357800501520314041879b0bfa03cc0438607027a1eb460d417b80be3a640bc86dd1d4905e6000816a82e71394341817182862c720b5c137018205ac09b817102e61b640ac842b09c600e42c88703208505ce09b903e82e304dc0028f9d1dde03020b5c1371d4d058e088869082c31b7c806400d801a1fb20afc1372061056609b9026800b0564002815b8dbe0572002c15b000a1b640ac415d826e40320adc6df02b304dc06081590011047608e803082b305640448de30db6029a0acc159188a055c86f803082b3029c0008157826e03020aac42b077102e606080b904050546153816a829b0f2c22881ae828f040433e8fd904ed050e401813a8283018c234896723ed04fe25591908277) (ReplayFast.packedGroup 6 0xc60718028805f13ac014400d80ea00a2003c01d005200c400f802f000e038c7804007805200c400f802f000e131424486310daa196c6df80391e0e3c347878f11216a00347854039805200742628489000e1b54318861724aa17e4955852d1e6a0644805801d201a007433b8207008d00c62458052805f00740178039000e185c9a68fef21ce402a017c631000d00ae014801d153e2a0402b4027805200740154025805201cc1178a7c802f007419e881a800700cc01481f30006036a005c0330049001e36a86d900660074014848715a642541568ce70062010c28988df0a7a1314226801700363bbc839801f09d60434013805f0cbe001c0d78c7f190a2e9c6414007806600a400e9073090e3bbc262800b0086237c29b853d089a005c84a8021003e13ac003822900ba01844dd8417021e03740e890ed005e304469f807f187900be00e8d3b00fe00ba030c01d201d01766838c651a02340c684870d036e1f0c3a383931212093c02e40078052007400b801b03a603bc2cf823b000d0176019816f0452410468585cb23e6337c02e8cf880bf00a401986731b7e15842bc852b00be06bc190822900c601846808d051a16342467f84550b8e1ee4856406180fe0182031cd3d19f6350469f8d391a76171c8294061987230ec61f8c33187a30dc2e3906c80bf319463d807f1851009e00e802909d6144c29b8eef090e009c93480950cc619bc5408935096e36fc06e814f0296156c4dd81d30bca06bc0cb83ef203900c60148033003a41cc2438eef098a237c29e8ad3212a13ac0c88335006202540868935282d00c62438eef20e6010c289800b005200cc00e848711be3bbc2629095066a02340c880430a6e14f4226801700362b4c01084eb021a00c4339852b0ea20ab408540318052007401880dd03a20174156801d07d64de41f6405d806604640c286110e0d00c6014801d01a208ec01840438052007424388df098a113400b84eb14fa2b6c2b8804300af015c33940438052007424384c5089a005c53e8ad320e6010a02dc01d0559016600e8f0080af2a7c4f140538052014c03484c501ce086492a85730131015600e900280933e3c00ec6d7005200748ef8048803b00a436f86d70db60424303809d0b22020c05c80c1014e120494980ff09c21e6c33b85471aca2dfc00e40498dbe02e2023c5c113961a5a022c02900e2073406b4043a4d21b545404041a01600f61468f00807700a40719266806f46f40144033814a00a2018d317030d00be6288c2d025a316421283db0f6e315a015c34f00e2059200fc05f0dbe3a62008c7af03b2004200ed1730b9d005623491868003450c0004003882600ca000c00300021b6406340018db2133c3c4868b054e1ab430b86cf0002028c01584f501f9000e36c80028023104c06d400380061a1c33a8001018e007c00a80b90002054402f8f130182022401f8087040614cc26e806508d244441068547002202b200ac001003a005c00a936e80573c4c06080890856021c01e809c803f000403a9133003b1a1c0608109010619d425a8001013a1e6c2c888cd002b038400440038002133c36c80c7054e000c7258481252636fc2a986530cb61ab401081e2800700040a8805f1e260a9c36784cf01460054015801d0c2e18bc312800309ea040c2cd90b900421994383874306a60d040b685888007226c044803f000602b40438203013a0654691853300ca11a40c185c922210076044803f0d5a1dcc3c5801f0006080c234801c803f008436780c1011213d4081858f0b3600bc05680870406190c0ca84dd00ca11a422c801f112100ae044803f08ca199c35680210cc21dcc3c5802b0206163c00e859b005f022405680b1010e080c08087070a6618540f390b6803b0224084801c8057022427a81090006007695f8533010d005600081511e260a9c26780a3025606a400d801d259250d4070802b0b42005433386ad0c0e0084330878b0c2a1c1c1a9834117a2098a00ac5a1002a1ab430380210f162fdc00593a10c2a197c48c40158b4218bc31290b9002a1d0c1a9834117a21912015c10301a6062200ac5a1274204d485c8347067251944354001802a1b740004029802a1b7c00040278cba0452012c729021900362c891d9001900060008f54802b000400a40118b3e074c27a86cf014a17dc4688451031e03ec01184cf266e03f43d7400f88fa50ba005c353068205b428a40058b3a1d9c0814001804a00448058011000200ac0058e99005e3fba000c005269a003c36c80ad0b2e0004002928b00561394005900320163a6433e842b043d003e012800f000a4d34000928b00561394005900320163a6433e8170804b1b64002400f800a00042648e0f018a04dc94582d3092600ac00782a520164004804878509d242d415e811706b602d47c781a1192d003e00286d9000a00042648e0f018a04dc94582d30056028c00784b50052402c8008035057a0a2c68f400f801e4022005c1370002009401d8031000a4d340128005004e3bbc7cd8037000212847fd900b053a002c80c4027800200140209347004d010621d8030806f00dc015403ba086476c80640378002001424a861710a600c60028001118e00c4012891b01d61b7c01d9001006e443c805403b81d638648054037a01208847f74027804a000481291db2005)) (q (ReplayFast.packedGroup 5 0x2ffa027c04f184e1f1c60d404f8f761f0460c4041978e2ee43dd8bc4803f064404b4019809e010400f4005801200145f2805317b21f043df8bdf17c219bc2bf850d0031014e0028be5001200bc018800d06ee0de400c8be10f7a14345ef4005801200bc02980050005014e004802f0a0e014c5ec85e300620ddc00c4053801214245ef84c70f921f1c5f08c4317c500665d58bd317b601fc02a4005805e00143d580190d92179c0234051805e131c367800480930d041a68066807f0144029835480630244033400d81220032014c00900620044018802f006e015c024804d010a1b541708028803b18a48ce401380120074140803100260044024403d805e00dc01f8057009a00f401680428003000401f403381061b140194059808a01e41aa4057805e00dc01f8074805b00a42f5801f805a007a014c029003d015604f801e80a709b400f405184b6007a027c167003d013624b801e8093013400f4041809e007a01fc05d003d00f6028801e806f015c00f402b805601d201ac095036d00160028092805b015c04c402980ae026a009c031219100361ba80668003002436c8009002201cc0188059005200fc59d87ed00120004006892700da00a421591c3006e01ba008c001001a0024493800e800300b400480130002132471580290db200d43cb926f08d2017a002c0050021004e02c800100be02a402a8012805b0024018804100aa000402f8013805211a40398013007a1f52009c02900e6004c11f803d042d004e004802900e6124c30b8469121e014c032803f00c21df4009806f0c0a012492388590fda1fc4296888f0fbe0c5c0a992870b0a0c7c2a38089005a115a024c19100f6022a009c0290b2217f434782050fee14b400980888003000402440558db20022020c0090062016200acd65265a011a000c029002a017c2348000802b017c0048029002a016401d806e800300a401f859100be136c0208029229a220c299842b24a2072c0cf805900022cdc03940418bfa0182014c055000e002200ec01d008100460088028801f00740078028813b00740b2802880670c2c01440058066001204ac14d005100d600e8034812700cc114403d803a00f200cc033003102461888028811f00cc08f4089803a4002043c1450051021654f8028810745840144081803a4c6a03ec033022101ee50d802880f30364014407791a600a203ad107005101c6038802880e70074805406f803a4022036c01d2019002600e800880d70b340144069803a1092033c01d084d018e00e82ae80bf0074802405d81ce00a202bc0690051014e00e8fee808f036c014404381ae00a201cca7d0051) (q (ReplayFast.packedGroup 4 0x168436c801d00b5006e0058009005e1cf400d87510056009c02780410afe15ec0128085002200da012c009005e00a40d7804500420d54012801100a9009e0158751001200bc00d873d001e002c002803b005200840018015098e01e4023805b00b20d540d78071004e00e402182130412023a015c7510e7a003c0148009004200bc046802b002a011c02c402b801200bc014808d008a006c39e800b0042013c2bf857b002200dc02a8085007d009e1f487b10081006e1bc8030801f002c0028029001200bc302803500ee02340338bbf00620de40fc400b800a00ec014800907b20f8c005860500ee02345dc8bbf0f821f245e38bc300a2310a005c03b000a0f341f183d9005200240178053001612ac263805d00220024010802f006e015c0268043010a00b400d801f031a05fc545866f00a9002e004802f00fa001401d802907b2014c35481c500ba00840a4800b007a016a005c02f00fa1aa400581c505b21b5428686a902660f7c014802f001e016c01580270ab6467402f85888077001457a8009005e019403184c90076000a031c06500d20014004802f066a06dc0338003098e018a033c0090c0a07ea032c06900520cd40db804080bf021c1bd854880bb1bb437b878c808f1054035804680a74ca40e38046809f013c6028c030f72) (ReplayFast.packedGroup 2 0x610012000400480030db2004a001c0090006004402680188007003c0048007005e006c0028003002a011c1c486ff02ee141c01985091231001600d800b000a00ec0148009005e012c0408017009200341df83d1025e1b540468021005e0274011801f0b46)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35299 : (runProg 6 (evenMask 217) (s35299,get4 s35299 0) p35299).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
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
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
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
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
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
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h24 h38 h46 h52 h80 h85 h108 h116 h120 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s35299 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3388,(R (R (R Z7423 u16 16) u24 24) u80 80),(R u1 Z3 1)⟩,⟨Z904,Z4210,Z904,Z904⟩,⟨(R u27 Z1570 27),(R Z4856 u8 8),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u46 Z2449 46),(R (R Z6295 u16 16) u80 80),(R u46 Z2449 46),(R u46 Z2449 46)⟩⟩,⟨⟨(R Z163 u8 8),Z3620,(R Z7652 u24 24),(R Z163 u8 8)⟩,⟨Z1095,Z4370,Z1095,Z1095⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5096,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u37 Z2714 37),Z6738,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u1 Z411 1),Z3839,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4518,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z5320,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2941 121),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z647,Z4066,Z647,Z647⟩,⟨(R u21 Z1455 21),Z4672,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u108 Z2269 108),Z5696,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u46 Z3174 46),Z7170,(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3443,(R (R Z7445 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z934,Z4252,Z934,Z934⟩,⟨(R Z1654 u128 128),(R Z4893 u8 8),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2560,(R (R Z6318 u16 16) u80 80),Z2560,Z2560⟩⟩,⟨⟨Z193,Z3670,Z7745,Z193⟩,⟨Z1138,Z4404,Z1138,Z1138⟩,⟨(R u37 Z1883 37),Z5128,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u120 Z2780 120),(R (R Z6785 u16 16) u80 80),(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨Z492,Z3881,Z492,Z492⟩,⟨Z1351,Z4554,Z1351,Z1351⟩,⟨(R u57 Z2083 57),Z5431,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u121 Z2974 121),(R Z6958 u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u46 Z690 46),Z4100,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨Z1507,Z4724,Z1507,Z1507⟩,⟨(R u101 Z2320 101),Z5821,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3233,(R Z7203 u24 24),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3510,(R (R (R Z7482 u16 16) u80 80) u128 128),(R u1 Z40 1)⟩,⟨Z992,Z4288,Z992,Z992⟩,⟨(R Z1734 u38 38),Z4979,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2592,Z6372,Z2592,Z2592⟩⟩,⟨⟨Z297,Z3745,Z297,Z297⟩,⟨Z1168,Z4440,Z1168,Z1168⟩,⟨(R u101 Z1903 101),Z5163,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u120 Z2837 120),Z6829,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R u91 Z541 91),(R Z3996 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1382 91),Z4592,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2159 108),Z5472,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7034,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z742,Z4136,Z742,Z742⟩,⟨Z1529,(R Z4762 u8 8),Z1529,Z1529⟩,⟨(R u46 (R Z2355 u38 38) 46),(R (R Z6043 u16 16) u80 80),(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,⟨Z3274,Z7269,Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z88,Z3574,Z7529,Z88⟩,⟨(R u116 Z1028 116),Z4326,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1815,Z5066,Z1815,Z1815⟩,⟨(R u120 (R u116 Z2679 116) 120),Z6713,(R u120 (R u116 Z2679 116) 120),(R u120 (R u116 Z2679 116) 120)⟩⟩,⟨⟨Z382,Z3789,Z382,Z382⟩,⟨(R u120 Z1234 120),Z4480,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u37 Z1972 37),Z5212,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R (R u120 Z2909 120) u128 128),(R Z6889 u24 24),(R (R u120 Z2909 120) u128 128),(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4028 u8 8),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1399 27),Z4638,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2252 108),Z5557,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z3136 121),(R (R Z7079 u16 16) u80 80),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z774 u80 80),Z4168,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1545,(R Z4810 u8 8),Z1545,Z1545⟩,⟨Z2418,(R (R Z6173 u16 16) u80 80),Z2418,Z2418⟩,⟨Z3337,(R Z7338 u24 24),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3407,(R (R (R Z7429 u16 16) u24 24) u80 80),(R u1 Z9 1)⟩,⟨Z914,Z4220,Z914,Z914⟩,⟨(R u91 Z1586 91),(R Z4861 u8 8),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2488,(R (R (R Z6303 u16 16) u24 24) u80 80),Z2488,Z2488⟩⟩,⟨⟨Z172,Z3637,(R Z7665 u24 24),Z172⟩,⟨(R u21 Z1103 21),Z4380,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u116 Z1856 116),Z5103,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u101 Z2732 101),(R (R Z6749 u16 16) u80 80),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z455,Z3858,Z455,Z455⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4526,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u120 Z2051 120),Z5325,(R u120 Z2051 120),(R u120 Z2051 120)⟩,⟨Z2946,(R (R Z6938 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z666,Z4074,Z666,Z666⟩,⟨(R Z1494 u85 85),Z4684,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u108 Z2273 108),Z5760,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3193,Z7178,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3460,(R (R (R Z7452 u16 16) u80 80) u128 128),(R u65 Z28 65)⟩,⟨(R u27 Z945 27),Z4260,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1658 u80 80) u128 128),Z4906,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u116 Z2571 116),(R (R Z6337 u16 16) u80 80),(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨Z247,Z3692,Z7774,Z247⟩,⟨(R Z1142 u85 85),Z4416,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1890 101),Z5132,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u120 Z2794 120),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨Z501,(R Z3974 u8 8),Z501,Z501⟩,⟨Z1355,Z4562,Z1355,Z1355⟩,⟨(R u121 Z2106 121),Z5443,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2978 121),Z6982,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z705,Z4114,Z705,Z705⟩,⟨Z1511,Z4732,Z1511,Z1511⟩,⟨(R u46 Z2332 46),Z5850,(R u46 Z2332 46),(R u46 Z2332 46)⟩,⟨Z3252,Z7207,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3517,(R Z7502 u24 24),(R u1 Z44 1)⟩,⟨(R (R Z1012 u24 24) u52 52),Z4296,(R (R Z1012 u24 24) u52 52),(R (R Z1012 u24 24) u52 52)⟩,⟨Z1759,Z4995,Z1759,Z1759⟩,⟨(R Z2615 u52 52),(R Z6458 u24 24),(R Z2615 u52 52),(R Z2615 u52 52)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3750,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1184,Z4448,Z1184,Z1184⟩,⟨(R u101 Z1935 101),Z5171,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u120 Z2841 120),Z6846,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4004 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1387 91),Z4602,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2191 u44 44),Z5479,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R Z3074 u52 52),Z7044,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R Z747 u16 16),Z4144,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1533,(R Z4776 u8 8),Z1533,Z1533⟩,⟨Z2389,(R Z6054 u24 24),Z2389,Z2389⟩,⟨Z3283,(R (R Z7296 u16 16) u80 80),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3579,Z7544,(R u65 Z115 65)⟩,⟨(R u116 Z1033 116),Z4336,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1822,Z5076,Z1822,Z1822⟩,⟨(R u120 (R u116 Z2686 116) 120),Z6720,(R u120 (R u116 Z2686 116) 120),(R u120 (R u116 Z2686 116) 120)⟩⟩,⟨⟨Z391,Z3813,Z391,Z391⟩,⟨(R u120 Z1240 120),Z4490,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u101 Z1986 101),Z5220,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u57 Z2926 57),(R (R Z6902 u16 16) u80 80),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4040 u8 8),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u27 Z1403 27),Z4646,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2256 108),Z5589,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z3143 121),(R Z7108 u24 24),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4180,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1549,(R Z4820 u8 8),Z1549,Z1549⟩,⟨Z2427,(R Z6186 u24 24),Z2427,Z2427⟩,⟨Z3353,Z7368,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3420,(R (R Z7434 u16 16) u80 80),(R u1 Z16 1)⟩,⟨Z924,Z4228,Z924,Z924⟩,⟨(R u91 Z1596 91),(R Z4874 u8 8),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2525 121),(R (R Z6309 u16 16) u80 80),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z184,Z3644,Z7694,Z184⟩,⟨Z1113,Z4388,Z1113,Z1113⟩,⟨(R u116 Z1860 116),Z5109,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2748 u85 85),(R (R Z6764 u16 16) u80 80),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z472,Z3862,Z472,Z472⟩,⟨Z1328,Z4534,Z1328,Z1328⟩,⟨(R u120 Z2056 120),Z5360,(R u120 Z2056 120),(R u120 Z2056 120)⟩,⟨(R u57 Z2950 57),(R (R (R Z6945 u16 16) u80 80) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z671,Z4082,Z671,Z671⟩,⟨(R Z1499 u85 85),Z4692,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u46 (R u37 Z2278 37) 46),Z5777,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨(R (R Z3207 u110 110) u128 128),(R (R Z7191 u16 16) u80 80),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3488,(R (R Z7459 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R u91 Z970 91),Z4270,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z4940,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u116 Z2579 116),(R (R Z6341 u16 16) u80 80),(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3716,Z7810,(R (R Z272 u5 5) u38 38)⟩,⟨(R Z1146 u85 85),Z4424,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1894 101),Z5137,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2819,Z6797,Z2819,Z2819⟩⟩,⟨⟨Z509,(R Z3982 u8 8),Z509,Z509⟩,⟨(R u27 Z1365 27),Z4572,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u46 Z2134 46),Z5457,(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R u121 Z2982 121),Z6998,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z4122,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨Z1516,(R Z4752 u8 8),Z1516,Z1516⟩,⟨(R u46 Z2341 46),(R (R Z5971 u16 16) u80 80),(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨(R Z3260 u128 128),(R Z7230 u24 24),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3525,(R Z7509 u24 24),(R u65 Z64 65)⟩,⟨Z1016,Z4308,Z1016,Z1016⟩,⟨Z1763,Z5005,Z1763,Z1763⟩,⟨(R u116 Z2621 116),(R Z6473 u24 24),(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨Z334,Z3762,Z334,Z334⟩,⟨(R Z1196 u85 85),Z4460,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1958,Z5177,Z1958,Z1958⟩,⟨(R u120 Z2888 120),Z6854,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z560,(R Z4012 u8 8),Z560,Z560⟩,⟨(R u91 Z1391 91),Z4614,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2197 108),Z5491,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z7063,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z764,Z4152,Z764,Z764⟩,⟨Z1537,(R Z4783 u8 8),Z1537,Z1537⟩,⟨Z2404,Z6084,Z2404,Z2404⟩,⟨Z3319,(R (R Z7302 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3595,(R Z7633 u24 24),(R u65 Z125 65)⟩,⟨(R u21 Z1044 21),Z4346,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5086,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u120 (R u116 Z2692 116) 120),Z6726,(R u120 (R u116 Z2692 116) 120),(R u120 (R u116 Z2692 116) 120)⟩⟩,⟨⟨(R Z400 u80 80),Z3820,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1244,Z4502,Z1244,Z1244⟩,⟨(R u101 Z1997 101),Z5256,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2932 121),Z6908,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z621,(R Z4048 u8 8),Z621,Z621⟩,⟨(R u91 Z1423 91),Z4654,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2261 108),Z5596,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3155,Z7119,Z3155,Z3155⟩⟩,⟨⟨(R u65 Z866 65),Z4188,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1553,(R Z4838 u8 8),Z1553,Z1553⟩,⟨Z2431,(R (R Z6235 u16 16) u80 80),Z2431,Z2431⟩,⟨Z3375,(R (R Z7400 u16 16) u80 80),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3436,(R (R Z7441 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z930,Z4244,Z930,Z930⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z4887 u8 8),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2547,(R (R Z6314 u16 16) u80 80),Z2547,Z2547⟩⟩,⟨⟨Z189,Z3663,Z7703,Z189⟩,⟨Z1133,Z4396,Z1133,Z1133⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5114,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R (R Z6781 u16 16) u24 24) u80 80),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z482,Z3868,Z482,Z482⟩,⟨Z1344,Z4546,Z1344,Z1344⟩,⟨(R u57 Z2070 57),Z5388,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2954 57),Z6950,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u46 Z680 46),Z4090,(R u46 Z680 46),(R u46 Z680 46)⟩,⟨Z1503,Z4704,Z1503,Z1503⟩,⟨(R u37 Z2291 37),Z5800,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3211,(R (R Z7197 u16 16) u80 80),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3495,(R (R Z7466 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u91 Z979 91),Z4278,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z4959,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2583 116),(R (R (R Z6348 u16 16) u80 80) u128 128),(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨Z293,Z3722,Z293,Z293⟩,⟨(R u21 Z1162 21),Z4432,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1898 101),Z5155,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2830 u56 56),(R Z6820 u24 24),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u27 Z518 27),(R Z3990 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1378 91),Z4584,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2147 108),Z5465,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7007,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z724,Z4130,Z724,Z724⟩,⟨Z1520,(R Z4757 u8 8),Z1520,Z1520⟩,⟨(R u46 (R Z2350 u38 38) 46),Z5996,(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,⟨Z3267,Z7245,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3566,Z7519,(R u65 Z68 65)⟩,⟨(R u116 Z1022 116),Z4316,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1788,Z5041,Z1788,Z1788⟩,⟨Z2646,Z6552,Z2646,Z2646⟩⟩,⟨⟨Z349,Z3780,Z349,Z349⟩,⟨(R Z1200 u85 85),Z4468,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z1962 37),Z5190,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u120 (R u116 Z2897 116) 120),Z6876,(R u120 (R u116 Z2897 116) 120),(R u120 (R u116 Z2897 116) 120)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4020 u8 8),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u27 Z1395 27),Z4622,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2205 108),Z5507,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z3112 57),(R (R Z7072 u16 16) u80 80),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z770,Z4160,Z770,Z770⟩,⟨Z1541,(R Z4802 u8 8),Z1541,Z1541⟩,⟨Z2412,(R (R Z6109 u16 16) u80 80),Z2412,Z2412⟩,⟨Z3327,Z7309,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3613,(R Z7643 u24 24),(R u65 Z130 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4362,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1848,Z5091,Z1848,Z1848⟩,⟨(R u37 Z2706 37),(R (R Z6733 u16 16) u80 80),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R Z404 u80 80),Z3830,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1248,Z4510,Z1248,Z1248⟩,⟨Z2011,Z5315,Z2011,Z2011⟩,⟨(R u121 Z2936 121),Z6922,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4058,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1427 91),Z4666,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2265 108),Z5671,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3167,Z7137,Z3167,Z3167⟩⟩,⟨⟨Z894,Z4200,Z894,Z894⟩,⟨(R u27 Z1560 27),(R Z4846 u8 8),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2435,(R Z6247 u24 24),Z2435,Z2435⟩,⟨Z3382,(R (R Z7406 u16 16) u80 80),Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3390,(R (R (R Z7424 u16 16) u24 24) u80 80),(R u1 Z5 1)⟩,⟨Z906,Z4212,Z906,Z906⟩,⟨(R u91 Z1580 91),(R Z4857 u8 8),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2460 u16 16) u44 44),(R (R Z6296 u16 16) u80 80),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩⟩,⟨⟨(R Z164 u8 8),Z3632,(R Z7655 u24 24),(R Z164 u8 8)⟩,⟨(R u21 Z1100 21),Z4372,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u108 Z1853 108),Z5099,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6739,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z429,Z3840,Z429,Z429⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4520,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5321,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2943 121),(R (R Z6935 u16 16) u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z648,Z4068,Z648,Z648⟩,⟨Z1470,Z4674,Z1470,Z1470⟩,⟨(R u108 Z2270 108),Z5699,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u46 Z3175 46),(R Z7171 u128 128),(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3446,(R (R Z7448 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z935,Z4254,Z935,Z935⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z4901 u8 8),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R Z2563 u52 52),(R (R Z6319 u16 16) u80 80),(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3689,Z7766,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1139,Z4410,Z1139,Z1139⟩,⟨(R u37 Z1885 37),Z5129,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u120 Z2790 120),(R (R Z6788 u16 16) u80 80),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z497,Z3883,Z497,Z497⟩,⟨Z1352,Z4556,Z1352,Z1352⟩,⟨(R u121 Z2093 121),Z5432,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2975 121),(R Z6971 u24 24),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u46 Z691 46),Z4102,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1508,Z4726,Z1508,Z1508⟩,⟨(R u101 Z2322 101),Z5829,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3234,Z7204,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3512,(R (R Z7486 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z1003,Z4290,Z1003,Z1003⟩,⟨(R Z1735 u38 38),Z4988,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2594,Z6396,Z2594,Z2594⟩⟩,⟨⟨Z298,Z3746,Z298,Z298⟩,⟨(R Z1173 u24 24),Z4442,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u101 Z1904 101),Z5165,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u120 Z2838 120),Z6830,(R u120 Z2838 120),(R u120 Z2838 120)⟩⟩,⟨⟨(R u91 Z544 91),(R Z3998 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1383 91),Z4596,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2163,Z5473,Z2163,Z2163⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7035 u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z744,Z4138,Z744,Z744⟩,⟨Z1530,(R Z4765 u8 8),Z1530,Z1530⟩,⟨Z2382,(R (R Z6044 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3276,(R Z7271 u128 128),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3575,Z7531,(R u1 Z89 1)⟩,⟨(R u116 Z1030 116),Z4328,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1817,Z5072,Z1817,Z1817⟩,⟨(R u120 (R u116 Z2680 116) 120),Z6714,(R u120 (R u116 Z2680 116) 120),(R u120 (R u116 Z2680 116) 120)⟩⟩,⟨⟨Z383,Z3792,Z383,Z383⟩,⟨Z1235,Z4482,Z1235,Z1235⟩,⟨(R u37 Z1973 37),Z5213,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2915 57),Z6891,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4030 u8 8),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1400 27),Z4640,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2253 108),Z5570,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z3137 121),(R (R Z7080 u16 16) u80 80),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z775 u80 80),Z4170,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1546,(R Z4811 u8 8),Z1546,Z1546⟩,⟨Z2420,(R (R Z6174 u16 16) u80 80),Z2420,Z2420⟩,⟨Z3341,(R Z7341 u24 24),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3412,(R (R (R Z7431 u16 16) u24 24) u80 80),(R u1 Z10 1)⟩,⟨Z918,Z4222,Z918,Z918⟩,⟨(R u91 Z1590 91),(R Z4866 u8 8),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 Z2490 57),(R (R (R Z6304 u16 16) u24 24) u80 80),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z176,Z3639,(R Z7679 u24 24),Z176⟩,⟨(R u21 Z1104 21),Z4382,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1857,Z5105,Z1857,Z1857⟩,⟨(R u101 Z2734 101),Z6750,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z459,Z3859,Z459,Z459⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4528,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u120 Z2053 120),Z5326,(R u120 Z2053 120),(R u120 Z2053 120)⟩,⟨(R u57 Z2947 57),(R (R Z6941 u16 16) u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z668,Z4076,Z668,Z668⟩,⟨(R Z1495 u85 85),Z4686,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u108 Z2274 108),Z5767,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3202,Z7185,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3462,(R (R Z7453 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R u27 Z954 27),Z4262,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z4909,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2573,(R (R Z6338 u16 16) u80 80),Z2573,Z2573⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3694,Z7789,(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1143 u85 85),Z4418,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1891 101),Z5133,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u120 Z2795 120),(R Z6794 u24 24),(R u120 Z2795 120),(R u120 Z2795 120)⟩⟩,⟨⟨Z504,(R Z3976 u8 8),Z504,Z504⟩,⟨Z1356,Z4564,Z1356,Z1356⟩,⟨Z2112,Z5445,Z2112,Z2112⟩,⟨(R u121 Z2979 121),(R Z6991 u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z714,Z4116,Z714,Z714⟩,⟨Z1512,(R Z4736 u8 8),Z1512,Z1512⟩,⟨(R u46 Z2333 46),Z5964,(R u46 Z2333 46),(R u46 Z2333 46)⟩,⟨Z3257,Z7210,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3519,(R Z7503 u24 24),(R u1 Z45 1)⟩,⟨(R Z1013 u52 52),Z4302,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1760,Z4996,Z1760,Z1760⟩,⟨(R Z2616 u52 52),(R Z6460 u24 24),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3752,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1193,Z4450,Z1193,Z1193⟩,⟨(R u101 Z1937 101),Z5172,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2850,Z6848,Z2850,Z2850⟩⟩,⟨⟨(R u91 Z554 91),(R Z4006 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1388 91),Z4604,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2193 u44 44),Z5480,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7048,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R Z749 u16 16),Z4146,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1534,(R Z4777 u8 8),Z1534,Z1534⟩,⟨Z2392,Z6057,Z2392,Z2392⟩,⟨(R Z3285 u56 56),(R (R Z7297 u16 16) u80 80),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3589,(R Z7545 u128 128),(R u65 Z116 65)⟩,⟨(R u116 Z1034 116),Z4340,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1825,Z5079,Z1825,Z1825⟩,⟨(R u116 Z2688 116),Z6721,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z392,Z3814,Z392,Z392⟩,⟨Z1241,Z4492,Z1241,Z1241⟩,⟨(R u101 Z1988 101),Z5221,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u57 Z2929 57),Z6903,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4042 u8 8),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1404 27),Z4648,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2258 108),Z5590,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z3144 121),(R Z7113 u24 24),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4182,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1550,(R Z4827 u8 8),Z1550,Z1550⟩,⟨Z2428,(R Z6187 u24 24),Z2428,Z2428⟩,⟨Z3359,Z7372,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3432,(R (R Z7435 u16 16) u80 80),(R u1 Z17 1)⟩,⟨Z926,Z4230,Z926,Z926⟩,⟨(R u91 Z1597 91),(R Z4876 u8 8),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2529 121),(R (R Z6310 u16 16) u80 80),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z185,Z3645,Z7695,Z185⟩,⟨Z1114,Z4390,Z1114,Z1114⟩,⟨(R u116 (R u108 Z1861 108) 116),Z5110,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨Z2753,Z6765,Z2753,Z2753⟩⟩,⟨⟨Z475,Z3863,Z475,Z475⟩,⟨Z1329,Z4536,Z1329,Z1329⟩,⟨(R u120 Z2057 120),Z5361,(R u120 Z2057 120),(R u120 Z2057 120)⟩,⟨(R u57 Z2951 57),(R Z6947 u24 24),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z677,Z4084,Z677,Z677⟩,⟨Z1500,Z4698,Z1500,Z1500⟩,⟨(R u46 (R u37 Z2281 37) 46),Z5788,(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨(R (R Z3208 u110 110) u128 128),(R (R Z7192 u16 16) u80 80),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3489,(R (R (R Z7460 u16 16) u80 80) u128 128),(R u65 Z33 65)⟩,⟨(R u91 Z971 91),Z4272,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z4953,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2580 116),(R (R Z6342 u16 16) u80 80),(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨Z285,Z3718,Z285,Z285⟩,⟨Z1148,Z4426,Z1148,Z1148⟩,⟨(R u101 Z1895 101),Z5150,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2824,Z6798,Z2824,Z2824⟩⟩,⟨⟨Z510,(R Z3984 u8 8),Z510,Z510⟩,⟨(R u27 Z1369 27),Z4578,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u46 Z2135 46),Z5461,(R u46 Z2135 46),(R u46 Z2135 46)⟩,⟨Z2998,Z6999,Z2998,Z2998⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4124,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1517,(R Z4753 u8 8),Z1517,Z1517⟩,⟨(R u46 Z2342 46),(R (R Z5972 u16 16) u80 80),(R u46 Z2342 46),(R u46 Z2342 46)⟩,⟨(R Z3262 u128 128),(R Z7233 u24 24),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3539,(R Z7510 u24 24),(R u65 Z65 65)⟩,⟨Z1018,Z4310,Z1018,Z1018⟩,⟨Z1765,Z5020,Z1765,Z1765⟩,⟨(R u116 Z2623 116),(R Z6475 u24 24),(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨Z335,Z3763,Z335,Z335⟩,⟨(R Z1197 u85 85),Z4462,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1959 37),Z5180,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u120 Z2889 120),Z6860,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z565,(R Z4014 u8 8),Z565,Z565⟩,⟨(R u91 Z1392 91),Z4616,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2198 108),Z5492,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z3105,(R (R Z7068 u16 16) u80 80),Z3105,Z3105⟩⟩,⟨⟨Z765,Z4154,Z765,Z765⟩,⟨Z1538,(R Z4784 u8 8),Z1538,Z1538⟩,⟨Z2406,Z6090,Z2406,Z2406⟩,⟨Z3321,(R (R Z7304 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3596,(R Z7634 u24 24),(R u65 Z126 65)⟩,⟨(R u21 Z1046 21),Z4348,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5088,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u116 Z2697 116),Z6728,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R Z401 u80 80),Z3822,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u120 Z1245 120),Z4504,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u101 Z1998 101),Z5276,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2933 121),Z6909,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z628,Z4050,Z628,Z628⟩,⟨(R u91 Z1424 91),Z4656,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2262 108),Z5615,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3158,Z7128,Z3158,Z3158⟩⟩,⟨⟨(R Z878 u85 85),Z4190,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1554 27),(R Z4839 u8 8),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2432,(R (R Z6236 u16 16) u80 80),Z2432,Z2432⟩,⟨Z3376,(R (R Z7401 u16 16) u80 80),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3437,(R (R Z7442 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z931,Z4246,Z931,Z931⟩,⟨(R (R Z1631 u16 16) u24 24),(R Z4888 u8 8),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨Z2548,(R (R Z6315 u16 16) u80 80),Z2548,Z2548⟩⟩,⟨⟨Z190,Z3665,Z7736,Z190⟩,⟨Z1134,Z4398,Z1134,Z1134⟩,⟨(R u37 Z1879 37),Z5115,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z6782 u16 16) u80 80),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z484,Z3874,Z484,Z484⟩,⟨Z1345,Z4548,Z1345,Z1345⟩,⟨(R u57 Z2074 57),Z5401,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2955 57),Z6951,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u46 Z681 46),Z4094,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨Z1504,Z4706,Z1504,Z1504⟩,⟨(R u101 Z2313 101),Z5805,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3219,(R (R Z7199 u16 16) u80 80),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3496,(R (R (R Z7467 u16 16) u80 80) u128 128),(R u1 Z37 1)⟩,⟨(R u91 Z980 91),Z4280,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1712,Z4960,Z1712,Z1712⟩,⟨Z2584,(R Z6354 u24 24),Z2584,Z2584⟩⟩,⟨⟨Z294,Z3724,Z294,Z294⟩,⟨(R u21 Z1163 21),Z4434,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u101 Z1899 101),Z5156,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2831 u56 56),(R Z6824 u24 24),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u27 Z522 27),(R Z3991 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1379 91),Z4586,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2152,Z5466,Z2152,Z2152⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7013,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z735,Z4131,Z735,Z735⟩,⟨Z1526,(R Z4758 u8 8),Z1526,Z1526⟩,⟨(R u46 (R Z2351 u38 38) 46),Z6000,(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,⟨Z3268,Z7249,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3568,Z7522,(R u65 Z69 65)⟩,⟨(R u116 Z1025 116),Z4318,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1812,Z5059,Z1812,Z1812⟩,⟨(R u120 (R u116 Z2674 116) 120),Z6572,(R u120 (R u116 Z2674 116) 120),(R u120 (R u116 Z2674 116) 120)⟩⟩,⟨⟨Z350,Z3783,Z350,Z350⟩,⟨Z1229,Z4470,Z1229,Z1229⟩,⟨(R u37 Z1969 37),Z5191,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u120 (R u116 Z2898 116) 120),(R Z6877 u128 128),(R u120 (R u116 Z2898 116) 120),(R u120 (R u116 Z2898 116) 120)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4022 u8 8),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1396 27),Z4624,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2222,Z5508,Z2222,Z2222⟩,⟨(R u57 Z3118 57),(R (R Z7073 u16 16) u80 80),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z771 u80 80),Z4162,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1542,(R Z4803 u8 8),Z1542,Z1542⟩,⟨Z2414,(R (R Z6110 u16 16) u80 80),Z2414,Z2414⟩,⟨Z3331,Z7310,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z139,Z3614,(R Z7647 u24 24),Z139⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4364,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u108 Z1849 108),Z5092,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u37 Z2708 37),Z6734,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z405 u80 80),Z3833,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1254,Z4512,Z1254,Z1254⟩,⟨Z2016,Z5317,Z2016,Z2016⟩,⟨(R u121 Z2937 121),Z6924,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4060,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1428 91),Z4668,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2266 108),Z5678,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u46 Z3170 46),Z7149,(R u46 Z3170 46),(R u46 Z3170 46)⟩⟩,⟨⟨Z896,Z4202,Z896,Z896⟩,⟨(R u27 Z1564 27),(R Z4847 u8 8),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u46 Z2437 46),Z6276,(R u46 Z2437 46),(R u46 Z2437 46)⟩,⟨Z3384,(R (R Z7408 u16 16) u80 80),Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3401,(R (R (R Z7425 u16 16) u24 24) u80 80),(R u1 Z6 1)⟩,⟨Z908,Z4214,Z908,Z908⟩,⟨(R u91 Z1584 91),(R Z4858 u8 8),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u108 Z2466 108),(R (R (R Z6301 u16 16) u24 24) u80 80),(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R Z166 u8 8),Z3633,(R Z7658 u24 24),(R Z166 u8 8)⟩,⟨(R u21 Z1101 21),Z4374,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u116 Z1854 116),Z5100,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6740,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R u65 Z434 65),Z3841,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4522,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z5322,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2944 121),(R (R Z6936 u16 16) u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z660,Z4070,Z660,Z660⟩,⟨Z1476,Z4676,Z1476,Z1476⟩,⟨(R u108 Z2271 108),Z5705,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u46 Z3178 46),(R (R Z7173 u16 16) u80 80),(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3447,(R (R Z7450 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z936,Z4256,Z936,Z936⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z4902 u8 8),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u116 Z2568 116),(R (R Z6320 u16 16) u80 80),(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3690,Z7771,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1140,Z4412,Z1140,Z1140⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5130,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u120 Z2791 120),(R (R Z6790 u16 16) u80 80),(R u120 Z2791 120),(R u120 Z2791 120)⟩⟩,⟨⟨Z498,Z3888,Z498,Z498⟩,⟨Z1353,Z4558,Z1353,Z1353⟩,⟨(R u121 Z2096 121),Z5433,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2976 121),(R Z6972 u24 24),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z702,Z4110,Z702,Z702⟩,⟨Z1509,Z4728,Z1509,Z1509⟩,⟨(R Z2325 u110 110),Z5841,(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨Z3237,Z7205,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3514,(R (R (R Z7487 u16 16) u80 80) u128 128),(R u1 Z42 1)⟩,⟨(R Z1010 u24 24),Z4292,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R Z1737 u38 38),Z4989,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2606,(R Z6450 u24 24),Z2606,Z2606⟩⟩,⟨⟨Z300,Z3747,Z300,Z300⟩,⟨Z1180,Z4444,Z1180,Z1180⟩,⟨(R u101 Z1932 101),Z5169,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u120 Z2839 120),Z6837,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4000 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1384 91),Z4598,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2168 u110 110),Z5474,(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨Z3052,(R (R Z7038 u16 16) u80 80),Z3052,Z3052⟩⟩,⟨⟨(R Z745 u16 16),Z4140,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1531,(R Z4766 u8 8),Z1531,Z1531⟩,⟨Z2385,Z6045,Z2385,Z2385⟩,⟨Z3277,(R (R Z7293 u16 16) u80 80),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3577,Z7537,(R u1 Z92 1)⟩,⟨(R u116 Z1031 116),Z4332,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1818,Z5073,Z1818,Z1818⟩,⟨(R u120 (R u116 Z2684 116) 120),(R (R Z6716 u16 16) u80 80),(R u120 (R u116 Z2684 116) 120),(R u120 (R u116 Z2684 116) 120)⟩⟩,⟨⟨Z385,Z3810,Z385,Z385⟩,⟨(R u120 Z1236 120),Z4486,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u37 Z1974 37),Z5214,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2916 57),Z6896,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z605,(R Z4032 u8 8),Z605,Z605⟩,⟨(R u27 Z1401 27),Z4642,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2254 108),Z5587,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z3138 121),(R (R (R Z7081 u16 16) u80 80) u128 128),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z776,Z4172,Z776,Z776⟩,⟨Z1547,(R Z4812 u8 8),Z1547,Z1547⟩,⟨Z2421,(R (R Z6175 u16 16) u80 80),Z2421,Z2421⟩,⟨Z3351,Z7343,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3415,(R (R (R Z7432 u16 16) u24 24) u80 80),(R u1 Z11 1)⟩,⟨Z920,Z4224,Z920,Z920⟩,⟨(R u91 Z1591 91),(R Z4867 u8 8),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2516 121),(R (R Z6306 u16 16) u80 80),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z178,Z3641,(R Z7680 u24 24),Z178⟩,⟨(R u21 Z1105 21),Z4384,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5106,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u101 Z2738 101),Z6755,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z463,Z3860,Z463,Z463⟩,⟨Z1307,Z4530,Z1307,Z1307⟩,⟨(R u120 Z2054 120),Z5340,(R u120 Z2054 120),(R u120 Z2054 120)⟩,⟨(R u57 Z2948 57),(R (R Z6943 u16 16) u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z669,Z4078,Z669,Z669⟩,⟨Z1496,Z4688,Z1496,Z1496⟩,⟨(R u108 Z2275 108),Z5772,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R (R Z3205 u110 110) u128 128),(R (R Z7188 u16 16) u80 80),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3463,(R (R Z7456 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R u91 Z964 91),Z4264,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z4914,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2577,(R (R Z6339 u16 16) u80 80),Z2577,Z2577⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3696,(R Z7790 u128 128),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R Z1144 u85 85),Z4420,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1892 101),Z5135,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2804,Z6795,Z2804,Z2804⟩⟩,⟨⟨Z506,(R Z3978 u8 8),Z506,Z506⟩,⟨Z1357,Z4566,Z1357,Z1357⟩,⟨Z2117,Z5452,Z2117,Z2117⟩,⟨(R u121 Z2980 121),Z6992,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z718 u80 80),Z4118,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1513,(R Z4748 u8 8),Z1513,Z1513⟩,⟨(R u46 Z2335 46),(R (R Z5969 u16 16) u80 80),(R u46 Z2335 46),(R u46 Z2335 46)⟩,⟨(R Z3258 u128 128),Z7213,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3521,(R Z7504 u24 24),(R u65 Z62 65)⟩,⟨(R (R Z1014 u24 24) u52 52),Z4304,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,⟨Z1761,Z4999,Z1761,Z1761⟩,⟨(R Z2618 u52 52),(R Z6462 u24 24),(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R Z326 u5 5),Z3754,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1194,Z4452,Z1194,Z1194⟩,⟨(R u101 Z1938 101),Z5175,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2858,Z6851,Z2858,Z2858⟩⟩,⟨⟨(R u91 Z555 91),(R Z4008 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1389 91),Z4610,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2194 u44 44),Z5481,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R (R Z3077 u44 44) u52 52),(R (R Z7053 u16 16) u80 80),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z761,Z4148,Z761,Z761⟩,⟨Z1535,(R Z4781 u8 8),Z1535,Z1535⟩,⟨Z2401,Z6059,Z2401,Z2401⟩,⟨(R Z3288 u56 56),(R (R Z7298 u16 16) u80 80),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3591,(R Z7560 u128 128),(R u65 Z117 65)⟩,⟨(R u116 Z1035 116),Z4342,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1831,Z5081,Z1831,Z1831⟩,⟨(R u120 (R u116 Z2690 116) 120),Z6722,(R u120 (R u116 Z2690 116) 120),(R u120 (R u116 Z2690 116) 120)⟩⟩,⟨⟨Z395,Z3816,Z395,Z395⟩,⟨(R u120 Z1242 120),Z4494,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u101 Z1995 101),Z5235,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2930 121),Z6906,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4044 u8 8),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u91 Z1421 91),Z4650,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2259 108),Z5591,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z3149 121),(R Z7116 u24 24),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4184,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1551,(R Z4828 u8 8),Z1551,Z1551⟩,⟨Z2429,(R (R Z6233 u16 16) u80 80),Z2429,Z2429⟩,⟨Z3372,Z7374,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3433,(R (R Z7436 u16 16) u80 80),(R (R u1 Z18 1) u5 5)⟩,⟨Z927,Z4232,Z927,Z927⟩,⟨(R u91 Z1598 91),(R Z4882 u8 8),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2537,(R (R Z6311 u16 16) u80 80),Z2537,Z2537⟩⟩,⟨⟨Z186,Z3658,(R Z7696 u128 128),Z186⟩,⟨Z1115,Z4392,Z1115,Z1115⟩,⟨(R u108 Z1862 108),Z5112,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2771,Z6774,Z2771,Z2771⟩⟩,⟨⟨Z478,Z3864,Z478,Z478⟩,⟨Z1330,Z4542,Z1330,Z1330⟩,⟨Z2059,Z5381,Z2059,Z2059⟩,⟨(R u57 Z2952 57),Z6948,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u46 Z678 46),Z4086,(R u46 Z678 46),(R u46 Z678 46)⟩,⟨Z1501,Z4700,Z1501,Z1501⟩,⟨(R u46 (R u37 Z2284 37) 46),Z5794,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨(R Z3209 u110 110),(R (R Z7193 u16 16) u80 80),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3491,(R (R Z7463 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u91 Z973 91),Z4274,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z4956,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2581 116),(R (R Z6343 u16 16) u80 80),(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨Z287,Z3719,Z287,Z287⟩,⟨(R u21 Z1160 21),Z4428,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1896 101),Z5151,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2827 u56 56),Z6803,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z512,(R Z3986 u8 8),Z512,Z512⟩,⟨(R u27 Z1374 27),Z4580,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2141 u44 44),Z5462,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7001,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z722 u110 110),Z4126,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1518,(R Z4754 u8 8),Z1518,Z1518⟩,⟨(R u46 Z2345 46),(R Z5982 u24 24),(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨Z3263,(R Z7235 u24 24),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3563,Z7512,(R u65 Z66 65)⟩,⟨(R u116 Z1019 116),Z4312,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1773,Z5039,Z1773,Z1773⟩,⟨(R u116 Z2626 116),(R Z6482 u24 24),(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨Z347,Z3775,Z347,Z347⟩,⟨(R Z1198 u85 85),Z4464,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1960 37),Z5181,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u120 (R u116 Z2891 116) 120),Z6861,(R u120 (R u116 Z2891 116) 120),(R u120 (R u116 Z2891 116) 120)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4016 u8 8),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u91 Z1393 91),Z4618,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2201 108),Z5493,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z3106 57),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z766,Z4156,Z766,Z766⟩,⟨Z1539,(R Z4787 u8 8),Z1539,Z1539⟩,⟨Z2407,Z6093,Z2407,Z2407⟩,⟨Z3322,(R (R Z7305 u16 16) u80 80),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3598,(R Z7640 u24 24),(R u65 Z127 65)⟩,⟨(R u21 Z1049 21),Z4358,(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨(R u108 Z1846 108),Z5089,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2700,Z6729,Z2700,Z2700⟩⟩,⟨⟨Z402,Z3823,Z402,Z402⟩,⟨(R u120 Z1246 120),Z4506,(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨(R u101 Z1999 101),Z5283,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2934 121),Z6914,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z631,Z4052,Z631,Z631⟩,⟨(R u91 Z1425 91),Z4662,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2263 108),Z5616,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3160,Z7129,Z3160,Z3160⟩⟩,⟨⟨Z883,Z4192,Z883,Z883⟩,⟨(R u27 Z1558 27),(R Z4840 u8 8),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2433,(R Z6245 u24 24),Z2433,Z2433⟩,⟨Z3378,(R (R Z7402 u16 16) u80 80),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3439,(R (R (R Z7443 u16 16) u80 80) u128 128),(R u65 Z22 65)⟩,⟨Z932,Z4248,Z932,Z932⟩,⟨Z1634,(R Z4889 u8 8),Z1634,Z1634⟩,⟨Z2558,(R (R Z6316 u16 16) u80 80),Z2558,Z2558⟩⟩,⟨⟨Z191,Z3666,Z7738,Z191⟩,⟨Z1135,Z4400,Z1135,Z1135⟩,⟨(R u37 Z1880 37),Z5116,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2778 u38 38),(R (R Z6783 u16 16) u80 80),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z485,Z3875,Z485,Z485⟩,⟨Z1347,Z4550,Z1347,Z1347⟩,⟨(R u57 Z2076 57),Z5421,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2956 57),Z6956,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z688,Z4096,Z688,Z688⟩,⟨Z1505,Z4708,Z1505,Z1505⟩,⟨(R u101 Z2316 101),Z5814,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3220,(R (R Z7200 u16 16) u80 80),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3508,(R (R Z7480 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z985,Z4282,Z985,Z985⟩,⟨Z1726,Z4964,Z1726,Z1726⟩,⟨Z2586,Z6366,Z2586,Z2586⟩⟩,⟨⟨Z295,Z3742,Z295,Z295⟩,⟨(R u21 Z1164 21),Z4436,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1901 101),Z5159,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2832,(R Z6826 u24 24),Z2832,Z2832⟩⟩,⟨⟨(R u27 Z528 27),(R Z3992 u8 8),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1380 91),Z4588,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2157 108),Z5467,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7029,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z738,Z4132,Z738,Z738⟩,⟨Z1527,(R Z4759 u8 8),Z1527,Z1527⟩,⟨(R u46 (R Z2353 u38 38) 46),(R (R Z6041 u16 16) u80 80),(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,⟨Z3270,Z7254,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3569,Z7523,(R u65 Z70 65)⟩,⟨Z1026,Z4320,Z1026,Z1026⟩,⟨Z1813,Z5061,Z1813,Z1813⟩,⟨(R u116 Z2677 116),Z6590,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z352,Z3784,Z352,Z352⟩,⟨(R u120 Z1231 120),Z4472,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u37 Z1970 37),Z5192,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u120 Z2901 120),(R (R Z6886 u16 16) u80 80),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4024 u8 8),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u27 Z1397 27),Z4626,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2250 108),Z5529,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z3124 57),(R (R Z7074 u16 16) u80 80),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R Z772 u80 80),Z4164,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1543,(R Z4804 u8 8),Z1543,Z1543⟩,⟨Z2415,Z6116,Z2415,Z2415⟩,⟨Z3333,Z7312,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z141,Z3615,(R Z7649 u24 24),Z141⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4366,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u116 Z1850 116),Z5093,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6736 u24 24),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z406,Z3835,Z406,Z406⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4514,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2032 u38 38) u56 56),Z5318,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u121 Z2939 121),Z6927,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4062,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1430 91),Z4670,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2267 108),Z5684,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u46 Z3172 46),Z7164,(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨Z898,Z4204,Z898,Z898⟩,⟨(R u27 Z1565 27),(R Z4849 u8 8),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u46 Z2438 46),(R (R Z6293 u16 16) u80 80),(R u46 Z2438 46),(R u46 Z2438 46)⟩,⟨Z3385,(R (R Z7409 u16 16) u80 80),Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3403,(R (R (R Z7426 u16 16) u24 24) u80 80),(R u1 Z7 1)⟩,⟨Z910,Z4218,Z910,Z910⟩,⟨(R u91 Z1585 91),(R Z4859 u8 8),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R (R Z2485 u80 80) u110 110) u128 128),(R (R (R Z6302 u16 16) u24 24) u80 80),(R (R (R Z2485 u80 80) u110 110) u128 128),(R (R (R Z2485 u80 80) u110 110) u128 128)⟩⟩,⟨⟨(R Z167 u8 8),Z3635,(R Z7664 u24 24),(R Z167 u8 8)⟩,⟨(R u21 Z1102 21),Z4378,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u108 Z1855 108),Z5101,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u101 Z2729 101),Z6745,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u65 Z437 65),Z3854,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4524,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u120 Z2049 120),Z5324,(R u120 Z2049 120),(R u120 Z2049 120)⟩,⟨(R u121 Z2945 121),(R (R Z6937 u16 16) u80 80),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z665,Z4072,Z665,Z665⟩,⟨Z1483,Z4682,Z1483,Z1483⟩,⟨(R u108 Z2272 108),Z5755,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3180,Z7174,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3449,(R (R Z7451 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R u27 Z941 27),Z4258,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z4903 u8 8),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u116 Z2570 116),(R (R Z6330 u16 16) u80 80),(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3691,Z7773,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1141,Z4414,Z1141,Z1141⟩,⟨(R u101 Z1889 101),Z5131,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u120 Z2792 120),(R (R Z6791 u16 16) u80 80),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z499,Z3891,Z499,Z499⟩,⟨Z1354,Z4560,Z1354,Z1354⟩,⟨(R u121 Z2100 121),Z5441,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2977 121),(R Z6979 u24 24),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z703,Z4112,Z703,Z703⟩,⟨Z1510,Z4730,Z1510,Z1510⟩,⟨(R u46 Z2330 46),Z5845,(R u46 Z2330 46),(R u46 Z2330 46)⟩,⟨Z3251,Z7206,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3515,(R (R (R Z7488 u16 16) u80 80) u128 128),(R u1 Z43 1)⟩,⟨(R (R Z1011 u24 24) u52 52),Z4294,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨Z1755,Z4993,Z1755,Z1755⟩,⟨Z2613,(R Z6454 u24 24),Z2613,Z2613⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3749,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1182,Z4446,Z1182,Z1182⟩,⟨(R u101 Z1934 101),Z5170,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u120 Z2840 120),Z6839,(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4002 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1385 91),Z4600,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2170,Z5478,Z2170,Z2170⟩,⟨(R (R Z3073 u44 44) u52 52),(R Z7041 u24 24),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R Z746 u16 16),Z4142,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1532,(R Z4767 u8 8),Z1532,Z1532⟩,⟨Z2388,Z6047,Z2388,Z2388⟩,⟨Z3280,(R (R (R Z7295 u16 16) u24 24) u80 80),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3578,Z7543,(R u1 Z101 1)⟩,⟨Z1032,Z4334,Z1032,Z1032⟩,⟨Z1819,Z5074,Z1819,Z1819⟩,⟨(R u120 (R u116 Z2685 116) 120),Z6717,(R u120 (R u116 Z2685 116) 120),(R u120 (R u116 Z2685 116) 120)⟩⟩,⟨⟨Z386,Z3811,Z386,Z386⟩,⟨(R u120 Z1237 120),Z4488,(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R u101 Z1985 101),Z5215,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u57 Z2917 57),Z6899,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4038 u8 8),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u27 Z1402 27),Z4644,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2255 108),Z5588,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z3142 121),(R Z7083 u24 24),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z830,Z4178,Z830,Z830⟩,⟨Z1548,(R Z4814 u8 8),Z1548,Z1548⟩,⟨Z2424,(R Z6185 u24 24),Z2424,Z2424⟩,⟨Z3352,Z7348,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3417,(R (R (R (R Z7433 u16 16) u24 24) u80 80) u128 128),(R u1 Z15 1)⟩,⟨Z921,Z4226,Z921,Z921⟩,⟨(R u91 Z1592 91),(R Z4869 u8 8),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2523 121),(R (R Z6308 u16 16) u80 80),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z182,Z3642,Z7688,Z182⟩,⟨Z1112,Z4386,Z1112,Z1112⟩,⟨(R u108 Z1859 108),Z5107,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u101 Z2740 101),Z6756,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z471,Z3861,Z471,Z471⟩,⟨Z1324,Z4532,Z1324,Z1324⟩,⟨Z2055,Z5341,Z2055,Z2055⟩,⟨(R u57 Z2949 57),(R (R Z6944 u16 16) u80 80),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z670,Z4080,Z670,Z670⟩,⟨(R Z1498 u85 85),Z4690,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2276,Z5773,Z2276,Z2276⟩,⟨(R Z3206 u128 128),(R (R (R Z7190 u16 16) u24 24) u80 80),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3465,(R (R Z7458 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u91 Z967 91),Z4266,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z4925,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 Z2578 116),(R (R Z6340 u16 16) u80 80),(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3708,Z7809,(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R Z1145 u85 85),Z4422,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1893 101),Z5136,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2806,Z6796,Z2806,Z2806⟩⟩,⟨⟨Z507,(R Z3980 u8 8),Z507,Z507⟩,⟨Z1358,Z4568,Z1358,Z1358⟩,⟨(R u46 Z2122 46),Z5454,(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u121 Z2981 121),Z6993,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z4120,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨Z1514,(R Z4751 u8 8),Z1514,Z1514⟩,⟨(R u46 Z2336 46),(R (R Z5970 u16 16) u80 80),(R u46 Z2336 46),(R u46 Z2336 46)⟩,⟨(R Z3259 u128 128),(R Z7228 u24 24),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3524,(R Z7507 u24 24),(R u65 Z63 65)⟩,⟨(R (R Z1015 u24 24) u52 52),Z4306,(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,⟨Z1762,Z5000,Z1762,Z1762⟩,⟨(R Z2619 u52 52),(R Z6464 u24 24),(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨Z331,Z3756,Z331,Z331⟩,⟨(R Z1195 u85 85),Z4458,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1941 101),Z5176,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u120 (R u116 Z2886 116) 120),Z6853,(R u120 (R u116 Z2886 116) 120),(R u120 (R u116 Z2886 116) 120)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4010 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1390 91),Z4612,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2195 u44 44),Z5487,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z7059,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z763,Z4150,Z763,Z763⟩,⟨Z1536,(R Z4782 u8 8),Z1536,Z1536⟩,⟨Z2403,Z6066,Z2403,Z2403⟩,⟨Z3317,(R (R Z7299 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3593,(R Z7565 u128 128),(R u65 Z118 65)⟩,⟨Z1036,Z4344,Z1036,Z1036⟩,⟨(R (R Z1842 u44 44) u52 52),Z5082,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u120 (R u116 Z2691 116) 120),Z6723,(R u120 (R u116 Z2691 116) 120),(R u120 (R u116 Z2691 116) 120)⟩⟩,⟨⟨Z398,Z3817,Z398,Z398⟩,⟨(R u120 Z1243 120),Z4496,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u101 Z1996 101),Z5255,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2931 121),Z6907,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z618,(R Z4046 u8 8),Z618,Z618⟩,⟨(R u91 Z1422 91),Z4652,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2260 108),Z5595,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z3150 121),Z7118,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4186,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1552,(R Z4836 u8 8),Z1552,Z1552⟩,⟨Z2430,(R (R Z6234 u16 16) u80 80),Z2430,Z2430⟩,⟨Z3373,(R (R (R Z7399 u16 16) u24 24) u80 80),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3434,(R (R Z7439 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z929,Z4242,Z929,Z929⟩,⟨Z1606,(R Z4886 u8 8),Z1606,Z1606⟩,⟨Z2541,(R (R Z6313 u16 16) u80 80),Z2541,Z2541⟩⟩,⟨⟨Z188,Z3661,Z7702,Z188⟩,⟨Z1132,Z4394,Z1132,Z1132⟩,⟨(R u116 Z1863 116),Z5113,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z6779 u16 16) u80 80),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z481,Z3866,Z481,Z481⟩,⟨Z1331,Z4544,Z1331,Z1331⟩,⟨(R u57 Z2067 57),Z5383,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2953 57),Z6949,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z679,Z4088,Z679,Z679⟩,⟨Z1502,Z4702,Z1502,Z1502⟩,⟨(R u46 (R u37 Z2285 37) 46),Z5796,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨(R (R Z3210 u110 110) u128 128),(R (R Z7194 u16 16) u80 80),(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3493,(R (R Z7465 u16 16) u80 80),Z35⟩,⟨(R u91 Z977 91),Z4276,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z4958,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2582 116),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨Z289,Z3721,Z289,Z289⟩,⟨(R u21 Z1161 21),Z4430,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u101 Z1897 101),Z5154,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2829 u56 56),(R Z6819 u24 24),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u27 Z515 27),(R Z3988 u8 8),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u27 Z1377 27),Z4582,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2145 108),Z5463,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7006,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R Z723 u80 80) u110 110),Z4128,(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨Z1519,(R Z4756 u8 8),Z1519,Z1519⟩,⟨(R u46 Z2348 46),Z5993,(R u46 Z2348 46),(R u46 Z2348 46)⟩,⟨Z3265,Z7238,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3564,Z7513,(R u65 Z67 65)⟩,⟨Z1021,Z4314,Z1021,Z1021⟩,⟨Z1787,Z5040,Z1787,Z1787⟩,⟨(R u116 Z2627 116),(R Z6486 u24 24),(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨Z348,Z3776,Z348,Z348⟩,⟨Z1199,Z4466,Z1199,Z1199⟩,⟨(R u37 Z1961 37),Z5185,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u120 (R u116 Z2892 116) 120),Z6875,(R u120 (R u116 Z2892 116) 120),(R u120 (R u116 Z2892 116) 120)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z4018 u8 8),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1394,Z4620,Z1394,Z1394⟩,⟨(R u108 Z2203 108),Z5506,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z3111 57),(R (R Z7071 u16 16) u80 80),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z768,Z4158,Z768,Z768⟩,⟨Z1540,(R Z4799 u8 8),Z1540,Z1540⟩,⟨Z2411,Z6095,Z2411,Z2411⟩,⟨Z3326,(R (R (R Z7306 u16 16) u80 80) u128 128),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3602,(R Z7641 u24 24),(R u65 Z129 65)⟩,⟨(R u21 Z1053 21),Z4360,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u116 Z1847 116),Z5090,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u37 Z2703 37),(R Z6730 u128 128),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z403 u80 80),Z3824,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u120 Z1247 120),Z4508,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u101 Z2000 101),Z5301,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2935 121),(R (R Z6917 u16 16) u80 80),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z637,Z4054,Z637,Z637⟩,⟨(R u91 Z1426 91),Z4664,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2264 108),Z5670,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u46 Z3166 46),Z7134,(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩,⟨⟨Z887,Z4196,Z887,Z887⟩,⟨(R u27 Z1559 27),(R Z4842 u8 8),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2434,(R Z6246 u24 24),Z2434,Z2434⟩,⟨Z3380,(R (R Z7403 u16 16) u80 80),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3441,(R (R Z7444 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z933,Z4250,Z933,Z933⟩,⟨Z1643,(R Z4892 u8 8),Z1643,Z1643⟩,⟨Z2559,(R (R Z6317 u16 16) u80 80),Z2559,Z2559⟩⟩,⟨⟨Z192,Z3668,Z7739,Z192⟩,⟨Z1137,Z4402,Z1137,Z1137⟩,⟨(R u37 Z1882 37),Z5127,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z6784 u16 16) u80 80),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z488,Z3880,Z488,Z488⟩,⟨Z1350,Z4552,Z1350,Z1350⟩,⟨(R u57 Z2080 57),Z5429,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u121 Z2973 121),Z6957,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u46 Z689 46),Z4098,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨Z1506,Z4722,Z1506,Z1506⟩,⟨(R u101 Z2317 101),Z5816,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3221,(R (R (R Z7201 u16 16) u80 80) u128 128),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3509,(R (R Z7481 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z989,Z4286,Z989,Z989⟩,⟨(R Z1733 u38 38),Z4965,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2587,Z6368,Z2587,Z2587⟩⟩,⟨⟨Z296,Z3743,Z296,Z296⟩,⟨Z1167,Z4438,Z1167,Z1167⟩,⟨(R u101 Z1902 101),Z5162,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u120 Z2834 120),(R Z6827 u24 24),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R u27 Z531 27),(R Z3994 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1381 91),Z4590,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2158 108),Z5471,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7030 u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z739,Z4134,Z739,Z739⟩,⟨Z1528,(R Z4761 u8 8),Z1528,Z1528⟩,⟨(R u46 (R Z2354 u38 38) 46),(R (R Z6042 u16 16) u80 80),(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,⟨Z3271,Z7263,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3572,Z7528,(R u65 Z71 65)⟩,⟨Z1027,Z4324,Z1027,Z1027⟩,⟨Z1814,Z5065,Z1814,Z1814⟩,⟨(R u120 (R u116 Z2678 116) 120),(R Z6688 u128 128),(R u120 (R u116 Z2678 116) 120),(R u120 (R u116 Z2678 116) 120)⟩⟩,⟨⟨Z380,Z3786,Z380,Z380⟩,⟨Z1232,Z4476,Z1232,Z1232⟩,⟨(R u37 Z1971 37),Z5193,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u120 (R u116 Z2904 116) 120),Z6887,(R u120 (R u116 Z2904 116) 120),(R u120 (R u116 Z2904 116) 120)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z4026 u8 8),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u27 Z1398 27),Z4628,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2251 108),Z5550,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z3132 121),(R (R Z7077 u16 16) u80 80),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z773 u80 80),Z4166,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1544,(R Z4806 u8 8),Z1544,Z1544⟩,⟨Z2416,(R Z6122 u24 24),Z2416,Z2416⟩,⟨Z3335,(R Z7333 u24 24),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z161,Z3616,(R Z7650 u24 24),Z161⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4368,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z1851,Z5095,Z1851,Z1851⟩,⟨(R u37 Z2712 37),Z6737,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u1 Z408 1),Z3837,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4516,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2033 u8 8) u38 38),Z5319,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2940 121),(R (R Z6932 u16 16) u80 80),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z645,Z4064,Z645,Z645⟩,⟨Z1447,Z4671,Z1447,Z1447⟩,⟨(R u108 Z2268 108),Z5695,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3173,Z7165,Z3173,Z3173⟩⟩,⟨⟨Z901,Z4208,Z901,Z901⟩,⟨(R u27 Z1566 27),(R Z4852 u8 8),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2443,(R (R Z6294 u16 16) u80 80),Z2443,Z2443⟩,⟨Z3386,(R (R (R Z7410 u16 16) u80 80) u128 128),Z3386,Z3386⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35299 ok35299)
