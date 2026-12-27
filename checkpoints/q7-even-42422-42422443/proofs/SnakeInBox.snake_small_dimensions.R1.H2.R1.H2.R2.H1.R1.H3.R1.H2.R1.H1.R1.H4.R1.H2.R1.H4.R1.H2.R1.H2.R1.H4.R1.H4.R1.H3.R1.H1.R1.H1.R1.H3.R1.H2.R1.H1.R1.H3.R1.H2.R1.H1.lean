import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s39457 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227925) (lf 120957017227296) (lf 57349)) (node (lf 1306097771362959395) (lf 109964250529850) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 110514274869385) (lf 630578718045208584) (lf 110514274869385) (lf 110514274869385)) (node (lf 8255299691) (lf 1152996279988125704) (lf 8255299691) (lf 8255299691))) (node (node (lf 18119770142) (lf 3260741) (lf 1153029265336959044) (lf 18119770142)) (node (lf 16040583343) (lf 1008889889079164952) (lf 16040583343) (lf 16040583343)) (node (lf 990909030104334484) (lf 999880487445356564) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1153054011731837160) (lf 107761535320076) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10330428896601853558792) (lf 3252619) (lf 127558113624156) (lf 10330428896601853558792)) (node (lf 2023575) (lf 131956428898400) (lf 2023575) (lf 2023575)) (node (lf 69825498701855) (lf 1112511166905303108) (lf 69825498701855) (lf 69825498701855)) (node (lf 141303956185273) (lf 7305703368091958116372) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14832345229) (lf 109964250284060) (lf 14832345229) (lf 14832345229)) (node (lf 12953575583) (lf 131955757334572) (lf 12953575583) (lf 12953575583)) (node (lf 134706081112293) (lf 630578719991365640) (lf 134706081112293) (lf 134706081112293)) (node (lf 9445881518900173848766) (lf 8191237158922709663770) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 4630683653) (lf 3490079) (lf 8781695102167609573408) (lf 4630683653)) (node (lf 15503581351) (lf 1144019866924638272) (lf 15503581351) (lf 15503581351)) (node (lf 1925327) (lf 16577003528) (lf 1925327) (lf 1925327)) (node (lf 1639370194860933164) (lf 8707908112678497615880) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 14161207443) (lf 3342673) (lf 8707908145663846449220) (lf 14161207443)) (node (lf 132503030849681) (lf 1008893187614048286) (lf 132503030849681) (lf 132503030849681)) (node (lf 1108007568553853078) (lf 16577151002) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2007219) (lf 999876089399083020) (lf 2007219) (lf 2007219))) (node (node (lf 1269787) (lf 3359103) (lf 8781650099156684619868) (lf 1269787)) (node (lf 12953526441) (lf 131954818351128) (lf 12953526441) (lf 12953526441)) (node (lf 9371954918371161129118) (lf 1466448) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 17114816747) (lf 891794095449096212) (lf 17114816747) (lf 17114816747))) (node (node (lf 122608365609119) (lf 1116999920575774750) (lf 122608365609119) (lf 122608365609119)) (node (lf 11806492703664302850080) (lf 1080987068354265146) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 61029808365639) (lf 8191020976244990836744) (lf 61029808365639) (lf 61029808365639)) (node (lf 141304359002305) (lf 1062934181703188506) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 9740061028098481635332) (lf 3522863) (lf 8707755012281399296048) (lf 9740061028098481635332)) (node (lf 97318121824393) (lf 1135023667417153620) (lf 97318121824393) (lf 97318121824393)) (node (lf 22549364817) (lf 891789696731340812) (lf 22549364817) (lf 22549364817)) (node (lf 61030076833839) (lf 8781316788803793485836) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 99516339626131) (lf 3162463) (lf 140750776959046) (lf 99516339626131)) (node (lf 1482931) (lf 1008901983707070510) (lf 1482931) (lf 1482931)) (node (lf 16846151899) (lf 98417028759584) (lf 16846151899) (lf 16846151899)) (node (lf 8389566549) (lf 8560289126291302236172) (lf 8389566549) (lf 8389566549))) (node (node (lf 1286173) (lf 13423370384) (lf 1286173) (lf 1286173)) (node (lf 2056379) (lf 9372062967922403770396) (lf 2056379) (lf 2056379)) (node (lf 141302345490653) (lf 14764703795) (lf 141302345490653) (lf 141302345490653)) (node (lf 17249050875) (lf 127553281785876) (lf 17249050875) (lf 17249050875))) (node (node (lf 53328528777241) (lf 1144021519011135528) (lf 53328528777241) (lf 53328528777241)) (node (lf 1597507) (lf 131956429357152) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 7231844327605877866504) (lf 1908841) (lf 1908841)) (node (lf 9482770506747171700960) (lf 8707908122574102265882) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 900812294115631238) (lf 3522871) (lf 8781641067768174051376) (lf 900812294115631238)) (node (lf 15704998062) (lf 131956697751652) (lf 15704998062) (lf 15704998062)) (node (lf 1744981) (lf 1112477078823108628) (lf 1744981) (lf 1744981)) (node (lf 9372026984762366017742) (lf 87970325725196) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10671562903) (lf 3309929) (lf 15838576720) (lf 10671562903)) (node (lf 516119) (lf 1144019868133081152) (lf 516119) (lf 516119)) (node (lf 12839492374438441861148) (lf 12013928496) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 991351) (lf 8117261028144852451348) (lf 991351) (lf 991351))) (node (node (lf 121506840682651) (lf 878307490654584856) (lf 121506840682651) (lf 121506840682651)) (node (lf 1135012671697354908) (lf 131954818482216) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 1876069) (lf 999920075568562268) (lf 1876069) (lf 1876069)) (node (lf 70927023726687) (lf 720660608143589402) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 88521223381137) (lf 1008913530592428078) (lf 88521223381137) (lf 88521223381137)) (node (lf 1026932878649893058) (lf 1080987070099095636) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 136905372803301) (lf 8117450172732132589576) (lf 136905372803301) (lf 136905372803301)) (node (lf 3211529) (lf 8117450185926272122912) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 548871) (lf 3408153) (lf 130852622024736) (lf 548871)) (node (lf 1867944) (lf 1116999922454822970) (lf 1867944) (lf 1867944)) (node (lf 110514207752328) (lf 666607515064238088) (lf 110514207752328) (lf 110514207752328)) (node (lf 1941739) (lf 129751499767816) (lf 1941739) (lf 1941739))) (node (node (lf 97317584773257) (lf 3211591) (lf 129755526299716) (lf 97317584773257)) (node (lf 35737416622125) (lf 85771571003420) (lf 35737416622125) (lf 35737416622125)) (node (lf 1098999269653250196) (lf 1153057304226037780) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1153054011731804336) (lf 8707745985290935238668) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 84122774184073) (lf 3449251) (lf 127558247841886) (lf 84122774184073)) (node (lf 3825639449) (lf 131956697333860) (lf 3825639449) (lf 3825639449)) (node (lf 12913288357932669026390) (lf 1153057307447263300) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 1121531563521933496) (lf 8560081965106489327636) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 52229017165851) (lf 131954482839580) (lf 52229017165851) (lf 52229017165851)) (node (lf 17114325179) (lf 139654083887148) (lf 17114325179) (lf 17114325179)) (node (lf 16443580645) (lf 8559919828922833928200) (lf 16443580645) (lf 16443580645)) (node (lf 70927023841377) (lf 9445615755937240875034) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 2617319431) (lf 3391779) (lf 7305793455477668479024) (lf 2617319431)) (node (lf 26940786663433) (lf 123158725681248) (lf 26940786663433) (lf 26940786663433)) (node (lf 1053962173398220994) (lf 999873890375589896) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 139104127639781) (lf 9445795890026731372552) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 46730922074131) (lf 3539285) (lf 9445804930211334963268) (lf 46730922074131)) (node (lf 132504104607889) (lf 1134993977180651550) (lf 132504104607889) (lf 132504104607889)) (node (lf 6241869907) (lf 1112511164086730778) (lf 6241869907) (lf 6241869907)) (node (lf 2056419) (lf 1152998479011381260) (lf 2056419) (lf 2056419))) (node (node (lf 10404224882845128286226) (lf 3506559) (lf 8781713149551467921500) (lf 10404224882845128286226)) (node (lf 16711622825) (lf 7822176177757792567324) (lf 16711622825) (lf 16711622825)) (node (lf 53332690051153) (lf 120954265763920) (lf 53332690051153) (lf 53332690051153)) (node (lf 9372081034554964132026) (lf 8707754996888236507156) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8191210140627843104918) (lf 878297596123529256) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691323553) (lf 1135017070146060352) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608643271) (lf 5903651732698609958920) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304358904033) (lf 122056126218266) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1188972293469052932) (lf 3326257) (lf 999895880608383024) (lf 1188972293469052932)) (node (lf 15637815465) (lf 131955758227542) (lf 15637815465) (lf 15637815465)) (node (lf 22549364817) (lf 12013633548) (lf 22549364817) (lf 22549364817)) (node (lf 1648378493627318318) (lf 7231817308207136849932) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 117110136316053) (lf 3375457) (lf 9445723866517553774662) (lf 117110136316053)) (node (lf 1387139475112869908) (lf 131953476108340) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 9224371956933029675162) (lf 16577200160) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 7852433461) (lf 8707908114877520871436) (lf 7852433461) (lf 7852433461))) (node (node (lf 15944730714125) (lf 123158389719136) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953542837) (lf 131954818400286) (lf 12953542837) (lf 12953542837)) (node (lf 140752589668572) (lf 14898937907) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304224719085) (lf 8191345242015231868948) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10625756967207516225564) (lf 116561319460908) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 811075) (lf 1035953272043389028) (lf 811075) (lf 811075)) (node (lf 66527500738601) (lf 8191075019440519381000) (lf 66527500738601) (lf 66527500738601)) (node (lf 9482770504547611443392) (lf 7231916398394055458848) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 147336437276676) (lf 3506491) (lf 891820483728162884) (lf 147336437276676)) (node (lf 3288719399) (lf 131956831969382) (lf 3288719399) (lf 3288719399)) (node (lf 64327672045589) (lf 882786898811584532) (lf 64327672045589) (lf 64327672045589)) (node (lf 9372026984762097385646) (lf 8707583855704349605900) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14429642899) (lf 3342701) (lf 1044956066809086032) (lf 14429642899)) (node (lf 1564857) (lf 126457260146790) (lf 1564857) (lf 1564857)) (node (lf 123709890928797) (lf 990888683031461936) (lf 123709890928797) (lf 123709890928797)) (node (lf 2040055) (lf 8781343814799604269076) (lf 2040055) (lf 2040055))) (node (node (lf 10537361549) (lf 1026927927625547800) (lf 10537361549) (lf 10537361549)) (node (lf 4362592315) (lf 9298167911833444024360) (lf 4362592315) (lf 4362592315)) (node (lf 59930430971973) (lf 1062977062656868403) (lf 59930430971973) (lf 59930430971973)) (node (lf 115457138711704186634747966) (lf 7231916395095520575514) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 123705863938193) (lf 1116999921649516590) (lf 123705863938193) (lf 123705863938193)) (node (lf 1468229559387742274) (lf 1117024664016584800) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 136904835899561) (lf 8781532959386884407304) (lf 136904835899561) (lf 136904835899561)) (node (lf 3195149) (lf 8781532972581023940640) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1597575) (lf 3162395) (lf 8707854082677108604960) (lf 1597575)) (node (lf 2751782947) (lf 963877535526600768) (lf 2751782947) (lf 2751782947)) (node (lf 876635) (lf 720650710592782344) (lf 876635) (lf 876635)) (node (lf 1925347) (lf 8560280116893024223240) (lf 1925347) (lf 1925347))) (node (node (lf 96767761850504) (lf 3260747) (lf 8560280149878373056580) (lf 96767761850504)) (node (lf 1369129474381430828) (lf 1008892088102420508) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 12618104419007622332438) (lf 1112496870435356698) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 958547) (lf 108861046964236) (lf 958547) (lf 958547))) (node (node (lf 101715094446217) (lf 3187075) (lf 129757942218856) (lf 101715094446217)) (node (lf 8120705081) (lf 136355549151352) (lf 8120705081) (lf 8120705081)) (node (lf 140202833862871) (lf 13289021510) (lf 140202833862871) (lf 140202833862871)) (node (lf 8389615723) (lf 882786896194338836) (lf 8389615723) (lf 8389615723))) (node (node (lf 2080595991) (lf 878294296917508126) (lf 2080595991) (lf 2080595991)) (node (lf 9371810785588751483038) (lf 1080966176827719726) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15906676933) (lf 5682263782215928414216) (lf 15906676933) (lf 15906676933)) (node (lf 70927023611969) (lf 8191246166121964421146) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 581639) (lf 3408169) (lf 8191237171017337569328) (lf 581639)) (node (lf 57728185999369) (lf 136352865214584) (lf 57728185999369) (lf 57728185999369)) (node (lf 15906611405) (lf 1112519958971924488) (lf 15906611405) (lf 15906611405)) (node (lf 139104127590605) (lf 7231790286609372577804) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 46732801187861) (lf 3473751) (lf 1062958370958999622) (lf 46732801187861)) (node (lf 1080969475564880016) (lf 131952670801960) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 6376087579) (lf 1112519960179884058) (lf 6376087579) (lf 6376087579)) (node (lf 1728691) (lf 129751768203276) (lf 1728691) (lf 1728691))) (node (node (lf 10404369013426501148690) (lf 107212988088350) (lf 8781713150650979549278) (lf 10404369013426501148690)) (node (lf 1414164371814629402) (lf 7822284264148849655836) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332689952801) (lf 127550328799283) (lf 53332689952801) (lf 53332689952801)) (node (lf 70926889492573) (lf 990873288056635412) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1318945) (lf 109964250382376) (lf 1318945) (lf 1318945)) (node (lf 17248559289) (lf 9298167925027583557696) (lf 17248559289) (lf 17248559289)) (node (lf 131407143526599) (lf 84671522357256) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304224751841) (lf 140747824168986) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 110511187370119) (lf 3473717) (lf 122057602613296) (lf 110511187370119)) (node (lf 101716705222793) (lf 1026943873429831776) (lf 101716705222793) (lf 101716705222793)) (node (lf 6107619411) (lf 1112511163147206668) (lf 6107619411) (lf 6107619411)) (node (lf 140203907735787) (lf 8117261023746805940236) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 954862087250813074) (lf 3375461) (lf 8707908146763358076998) (lf 954862087250813074)) (node (lf 12416622741) (lf 131953878761530) (lf 12416622741) (lf 12416622741)) (node (lf 51133398294557) (lf 1044923082466983968) (lf 51133398294557) (lf 51133398294557)) (node (lf 16712114357) (lf 9445795892225754628108) (lf 16712114357) (lf 16712114357))) (node (node (lf 51129505521685) (lf 16107724944) (lf 51129505521685) (lf 51129505521685)) (node (lf 16980074677) (lf 9371954882630858309662) (lf 16980074677) (lf 16980074677)) (node (lf 140752589652128) (lf 15838576691) (lf 140752589652128) (lf 140752589652128)) (node (lf 17249050861) (lf 9445723839029763080212) (lf 17249050861) (lf 17249050861))) (node (node (lf 106113677910173) (lf 16107724844) (lf 106113677910173) (lf 106113677910173)) (node (lf 1859779) (lf 131956832010342) (lf 1859779) (lf 1859779)) (node (lf 128108608659657) (lf 792708306576998408) (lf 128108608659657) (lf 128108608659657)) (node (lf 3227907) (lf 8117360113933724549152) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10470162573) (lf 3408193) (lf 8560181070686570725444) (lf 10470162573)) (node (lf 7449600047) (lf 136355549569144) (lf 7449600047) (lf 7449600047)) (node (lf 121510330785989) (lf 1112497969544347668) (lf 121510330785989) (lf 121510330785989)) (node (lf 132507192107185) (lf 7305703363693911605260) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7895918115861830975622) (lf 3309935) (lf 1062971565098647632) (lf 7895918115861830975622)) (node (lf 1564851) (lf 139651399680126) (lf 1564851) (lf 1564851)) (node (lf 8265136760400524181660) (lf 107757508788275) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 2039929) (lf 720657309608706068) (lf 2039929) (lf 2039929))) (node (node (lf 10805813397) (lf 1135014318682636312) (lf 10805813397) (lf 10805813397)) (node (lf 4228341807) (lf 131953475354668) (lf 4228341807) (lf 4228341807)) (node (lf 13134568226422340206660) (lf 1071984262649856104) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 141304358887647) (lf 8191147086930162090010) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 123708011454617) (lf 954870335466537012) (lf 123708011454617) (lf 123708011454617)) (node (lf 127008023060679) (lf 9372063005305799114848) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789159081) (lf 8707754990291166740488) (lf 132506789159081) (lf 132506789159081)) (node (lf 3326221) (lf 9445624766435030515744) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1409359877) (lf 3326235) (lf 8707863089876363362336) (lf 1409359877)) (node (lf 6912598055) (lf 131954280783936) (lf 6912598055) (lf 6912598055)) (node (lf 1794253) (lf 74774777298952) (lf 1794253) (lf 1794253)) (node (lf 59930565189677) (lf 8560289124092278980616) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 10134659219) (lf 3211601) (lf 8560289157077627813956) (lf 10134659219)) (node (lf 97318524493969) (lf 1134992877669023772) (lf 97318524493969) (lf 97318524493969)) (node (lf 122609976533143) (lf 98416626106394) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023669) (lf 8781541968785162420236) (lf 2023669) (lf 2023669))) (node (node (lf 828750302635278484) (lf 3416479) (lf 140753327095916) (lf 828750302635278484)) (node (lf 12953526453) (lf 1144050654458658936) (lf 12953526453) (lf 12953526453)) (node (lf 140202699579551) (lf 1112511167039520838) (lf 140202699579551) (lf 140202699579551)) (node (lf 8523833403) (lf 8560172037099036901396) (lf 8523833403) (lf 8523833403))) (node (node (lf 88521357615255) (lf 963877533244899358) (lf 88521357615255) (lf 88521357615255)) (node (lf 11806492703664705568816) (lf 1080987067548958766) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 61029942616163) (lf 7305577260705321746440) (lf 61029942616163) (lf 61029942616163)) (node (lf 70926620958785) (lf 10335420442) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 13355901063) (lf 3440941) (lf 108863462883376) (lf 13355901063)) (node (lf 89464347826477860678582280) (lf 1026937276360065108) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14966972615) (lf 1112473779751305228) (lf 14966972615) (lf 14966972615)) (node (lf 1135039063399416012) (lf 8117234002149041668108) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 83418980840616371454885892) (lf 3195229) (lf 122059079008326) (lf 83418980840616371454885892)) (node (lf 434227) (lf 16107307052) (lf 434227) (lf 434227)) (node (lf 14832853203) (lf 882793495881351200) (lf 14832853203) (lf 14832853203)) (node (lf 8121131109) (lf 8560280119092047478796) (lf 8121131109) (lf 8121131109))) (node (node (lf 981871590655615122) (lf 107214464483380) (lf 9445795942803289505896) (lf 981871590655615122)) (node (lf 1564859) (lf 1080980469271134236) (lf 1564859) (lf 1564859)) (node (lf 70925010313249) (lf 135805524607056) (lf 70925010313249) (lf 70925010313249)) (node (lf 14020102025499227553884) (lf 1071938082557263892) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 35736342749209) (lf 1035935127954047016) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115288670369) (lf 1144046259633373248) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076870068535266394278) (lf 8707556831907562078216) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141303956250849) (lf 9445723842328297963546) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 110512261177481) (lf 3408183) (lf 140749300564016) (lf 110512261177481)) (node (lf 1523886) (lf 1117015865977405536) (lf 1523886) (lf 1523886)) (node (lf 14698602707) (lf 1112518859728715788) (lf 14698602707) (lf 14698602707)) (node (lf 140203907735727) (lf 8781343810401557757964) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 2080579607) (lf 3359079) (lf 9445795924111591833670) (lf 2080579607)) (node (lf 16443154581) (lf 1008911879311720512) (lf 16443154581) (lf 16443154581)) (node (lf 68725987057693) (lf 1153009474127978528) (lf 68725987057693) (lf 68725987057693)) (node (lf 16443547861) (lf 7231817312605183361044) (lf 16443547861) (lf 16443547861))) (node (node (lf 10478164982626875817996) (lf 878287699444989976) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 16980123805) (lf 9371810772940340330536) (lf 16980123805) (lf 16980123805)) (node (lf 15504023779) (lf 15972810803) (lf 15504023779) (lf 15504023779)) (node (lf 16980549853) (lf 8781695095570539806740) (lf 16980549853) (lf 16980549853))) (node (node (lf 123705863954585) (lf 878300895061114926) (lf 123705863954585) (lf 123705863954585)) (node (lf 1459221259480481796) (lf 138554572865660) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 132506789404841) (lf 8707655911099364409352) (lf 132506789404841) (lf 132506789404841)) (node (lf 3514795) (lf 8781442900588476366880) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13691486349) (lf 3547567) (lf 990899676335702084) (lf 13691486349)) (node (lf 16040468655) (lf 1144050657881211000) (lf 16040468655) (lf 16040468655)) (node (lf 121510330671253) (lf 9933086740) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303419347177) (lf 8560081960708442816524) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 31337759285257) (lf 3391859) (lf 1071984262045827152) (lf 31337759285257)) (node (lf 1564823) (lf 1008923973939626070) (lf 1564823) (lf 1564823)) (node (lf 9298167940976408625308) (lf 13154803780) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 13872528070710259515448) (lf 8707583860102396117012) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14832378013) (lf 107212853051420) (lf 14832378013) (lf 14832378013)) (node (lf 8523341871) (lf 1144019866924613676) (lf 8523341871) (lf 8523341871)) (node (lf 15638241507) (lf 5903588682303826657288) (lf 15638241507) (lf 15638241507)) (node (lf 140203773386943) (lf 7305793443383040573466) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8265006124671624773784) (lf 1116999922052169780) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8486430125394151096454) (lf 1144052859924365436) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150634525732254580904) (lf 999873890375827464) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3260687) (lf 1044923081460154400) (lf 3260687) (lf 3260687)))))) (node (node (node (node (node (lf 155653) (lf 3277077) (lf 122056528871456) (lf 155653)) (node (lf 15369412777) (lf 954870335869190202) (lf 15369412777) (lf 15369412777)) (node (lf 128106595147913) (lf 806221308240166920) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040960235) (lf 120955406614536) (lf 16040960235) (lf 16040960235))) (node (node (lf 88520417976457) (lf 3293509) (lf 120959433146436) (lf 88520417976457)) (node (lf 1071961176731410598) (lf 131951597060120) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1098999269653364884) (lf 1112516661242298388) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9445818464107210014896) (lf 8117450174931155845132) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10330428900450345598984) (lf 3375481) (lf 129757136912476) (lf 10330428900450345598984)) (node (lf 9076653869361316282518) (lf 1117015862554853472) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 52232909938719) (lf 1044942877702815812) (lf 52232909938719) (lf 52232909938719)) (node (lf 1153058410315284712) (lf 792714903646765076) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 8117288054694580748428) (lf 954870333855924252) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 17114341567) (lf 131956428505132) (lf 17114341567) (lf 17114341567)) (node (lf 130307766132933) (lf 76974940848136) (lf 130307766132933) (lf 130307766132933)) (node (lf 9408965512754617893054) (lf 8560172040397571784730) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1105927) (lf 3178785) (lf 9445777888822361391136) (lf 1105927)) (node (lf 15503515783) (lf 1144021520621748288) (lf 15503515783) (lf 15503515783)) (node (lf 1794243) (lf 990866690986631176) (lf 1794243) (lf 1794243)) (node (lf 1639378441399517228) (lf 8781695088973470040072) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 14161240211) (lf 3391829) (lf 8781695121958818873412) (lf 14161240211)) (node (lf 106114751733905) (lf 1026907586123563038) (lf 106114751733905) (lf 106114751733905)) (node (lf 9076798001593970114710) (lf 990876586591281178) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056439) (lf 1044912086343876620) (lf 2056439) (lf 2056439))) (node (node (lf 32437673631771) (lf 3383707) (lf 9445732885811436437596) (lf 32437673631771)) (node (lf 12953526425) (lf 1080987066072563736) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918370892693662) (lf 974928) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 17114816731) (lf 108861583835156) (lf 17114816731) (lf 17114816731))) (node (node (lf 122608365592731) (lf 1135014319085289502) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953575601) (lf 1008916280579457088) (lf 12953575601) (lf 12953575601)) (node (lf 108203214782563847118798886) (lf 8559955857719852957704) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304358969585) (lf 1071941381092147226) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1188963496369373188) (lf 3178801) (lf 8781541988576371720240) (lf 1188963496369373188)) (node (lf 128104447402121) (lf 1144030866671910996) (lf 128104447402121) (lf 128104447402121)) (node (lf 22549364817) (lf 891789700019830796) (lf 22549364817) (lf 22549364817)) (node (lf 69826438324271) (lf 9445399575458545303564) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 117108525670547) (lf 3277151) (lf 8191345269503022563398) (lf 117108525670547)) (node (lf 1532083) (lf 131953073455150) (lf 1532083) (lf 1532083)) (node (lf 14967070875) (lf 135800424103968) (lf 14967070875) (lf 14967070875)) (node (lf 8389566517) (lf 8707863078881247084556) (lf 8389566517) (lf 8389566517))) (node (node (lf 18143888236565) (lf 116561319952468) (lf 18143888236565) (lf 18143888236565)) (node (lf 16845856923) (lf 1080956280149180446) (lf 16845856923) (lf 16845856923)) (node (lf 123710025212065) (lf 14765416540) (lf 123710025212065) (lf 123710025212065)) (node (lf 139105067180253) (lf 129752305074196) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 53330676293661) (lf 107214463729708) (lf 53330676293661) (lf 53330676293661)) (node (lf 565315) (lf 1117015866312949856) (lf 565315) (lf 565315)) (node (lf 66527500755045) (lf 720650712538939400) (lf 66527500755045) (lf 66527500755045)) (node (lf 9482770506747171700928) (lf 8781695098869074690074) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 900812294652502150) (lf 3359035) (lf 8560289146082511536176) (lf 900812294652502150)) (node (lf 59926672416781) (lf 1117018065000661092) (lf 59926672416781) (lf 59926672416781)) (node (lf 51132995625029) (lf 792714901700608020) (lf 51132995625029) (lf 51132995625029)) (node (lf 9372026984762366017710) (lf 8117288045344570212364) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10268893319) (lf 3178861) (lf 15972810832) (lf 10268893319)) (node (lf 974887) (lf 116561655496788) (lf 974887) (lf 974887)) (node (lf 12839492372788973043740) (lf 11812134960) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1040503) (lf 8191048004439824875540) (lf 1040503) (lf 1040503))) (node (node (lf 86322065875085) (lf 109964250251288) (lf 86322065875085) (lf 86322065875085)) (node (lf 138551351525532) (lf 1117002670025932840) (lf 138551351525532) (lf 138551351525532)) (node (lf 57731139264581) (lf 1112518865097424988) (lf 57731139264581) (lf 57731139264581)) (node (lf 70927023726655) (lf 87971265249306) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 106113677893785) (lf 1026927929101942830) (lf 106113677893785) (lf 106113677893785)) (node (lf 1026937276696404162) (lf 1135039061720793172) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 132506789388489) (lf 8191237149027105013768) (lf 132506789388489) (lf 132506789388489)) (node (lf 3227913) (lf 8191237162221244547104) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548883) (lf 3424537) (lf 140748226822176) (lf 548883)) (node (lf 15302295720) (lf 1135014320964337722) (lf 15302295720) (lf 15302295720)) (node (lf 1044945627757707400) (lf 806225706286743560) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943843) (lf 130851011411976) (lf 16040943843) (lf 16040943843))) (node (node (lf 87970662154376) (lf 3227975) (lf 130855037943876) (lf 87970662154376)) (node (lf 35737416622121) (lf 864776900026302492) (lf 35737416622121) (lf 35737416622121)) (node (lf 1761367) (lf 792718200235491354) (lf 1761367) (lf 1761367)) (node (lf 1153054011597586608) (lf 8781532961585907662860) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 88520954929289) (lf 3473785) (lf 129757271130206) (lf 88520954929289)) (node (lf 8120639541) (lf 1117018061578109028) (lf 8120639541) (lf 8120639541)) (node (lf 12913153249393756520478) (lf 108857020432435) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 1153058410315186360) (lf 8707655917696434176020) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 2214846487) (lf 1116999920441557020) (lf 2214846487) (lf 2214846487)) (node (lf 12819226783) (lf 1135043453861691436) (lf 12819226783) (lf 12819226783)) (node (lf 15638241477) (lf 8707493781512778776584) (lf 15638241477) (lf 15638241477)) (node (lf 70927023841345) (lf 891797393983979546) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 4764803079) (lf 3457315) (lf 882802289357127728) (lf 4764803079)) (node (lf 57727112241161) (lf 125357748936804) (lf 57727112241161) (lf 57727112241161)) (node (lf 14832738501) (lf 1112511162878771208) (lf 14832738501) (lf 14832738501)) (node (lf 139104396091621) (lf 5682263784414951669772) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 29139004497941) (lf 3359063) (lf 13288210502) (lf 29139004497941)) (node (lf 864788446912512144) (lf 1144001176435408926) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 8255152219) (lf 1044919782925033498) (lf 8255152219) (lf 8255152219)) (node (lf 2056403) (lf 120955675049996) (lf 2056403) (lf 2056403))) (node (node (lf 10404368998033204142098) (lf 3539327) (lf 9445795936206219739228) (lf 10404368998033204142098)) (node (lf 16711622809) (lf 1080956280014962716) (lf 16711622809) (lf 16711622809)) (node (lf 70925010329693) (lf 135804450734160) (lf 70925010329693) (lf 70925010329693)) (node (lf 2072701) (lf 8781541973183208931348) (lf 2072701) (lf 2072701))) (node (node (lf 999903581619609754) (lf 878300894658461736) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 141300197744801) (lf 1144024269400817728) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407277777095) (lf 6493947543058389352456) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304358904001) (lf 127553684439066) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 84122371432583) (lf 3375413) (lf 1044931877553176624) (lf 84122371432583)) (node (lf 12416524425) (lf 1117010368419266646) (lf 12416524425) (lf 12416524425)) (node (lf 1728595) (lf 16577036300) (lf 1728595) (lf 1728595)) (node (lf 1648386740300103726) (lf 7305604284502109274124) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 117110136348821) (lf 3490145) (lf 8560289158177139441734) (lf 117110136348821)) (node (lf 1387172460663054386) (lf 109963646206010) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 1810525) (lf 990879885126164512) (lf 1810525) (lf 1810525)) (node (lf 16980582645) (lf 8781695091172493295628) (lf 16980582645) (lf 16980582645))) (node (node (lf 51129237069845) (lf 125357412974692) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953542813) (lf 1080987066475216926) (lf 12953542813) (lf 12953542813)) (node (lf 123709958095008) (lf 16577708126) (lf 123709958095008) (lf 123709958095008)) (node (lf 141304224719069) (lf 8560280123490093989908) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10625756967207516225560) (lf 117660831105068) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1614019) (lf 131956697792612) (lf 1614019) (lf 1614019)) (node (lf 1621361843598295080) (lf 8560009900915381501960) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 9482761497348356702400) (lf 7305703374689027883040) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 147337511018500) (lf 3522875) (lf 108864805060676) (lf 147337511018500)) (node (lf 4228259887) (lf 1117019164512288870) (lf 4228259887) (lf 4228259887)) (node (lf 12544308438262509879364) (lf 1112496870032703508) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9372022478413690945710) (lf 8781370831999322030092) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10671546503) (lf 3162479) (lf 1062970465587003472) (lf 10671546503)) (node (lf 1515687) (lf 16107765904) (lf 1515687) (lf 1515687)) (node (lf 139103322218653) (lf 891820483057057843) (lf 139103322218653) (lf 139103322218653)) (node (lf 2089207) (lf 9445426601454356086804) (lf 2089207) (lf 2089207))) (node (node (lf 121506572230797) (lf 1035935126880305176) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362592303) (lf 9298275998224501112872) (lf 4362592303) (lf 4362592303)) (node (lf 64328745918533) (lf 1062977067421630568) (lf 64328745918533) (lf 64328745918533)) (node (lf 115457138711704186634616894) (lf 7305703371390492999706) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 123708011454621) (lf 1135014320159031342) (lf 123708011454621) (lf 123708011454621)) (node (lf 1468220762288046086) (lf 1135039062526099552) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 128108474212521) (lf 9445615746041636225032) (lf 128108474212521) (lf 128108474212521)) (node (lf 3244301) (lf 891800692518862880) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597587) (lf 3195163) (lf 8781641058972081029152) (lf 1597587)) (node (lf 3154452519) (lf 1008913531800387648) (lf 3154452519) (lf 3154452519)) (node (lf 181426532859970) (lf 882803942382665736) (lf 181426532859970) (lf 181426532859970)) (node (lf 2056427) (lf 8707854069482969071624) (lf 2056427) (lf 2056427))) (node (node (lf 792721505079361672) (lf 3293515) (lf 8707854102468317904964) (lf 792721505079361672)) (node (lf 1369129474381430824) (lf 1026906486611935260) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 122609976631495) (lf 891797393312735258) (lf 122609976631495) (lf 122609976631495)) (node (lf 1007715) (lf 8117459182130410602508) (lf 1007715) (lf 1007715))) (node (node (lf 101715631349897) (lf 3219847) (lf 130857453863016) (lf 101715631349897)) (node (lf 3825541145) (lf 138554572406908) (lf 3825541145) (lf 3825541145)) (node (lf 123710025162911) (lf 16577511494) (lf 123710025162911) (lf 123710025162911)) (node (lf 8389615707) (lf 107762072190996) (lf 8389615707) (lf 8389615707))) (node (node (lf 6375596059) (lf 107212987269150) (lf 6375596059) (lf 6375596059)) (node (lf 1581121) (lf 131954818531374) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 5903624711100845686792) (lf 16443547845) (lf 16443547845)) (node (lf 70926889590881) (lf 8560181047596826542106) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 10134560903) (lf 3424553) (lf 8560172052492199690288) (lf 10134560903)) (node (lf 10920940896786848227366) (lf 138551888470140) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 14832738445) (lf 1112470481216372748) (lf 14832738445) (lf 14832738445)) (node (lf 9298240007368016167116) (lf 7305577262904345001996) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 83417800140907063963435012) (lf 3490135) (lf 1071965570347958342) (lf 83417800140907063963435012)) (node (lf 8855301943827497287824) (lf 13422952492) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 6107586587) (lf 1112485875721568288) (lf 6107586587) (lf 6107586587)) (node (lf 9224480056518695862450) (lf 130851279847436) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 102815008792731) (lf 107213659177000) (lf 9445795937305731367006) (lf 102815008792731)) (node (lf 1414197357364863026) (lf 1080969474154692636) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 70925010329633) (lf 127551335628880) (lf 70925010329633) (lf 70925010329633)) (node (lf 68727329366109) (lf 999880487445594132) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 18144022470681) (lf 963877533915988008) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953460897) (lf 9371954901322555981888) (lf 12953460897) (lf 12953460897)) (node (lf 127008828350631) (lf 8117261021547782684680) (lf 127008828350631) (lf 127008828350631)) (node (lf 141304224751809) (lf 8191345245313766752282) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 110512261111943) (lf 3506485) (lf 127555160834096) (lf 110512261111943)) (node (lf 128104984289417) (lf 1035951072684589152) (lf 128104984289417) (lf 128104984289417)) (node (lf 14430150867) (lf 1044912086343639052) (lf 14430150867) (lf 14430150867)) (node (lf 140203907735783) (lf 8191048000041778364428) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 954862087519248530) (lf 3391845) (lf 8781695123058330501190) (lf 954862087519248530)) (node (lf 16443187381) (lf 1116994971833925690) (lf 16443187381) (lf 16443187381)) (node (lf 68725718605853) (lf 1112518861070893088) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980549861) (lf 9445804899425009385484) (lf 16980549861) (lf 16980549861))) (node (node (lf 51129505521677) (lf 136352529252472) (lf 51129505521677) (lf 51129505521677)) (node (lf 16980074653) (lf 131952669982760) (lf 16980074653) (lf 16980074653)) (node (lf 6913040483) (lf 15839158380) (lf 6913040483) (lf 6913040483)) (node (lf 17249050845) (lf 8707863083279293595668) (lf 17249050845) (lf 17249050845))) (node (node (lf 123705863954589) (lf 136352529055788) (lf 123705863954589) (lf 123705863954589)) (node (lf 1613893) (lf 1117019164847833190) (lf 1613893) (lf 1613893)) (node (lf 128108608659625) (lf 96766150443016) (lf 128108608659625) (lf 128108608659625)) (node (lf 3252619) (lf 8191147090228696973344) (lf 3252619) (lf 3252619)))) (node (node (node (lf 112160656195725) (lf 3440961) (lf 8781541999571487998020) (lf 112160656195725)) (node (lf 11142328850567662002214) (lf 138554572824700) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 121510330785941) (lf 81369229582356) (lf 121510330785941) (lf 121510330785941)) (node (lf 141303419363561) (lf 96766418878476) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1253401) (lf 3342703) (lf 1071978764487606352) (lf 1253401)) (node (lf 1466535) (lf 1008922874427998292) (lf 1466535) (lf 1466535)) (node (lf 9298167940976811344028) (lf 107760126132292) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70926621024313) (lf 87970862596116) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 121506840682645) (lf 1144021517937393688) (lf 121506840682645) (lf 121506840682645)) (node (lf 4228341791) (lf 131954280759340) (lf 4228341791) (lf 4228341791)) (node (lf 13134604255219359170628) (lf 1153057310131617900) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 141304358887615) (lf 8560081968405024210970) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 123708011454609) (lf 1026927929504596020) (lf 123708011454609) (lf 123708011454609)) (node (lf 127008023044231) (lf 9372081019704308629600) (lf 127008023044231) (lf 127008023044231)) (node (lf 136904835670185) (lf 9445624753240890982408) (lf 136904835670185) (lf 136904835670185)) (node (lf 3162383) (lf 10738073632) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 4630585349) (lf 3490077) (lf 8781650066171335786528) (lf 4630585349)) (node (lf 11745435815) (lf 131954483134528) (lf 11745435815) (lf 11745435815)) (node (lf 1925325) (lf 9127223304) (lf 1925325) (lf 1925325)) (node (lf 68726792478765) (lf 8707863076682223829000) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10403094675) (lf 3244369) (lf 8707863109667572662340) (lf 10403094675)) (node (lf 132503030849705) (lf 1144000076923781148) (lf 132503030849705) (lf 132503030849705)) (node (lf 1108007568553951430) (lf 135800021450778) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056437) (lf 9445624755439914237964) (lf 2056437) (lf 2056437))) (node (node (lf 828746454143238280) (lf 3441021) (lf 140753461313646) (lf 828746454143238280)) (node (lf 12416622761) (lf 1144052853481914492) (lf 12416622761) (lf 12416622761)) (node (lf 9371954918371161194702) (lf 1153030364848504883) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 17114833147) (lf 8707745989688981749780) (lf 17114833147) (lf 17114833147))) (node (node (lf 105014166282395) (lf 1008913529518686238) (lf 105014166282395) (lf 105014166282395)) (node (lf 11806492703664705568800) (lf 1144024268595511348) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 57731273482311) (lf 666607517010395144) (lf 57731273482311) (lf 57731273482311)) (node (lf 141304359002361) (lf 990876586591518746) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 13356032135) (lf 3440943) (lf 8117459201921619902512) (lf 13356032135)) (node (lf 11879653543) (lf 1035944475614822484) (lf 11879653543) (lf 11879653543)) (node (lf 16040714439) (lf 720652909616037900) (lf 16040714439) (lf 16040714439)) (node (lf 1135037413930598604) (lf 8191020978444014092300) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 83418980840616371656237060) (lf 3244381) (lf 127556637229126) (lf 83418980840616371656237060)) (node (lf 483379) (lf 136349106503724) (lf 483379) (lf 483379)) (node (lf 16846135515) (lf 1112496870838009888) (lf 16846135515) (lf 16846135515)) (node (lf 8121131093) (lf 8707854071681992327180) (lf 8121131093) (lf 8121131093))) (node (node (lf 981886983952629915) (lf 107214867136570) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325083) (lf 1080987066340999196) (lf 12819325083) (lf 12819325083)) (node (lf 70925010214945) (lf 135805658841168) (lf 70925010214945) (lf 70925010214945)) (node (lf 14020102025498824900700) (lf 1153002877057892372) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 53328528793625) (lf 131954482937896) (lf 53328528793625) (lf 53328528793625)) (node (lf 141300197695649) (lf 9298276011418640646208) (lf 141300197695649) (lf 141300197695649)) (node (lf 9076843046387410583718) (lf 8781343808202534502408) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141303956250817) (lf 8560289133987883630618) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 110512261243017) (lf 3424567) (lf 8191345257408394657840) (lf 110512261243017)) (node (lf 1917102) (lf 1135030264486920288) (lf 1917102) (lf 1917102)) (node (lf 14430134419) (lf 1153019920293822476) (lf 14430134419) (lf 14430134419)) (node (lf 132507191861423) (lf 9445426597056309575692) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 5838675991) (lf 3408231) (lf 14764703824) (lf 5838675991)) (node (lf 516153) (lf 131954281414720) (lf 516153) (lf 516153)) (node (lf 68725718556701) (lf 1153057305031344160) (lf 68725718556701) (lf 68725718556701)) (node (lf 16443547829) (lf 7305604288900155785236) (lf 16443547829) (lf 16443547829))) (node (node (lf 88521223397525) (lf 878288798956634136) (lf 88521223397525) (lf 88521223397525)) (node (lf 16980025501) (lf 1008916278968844328) (lf 16980025501) (lf 16980025501)) (node (lf 15772459235) (lf 15973376110) (lf 15772459235) (lf 15772459235)) (node (lf 16980484317) (lf 8781713109969049321492) (lf 16980484317) (lf 16980484317))) (node (node (lf 106113677910161) (lf 878307492130979886) (lf 106113677910161) (lf 106113677910161)) (node (lf 11953940565910645915652) (lf 139654084493438) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136904835915977) (lf 7305793433487435923464) (lf 136904835915977) (lf 136904835915977)) (node (lf 3547567) (lf 7305793446681575456800) (lf 3547567) (lf 3547567)))) (node (node (node (lf 148437157003270) (lf 3178821) (lf 999906875724660804) (lf 148437157003270)) (node (lf 131403519221927) (lf 1144052856904466556) (lf 131403519221927) (lf 131403519221927)) (node (lf 134705007206549) (lf 16577101844) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507057856689) (lf 8707655913298387664908) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 31338296188937) (lf 3424627) (lf 1071986461069115472) (lf 31338296188937)) (node (lf 2023615) (lf 1026938372449140822) (lf 2023615) (lf 2023615)) (node (lf 1826911) (lf 13154312260) (lf 1826911) (lf 1826911)) (node (lf 13872496543863466164280) (lf 8781370836397368541204) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10537312397) (lf 878300893853155356) (lf 10537312397) (lf 10537312397)) (node (lf 8523341855) (lf 16107765804) (lf 8523341855) (lf 8523341855)) (node (lf 130307497681093) (lf 6493884492663606050824) (lf 130307497681093) (lf 130307497681093)) (node (lf 9445881521099734106334) (lf 882790194729222170) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8265006124671624773776) (lf 1135014320561684532) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8486466154191170060422) (lf 2023475) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150666052578913616040) (lf 1044909887320621064) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3293455) (lf 1062937480238071840) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 548869) (lf 3326229) (lf 127554087092256) (lf 548869)) (node (lf 1474728) (lf 1008913531397734458) (lf 1474728) (lf 1474728)) (node (lf 128106595131529) (lf 630578722608611336) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726115) (lf 122054918258696) (lf 15906726115) (lf 15906726115))) (node (node (lf 97316510998665) (lf 3342661) (lf 122058944790596) (lf 97316510998665)) (node (lf 1450033) (lf 711654512695427100) (lf 1450033) (lf 1450033)) (node (lf 1098995421161226388) (lf 1062930883168067604) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1085498367919587504) (lf 8191237151226128269324) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10330428900450345582600) (lf 3408249) (lf 130856648556636) (lf 10330428900450345582600)) (node (lf 4362543157) (lf 1135030261064368224) (lf 4362543157) (lf 4362543157)) (node (lf 69825364451359) (lf 1112516664463523908) (lf 69825364451359) (lf 69825364451359)) (node (lf 9445854497302812360888) (lf 96766955749396) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1302559) (lf 963877533110681628) (lf 1302559) (lf 1302559)) (node (lf 12819325103) (lf 136355548954668) (lf 12819325103) (lf 12819325103)) (node (lf 15906709733) (lf 8117197971152999383048) (lf 15906709733) (lf 15906709733)) (node (lf 2105473) (lf 8707745992987516633114) (lf 2105473) (lf 2105473)))) (node (node (node (lf 73735) (lf 3277089) (lf 8781713116566119088160) (lf 73735)) (node (lf 1035923583082487942) (lf 116561655914580) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1925315) (lf 990890333439754248) (lf 1925315) (lf 1925315)) (node (lf 1639378441399468076) (lf 9445777875628221857800) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 7748434236364146507923) (lf 3424597) (lf 9445777908613570691140) (lf 7748434236364146507923)) (node (lf 132504104607913) (lf 131951999713310) (lf 132504104607913) (lf 132504104607913)) (node (lf 1794139) (lf 990890334647713818) (lf 1794139) (lf 1794139)) (node (lf 2023651) (lf 1062926485121794060) (lf 2023651) (lf 2023651))) (node (node (lf 50029859676187) (lf 3408255) (lf 8707908158857985982556) (lf 50029859676187)) (node (lf 16711688377) (lf 7822131141761518780444) (lf 16711688377) (lf 16711688377)) (node (lf 9371950412022486253726) (lf 2023504) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 17114816699) (lf 8117459186528457113620) (lf 17114816699) (lf 17114816699))) (node (node (lf 855771900802187414) (lf 1144021518340046878) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12953575585) (lf 131954818678848) (lf 12953575585) (lf 12953575585)) (node (lf 108203214755541699262988326) (lf 8707529810309797806088) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141304358969569) (lf 1153006175592775706) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1188972292462395396) (lf 3211569) (lf 11811815472) (lf 1188972292462395396)) (node (lf 12416589993) (lf 1008923977362178134) (lf 12416589993) (lf 12416589993)) (node (lf 2752593) (lf 1112497969007476748) (lf 2752593) (lf 2752593)) (node (lf 69826438291503) (lf 5903651734897633214476) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117110136283283) (lf 3318163) (lf 8560280150977884684358) (lf 117110136283283)) (node (lf 1466515) (lf 109963243552820) (lf 1466515) (lf 1466515)) (node (lf 14698569883) (lf 10737836064) (lf 14698569883) (lf 14698569883)) (node (lf 7852564565) (lf 8781650055176219508748) (lf 7852564565) (lf 7852564565))) (node (node (lf 18143888236557) (lf 117660831580246) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819325083) (lf 131951998894110) (lf 12819325083) (lf 12819325083)) (node (lf 141302345490593) (lf 14764925020) (lf 141302345490593) (lf 141302345490593)) (node (lf 16980599021) (lf 130851816718356) (lf 16980599021) (lf 16980599021))) (node (node (lf 53330676293657) (lf 107215269134380) (lf 53330676293657) (lf 53330676293657)) (node (lf 581699) (lf 1135030264822464608) (lf 581699) (lf 581699)) (node (lf 57731273498665) (lf 87970057289736) (lf 57731273498665) (lf 57731273498665)) (node (lf 9482770506747171569856) (lf 8781713113267584204826) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 900812294652559497) (lf 3391803) (lf 8781650074967428808752) (lf 900812294652559497)) (node (lf 164933992316973) (lf 1135032463510175844) (lf 164933992316973) (lf 164933992316973)) (node (lf 64327672045637) (lf 882786895388893204) (lf 64327672045637) (lf 64327672045637)) (node (lf 8855513644349823500462) (lf 8191075021639542636556) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14429659287) (lf 3195245) (lf 17180917840) (lf 14429659287)) (node (lf 93696104730989123072213014) (lf 123158725263456) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839492374438441811996) (lf 16577331248) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 974951) (lf 8559982885914686996500) (lf 974951) (lf 974951))) (node (node (lf 10537361557) (lf 954870333587488792) (lf 10537361557) (lf 10537361557)) (node (lf 138550948823196) (lf 1144024267790204968) (lf 138550948823196) (lf 138550948823196)) (node (lf 59930162520133) (lf 1153057309057876060) (lf 59930162520133) (lf 59930162520133)) (node (lf 69827243663455) (lf 8117288053041151606810) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 123705863938201) (lf 1035935128356700206) (lf 123705863938201) (lf 123705863938201)) (node (lf 1026937276964839618) (lf 1080987070233313366) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 132506789388457) (lf 8560172030501967134728) (lf 132506789388457) (lf 132506789388457)) (node (lf 3326217) (lf 8560172043696106668064) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 9518817198302440767492) (lf 3490073) (lf 8191345248612301635616) (lf 9518817198302440767492)) (node (lf 1867956) (lf 109964250579008) (lf 1867956) (lf 1867956)) (node (lf 127556839325832) (lf 693629112828510216) (lf 127556839325832) (lf 127556839325832)) (node (lf 16846282987) (lf 140746616209416) (lf 16846282987) (lf 16846282987))) (node (node (lf 96766755176584) (lf 3162443) (lf 140750642741316) (lf 96766755176584)) (node (lf 35737416605737) (lf 109961632940060) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232641470535) (lf 1112485875318915098) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007733) (lf 9445615748240659480588) (lf 1007733) (lf 1007733))) (node (node (lf 88520954912905) (lf 3506553) (lf 130856782774366) (lf 88520954912905)) (node (lf 4362543145) (lf 1135032460087623780) (lf 4362543145) (lf 4362543145)) (node (lf 12913288357932669026334) (lf 108859637760070) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 2056315) (lf 8781442893991406600212) (lf 2056315) (lf 2056315))) (node (node (lf 4228128799) (lf 1135014318951071772) (lf 4228128799) (lf 4228128799)) (node (lf 17114325167) (lf 1144050653250650156) (lf 17114325167) (lf 17114325167)) (node (lf 134706081079493) (lf 8781280757807751200776) (lf 134706081079493) (lf 134706081079493)) (node (lf 70927023808609) (lf 108861986488346) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 188423) (lf 3522851) (lf 107763951239216) (lf 188423)) (node (lf 31339370061833) (lf 126457260564582) (lf 31339370061833) (lf 31339370061833)) (node (lf 15906480325) (lf 1112516660436992008) (lf 15906480325) (lf 15906480325)) (node (lf 132507057823949) (lf 5903624713299868942348) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 46731190542357) (lf 3408215) (lf 990900775847329862) (lf 46731190542357)) (node (lf 1080969475564880040) (lf 109962438246440) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 6241869851) (lf 1062934181702950938) (lf 6241869851) (lf 6241869851)) (node (lf 1859795) (lf 122055186694156) (lf 1859795) (lf 1859795))) (node (node (lf 10404369013426501156891) (lf 107212585435160) (lf 8707908159957497610334) (lf 10404369013426501156891)) (node (lf 9150449853405299277976) (lf 131951864676380) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332690051105) (lf 122052099571763) (lf 53332690051105) (lf 53332690051105)) (node (lf 70926889607277) (lf 9445624759837960749076) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 999903581619609750) (lf 878304193193394216) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 12953526449) (lf 1080987068756918336) (lf 12953526449) (lf 12953526449)) (node (lf 131407277777063) (lf 7231817306008113594376) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304358772929) (lf 129752707727386) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 92918464454791) (lf 3391797) (lf 1071953475720052784) (lf 92918464454791)) (node (lf 15637881001) (lf 1135024766928781398) (lf 15637881001) (lf 15637881001)) (node (lf 5839167571) (lf 1112510063635562508) (lf 5839167571) (lf 5839167571)) (node (lf 1648386740300070958) (lf 693631313797922828) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 810733705035423890) (lf 3514795) (lf 8707863110767084290118) (lf 810733705035423890)) (node (lf 11363716797751741530132) (lf 1008908580776837178) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 68725987057755) (lf 1112511164489383968) (lf 68725987057755) (lf 68725987057755)) (node (lf 16712114405) (lf 9445777877827245113356) (lf 16712114405) (lf 16712114405))) (node (node (lf 51129237069837) (lf 126456924602470) (lf 51129237069837) (lf 51129237069837)) (node (lf 16980123835) (lf 9150593953745941037086) (lf 16980123835) (lf 16980123835)) (node (lf 1153045214564941984) (lf 15570108467) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050869) (lf 8707854076080038838292) (lf 17249050869) (lf 17249050869))) (node (node (lf 10625756967207516209176) (lf 126456924258348) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1630403) (lf 1117018065336205412) (lf 1630403) (lf 1630403)) (node (lf 132506789404901) (lf 8707583853505326350344) (lf 132506789404901) (lf 132506789404901)) (node (lf 3162371) (lf 792721500716531744) (lf 3162371) (lf 3162371)))) (node (node (node (lf 147337511141389) (lf 3350935) (lf 8117459212916736180292) (lf 147337511141389)) (node (lf 7449485359) (lf 1135033563021803622) (lf 7449485359) (lf 7449485359)) (node (lf 12544308438262509879316) (lf 891794094777851924) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132507192107241) (lf 9445453618654073847820) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14429708439) (lf 3211631) (lf 1071977664975962192) (lf 14429708439)) (node (lf 1515671) (lf 136352864796792) (lf 1515671) (lf 1515671)) (node (lf 139103053717661) (lf 891820486345408580) (lf 139103053717661) (lf 139103053717661)) (node (lf 2023655) (lf 6493974571253223391252) (lf 2023655) (lf 2023655))) (node (node (lf 14832345243) (lf 131954482806808) (lf 14832345243) (lf 14832345243)) (node (lf 4362592287) (lf 9372080988917983051816) (lf 4362592287) (lf 4362592287)) (node (lf 107598678076773038304280644) (lf 1062977063395098728) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 141304358985967) (lf 96767358402586) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 106113677861009) (lf 878307492533633076) (lf 106113677861009) (lf 106113677861009)) (node (lf 1468229558381068294) (lf 1144046261780856928) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 136905372803273) (lf 108860778528776) (lf 136905372803273) (lf 136905372803273)) (node (lf 3260685) (lf 108862389141536) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 13020315782) (lf 3244315) (lf 9445723845626832846880) (lf 13020315782)) (node (lf 6912548903) (lf 1026927930309902400) (lf 6912548903) (lf 6912548903)) (node (lf 1695949) (lf 1112496869227397128) (lf 1695949) (lf 1695949)) (node (lf 1941613) (lf 8781641045777941495816) (lf 1941613) (lf 1941613))) (node (node (lf 1204243) (lf 3342667) (lf 8781641078763290329156) (lf 1204243)) (node (lf 1369129474381414440) (lf 131951865495580) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 122609976631447) (lf 1112497969947000858) (lf 122609976631447) (lf 122609976631447)) (node (lf 679987) (lf 8191246158425383026700) (lf 679987) (lf 679987))) (node (node (lf 6789122479188201341064) (lf 3375485) (lf 140753058660456) (lf 6789122479188201341064)) (node (lf 8120639529) (lf 139654084034686) (lf 8120639529) (lf 8120639529)) (node (lf 140202833862815) (lf 990900775847247923) (lf 140202833862815) (lf 140202833862815)) (node (lf 8389615675) (lf 8117450179329202356244) (lf 8389615675) (lf 8389615675))) (node (node (lf 6375596055) (lf 878307491057238046) (lf 6375596055) (lf 6375596055)) (node (lf 70922862469153) (lf 1117002670428586030) (lf 70922862469153) (lf 70922862469153)) (node (lf 9003074085041039229124) (lf 6493920521460625080328) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 70926889590849) (lf 8781541976481743814682) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 11208302727) (lf 3457321) (lf 8781532981377116962864) (lf 11208302727)) (node (lf 10920940892388331929608) (lf 139651400097918) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 15906480269) (lf 693631311851765772) (lf 15906480269) (lf 15906480269)) (node (lf 1135039063399416036) (lf 666609716033650700) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 83418980732527781374738436) (lf 3539287) (lf 1153030364848586822) (lf 83418980732527781374738436)) (node (lf 1080969475564830864) (lf 116557896908844) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 8255135771) (lf 882793492458659872) (lf 8255135771) (lf 8255135771)) (node (lf 2007157) (lf 140746884644876) (lf 2007157) (lf 2007157))) (node (node (lf 102814874558611) (lf 13087408172) (lf 9445804944504986124382) (lf 102814874558611)) (node (lf 11585104751532957909018) (lf 131954818383900) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 70925010313297) (lf 129754385449040) (lf 70925010313297) (lf 70925010313297)) (node (lf 14020102025499227619436) (lf 1044916484390387732) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 35736342749213) (lf 1008913530189774888) (lf 35736342749213) (lf 35736342749213)) (node (lf 17248559281) (lf 1117024661869101120) (lf 17248559281) (lf 17248559281)) (node (lf 131407143297191) (lf 8191047997842755108872) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304224686305) (lf 8707854079378573721626) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 92919001391241) (lf 3522869) (lf 129754184122416) (lf 92919001391241)) (node (lf 128105521160329) (lf 131956428505155) (lf 128105521160329) (lf 128105521160329)) (node (lf 14698586323) (lf 1044933529236733964) (lf 14698586323) (lf 14698586323)) (node (lf 132507192058031) (lf 8559982881516640485388) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 954862087519273109) (lf 3457381) (lf 9445777909713082318918) (lf 954862087519273109)) (node (lf 1482901) (lf 1135009370343440442) (lf 1482901) (lf 1482901)) (node (lf 68725987057749) (lf 1071944679626792992) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980549845) (lf 5903651739295679725588) (lf 16980549845) (lf 16980549845))) (node (node (lf 51129237020685) (lf 138551552508028) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953493661) (lf 8265006128515753967656) (lf 12953493661) (lf 12953493661)) (node (lf 6778806307) (lf 15838666860) (lf 6778806307) (lf 6778806307)) (node (lf 139104664527069) (lf 9445732846229017837588) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 88521357598865) (lf 138551552344108) (lf 88521357598865) (lf 88521357598865)) (node (lf 1459221260487139394) (lf 1144040762612105318) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 136905372803303) (lf 8117360100739585015816) (lf 136905372803303) (lf 136905372803303)) (node (lf 3318163) (lf 8560081971703559094304) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13691388045) (lf 3506497) (lf 9445624786226239815748) (lf 13691388045)) (node (lf 11879702695) (lf 139654084452478) (lf 11879702695) (lf 11879702695)) (node (lf 117112149942421) (lf 81371847065620) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192074417) (lf 8117360102938608271372) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 13745439023113) (lf 3482023) (lf 1153043558988234832) (lf 13745439023113)) (node (lf 1466519) (lf 1026937272937513044) (lf 1466519) (lf 1466519)) (node (lf 9298167940976811278492) (lf 135802840023108) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 13872528070710259515496) (lf 8117288049742616723476) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10805813389) (lf 878288799225069596) (lf 10805813389) (lf 10805813389)) (node (lf 8523341883) (lf 1116998268757737516) (lf 8523341883) (lf 8523341883)) (node (lf 13134604257418583777348) (lf 5460866824533992112136) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 141304358756543) (lf 8707655920994969059354) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 7084274890716363292816) (lf 1035935128759353396) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 8486466157489772093634) (lf 1135043461646352504) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9150666052579048063144) (lf 9127460872) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3211535) (lf 990879885126402080) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1409392645) (lf 3522845) (lf 9445732852826087604256) (lf 1409392645)) (node (lf 15503532199) (lf 1116999922857476160) (lf 15503532199) (lf 15503532199)) (node (lf 1695939) (lf 12013600776) (lf 1695939) (lf 1695939)) (node (lf 68726792429613) (lf 8781650052977196253192) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14161191059) (lf 3260753) (lf 8781650085962545086532) (lf 14161191059)) (node (lf 106114751783057) (lf 109961767157790) (lf 106114751783057) (lf 106114751783057)) (node (lf 1108007568553951382) (lf 10335182874) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2007267) (lf 9395896332) (lf 2007267) (lf 2007267))) (node (node (lf 828750302635278472) (lf 3473789) (lf 8560289170271767347292) (lf 828750302635278472)) (node (lf 12416622745) (lf 131951596240920) (lf 12416622745) (lf 12416622745)) (node (lf 8265145767599913156766) (lf 1153030364848906310) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 16980599019) (lf 8781532965983954173972) (lf 16980599019) (lf 16980599019))) (node (node (lf 122606352326811) (lf 1026927928028200990) (lf 122606352326811) (lf 122606352326811)) (node (lf 11806492703664705503264) (lf 1080987067951611956) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 61029942616135) (lf 81372987424776) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304359002353) (lf 999883785980477466) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 891803995751907463) (lf 3457327) (lf 8191246178216592326704) (lf 891803995751907463)) (node (lf 11342766217) (lf 131955624009812) (lf 11342766217) (lf 11342766217)) (node (lf 16040845519) (lf 1112477078286237708) (lf 16040845519) (lf 16040845519)) (node (lf 1135039063399366860) (lf 8559955859918876213260) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 99516071190675) (lf 3277149) (lf 129755660517446) (lf 99516071190675)) (node (lf 417827) (lf 138548129792044) (lf 417827) (lf 417827)) (node (lf 14832853147) (lf 1112497970349654048) (lf 14832853147) (lf 14832853147)) (node (lf 8121131061) (lf 8781641047976964751372) (lf 8121131061) (lf 8121131061))) (node (node (lf 981886983818403986) (lf 105562780491840) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16845889723) (lf 1117024659453181980) (lf 16845889723) (lf 16845889723)) (node (lf 12987084341976450695200) (lf 140746078945331) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304224768237) (lf 120956211920916) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 53330676293663) (lf 1116999921246863400) (lf 53330676293663) (lf 53330676293663)) (node (lf 141300197630113) (lf 9372062987713613070400) (lf 141300197630113) (lf 141300197630113)) (node (lf 9076870068535266164902) (lf 9445426594857286320136) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141303956119745) (lf 8707863086577828479002) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 756688309946753158) (lf 3473719) (lf 8560280138883256778800) (lf 756688309946753158)) (node (lf 15704998062) (lf 1144037463741677664) (lf 15704998062) (lf 15704998062)) (node (lf 14698569875) (lf 1153057303689166860) (lf 14698569875) (lf 14698569875)) (node (lf 131407411994799) (lf 6493974566855176880140) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 5838725143) (lf 3457383) (lf 14898937936) (lf 5838725143)) (node (lf 466967) (lf 1116998270368809024) (lf 466967) (lf 466967)) (node (lf 12839492374438441861204) (lf 1112496871911751728) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16443416757) (lf 693635711844433940) (lf 16443416757) (lf 16443416757))) (node (node (lf 88521223397517) (lf 878294296514854936) (lf 88521223397517) (lf 88521223397517)) (node (lf 105565599989916) (lf 1026930677478359080) (lf 105565599989916) (lf 105565599989916)) (node (lf 15772475619) (lf 17181335680) (lf 15772475619) (lf 15772475619)) (node (lf 9445872513900345131228) (lf 9445795896623801139220) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 123705863954577) (lf 109964250431534) (lf 123705863954577) (lf 123705863954577)) (node (lf 125908377215173) (lf 1144050658216755320) (lf 125908377215173) (lf 125908377215173)) (node (lf 136904835915945) (lf 882780299124572168) (lf 136904835915945) (lf 136904835915945)) (node (lf 3383707) (lf 882793493264105504) (lf 3383707) (lf 3383707)))) (node (node (node (lf 18119639046) (lf 3195205) (lf 1044942872669454404) (lf 18119639046)) (node (lf 131404458762415) (lf 711652313672171544) (lf 131404458762415) (lf 131404458762415)) (node (lf 134704470204565) (lf 990890334245060628) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419347121) (lf 8781442889593360089100) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10330320810210796666888) (lf 3506547) (lf 1153052355081388112) (lf 10330320810210796666888)) (node (lf 1368215) (lf 131955757809750) (lf 1368215) (lf 1368215)) (node (lf 69825498701911) (lf 16577495108) (lf 69825498701911) (lf 69825498701911)) (node (lf 13872528070710259417144) (lf 9445453623052120358932) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 121506572181645) (lf 878304192388087836) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575611) (lf 139651399532588) (lf 12953575611) (lf 12953575611)) (node (lf 15906676963) (lf 7231754255613330292744) (lf 15906676963) (lf 15906676963)) (node (lf 9445881521099734106302) (lf 107762474844186) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8265006124671624741008) (lf 1144021519816441908) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 8486466157489704943750) (lf 1466487) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 1062924286098538504) (lf 1925227) (lf 1925227)) (node (lf 3326223) (lf 1071944679627030560) (lf 3326223) (lf 3326223)))))) (node (node (node (node (node (lf 155655) (lf 3375385) (lf 129753110380576) (lf 155655)) (node (lf 15302295720) (lf 131954483085370) (lf 15302295720) (lf 15302295720)) (node (lf 127556839325892) (lf 1112466082901360648) (lf 127556839325892) (lf 127556839325892)) (node (lf 16846266603) (lf 127552476479496) (lf 16846266603) (lf 16846266603))) (node (node (lf 97317584773261) (lf 3162439) (lf 127556503011396) (lf 97317584773261)) (node (lf 26941189365801) (lf 756690508969213980) (lf 26941189365801) (lf 26941189365801)) (node (lf 9003002017000365523092) (lf 1062930883906732052) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153054011731837104) (lf 8560172032700990390284) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 88520954929301) (lf 3424633) (lf 140752253354076) (lf 88520954929301)) (node (lf 3825639465) (lf 1144037460319125600) (lf 3825639465) (lf 3825639465)) (node (lf 69825364418591) (lf 1112519962998456388) (lf 69825364418591) (lf 69825364418591)) (node (lf 1153058410315284664) (lf 8117360107336654782484) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 2214846491) (lf 1008913529384468508) (lf 2214846491) (lf 2214846491)) (node (lf 12819325087) (lf 138554572242988) (lf 12819325087) (lf 12819325087)) (node (lf 134705812644037) (lf 8190984947447971807240) (lf 134705812644037) (lf 134705812644037)) (node (lf 70927023841401) (lf 8781532969282489057306) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1543577607) (lf 3326241) (lf 9445804910420125663264) (lf 1543577607)) (node (lf 1384489) (lf 117661167542358) (lf 1384489) (lf 1384489)) (node (lf 1925339) (lf 1112510063367127048) (lf 1925339) (lf 1925339)) (node (lf 139104396091627) (lf 8781713103371979554824) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1220629) (lf 3490133) (lf 8781713136357328388164) (lf 1220629)) (node (lf 132503030800529) (lf 1116979578671136798) (lf 132503030800529) (lf 132503030800529)) (node (lf 6376104027) (lf 1112510064575086618) (lf 6376104027) (lf 6376104027)) (node (lf 2023635) (lf 1071933684510752780) (lf 2023635) (lf 2023635))) (node (node (lf 50031738740763) (lf 3441023) (lf 8781695135152958406748) (lf 50031738740763)) (node (lf 12416524441) (lf 8264852999531353325596) (lf 12416524441) (lf 12416524441)) (node (lf 1843297) (lf 120952453726259) (lf 1843297) (lf 1843297)) (node (lf 16846119099) (lf 8560181044298291658772) (lf 16846119099) (lf 16846119099))) (node (node (lf 999887088878043286) (lf 107213658357800) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 17248559295) (lf 1117002671636545600) (lf 17248559295) (lf 17248559295)) (node (lf 131407277777123) (lf 8781316786604770230280) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304358969537) (lf 120956614574106) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1188972293469052934) (lf 3309873) (lf 990888681219424304) (lf 1188972293469052934)) (node (lf 11879653513) (lf 1035945575126450262) (lf 11879653513) (lf 11879653513)) (node (lf 22549364817) (lf 135799081926668) (lf 22549364817) (lf 22549364817)) (node (lf 1648386740300103782) (lf 6493947545257412608012) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 117108525703317) (lf 3342687) (lf 8781641079862801956934) (lf 117108525703317)) (node (lf 1482805) (lf 1008905282241953844) (lf 1482805) (lf 1482805)) (node (lf 16846119067) (lf 12013797408) (lf 16846119067) (lf 16846119067)) (node (lf 7852564533) (lf 9445732841830971326476) (lf 7852564533) (lf 7852564533))) (node (node (lf 51129505521691) (lf 123154966773827) (lf 51129505521691) (lf 51129505521691)) (node (lf 16845856923) (lf 1080969474288910366) (lf 16845856923) (lf 16845856923)) (node (lf 141302345474209) (lf 16577691740) (lf 141302345474209) (lf 141302345474209)) (node (lf 16980599005) (lf 140747421515796) (lf 16980599005) (lf 16980599005))) (node (node (lf 10625756950164884652056) (lf 13423370284) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 680003) (lf 1144037464077221984) (lf 680003) (lf 680003)) (node (lf 66527500754985) (lf 8117288043145546956808) (lf 66527500754985) (lf 66527500754985)) (node (lf 9482770506746634698944) (lf 9445795899922336022554) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 1155085) (lf 3440955) (lf 8707908134668730171440) (lf 1155085)) (node (lf 1433647) (lf 1144039662764933220) (lf 1433647) (lf 1433647)) (node (lf 51132995510293) (lf 882803943187972116) (lf 51132995510293) (lf 51132995510293)) (node (lf 9372026984762365821102) (lf 8560009903114404757516) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10671546515) (lf 3309933) (lf 999920069864292432) (lf 10671546515)) (node (lf 1515699) (lf 125357748519012) (lf 1515699) (lf 1515699)) (node (lf 139103322218709) (lf 990888681219186736) (lf 139103322218709) (lf 139103322218709)) (node (lf 974935) (lf 8707556838504631844884) (lf 974935) (lf 974935))) (node (node (lf 121506572230805) (lf 1008913529116033048) (lf 121506572230805) (lf 121506572230805)) (node (lf 138551351476380) (lf 1080987067146305576) (lf 138551351476380) (lf 138551351476380)) (node (lf 64328745951333) (lf 1153057309192093790) (lf 64328745951333) (lf 64328745951333)) (node (lf 115457138711704186634747998) (lf 8707583863400931000346) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 106113677893777) (lf 131954482987054) (lf 106113677893777) (lf 106113677893777)) (node (lf 1630279) (lf 1080989269927690336) (lf 1630279) (lf 1630279)) (node (lf 136904835899593) (lf 8707745983091911983112) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178765) (lf 8707745996286051516448) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204359) (lf 3522841) (lf 8560280130087163756576) (lf 1204359)) (node (lf 1368103) (lf 954870336271843392) (lf 1368103) (lf 1368103)) (node (lf 127556839309448) (lf 1112473779482869768) (lf 127556839309448) (lf 127556839309448)) (node (lf 1958123) (lf 8191345235418162102280) (lf 1958123) (lf 1958123))) (node (node (lf 96767761850508) (lf 3195211) (lf 8191345268403510935620) (lf 96767761850508)) (node (lf 1369121227842879528) (lf 954848892573876252) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 12618104422856248672278) (lf 882803943590625306) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 958563) (lf 891789697402585100) (lf 958563) (lf 958563))) (node (node (lf 101715631349909) (lf 3539321) (lf 140752387571806) (lf 101715631349909)) (node (lf 4362543129) (lf 131956831551590) (lf 4362543129) (lf 4362543129)) (node (lf 12913288357932668993566) (lf 135802974240838) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 8523849851) (lf 7305793440084505690132) (lf 8523849851) (lf 8523849851))) (node (node (lf 6375612447) (lf 1144021518205829148) (lf 6375612447) (lf 6375612447)) (node (lf 17114325151) (lf 1144052852273938476) (lf 17114325151) (lf 17114325151)) (node (lf 16443613413) (lf 9445363544462503018504) (lf 16443613413) (lf 16443613413)) (node (lf 70927023808577) (lf 8117459189826991996954) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 319495) (lf 3375401) (lf 8117450194722365145136) (lf 319495)) (node (lf 57727649128457) (lf 16107765955) (lf 57727649128457) (lf 57727649128457)) (node (lf 13758931085) (lf 1071931485487259656) (lf 13758931085) (lf 13758931085)) (node (lf 139104396091597) (lf 6493920523659648335884) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 46732801155093) (lf 3424599) (lf 1044943972181082182) (lf 46732801155093)) (node (lf 1080961229026295952) (lf 1008898685172187176) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 8255168603) (lf 1062934182441615386) (lf 8255168603) (lf 8255168603)) (node (lf 1859763) (lf 127552744914956) (lf 1859763) (lf 1859763))) (node (node (lf 10404369013426366930962) (lf 107212853870620) (lf 8781695136252470034526) (lf 10404369013426366930962)) (node (lf 1531963) (lf 1080959578549895196) (lf 1531963) (lf 1531963)) (node (lf 70925010329681) (lf 135804584968272) (lf 70925010329681) (lf 70925010329681)) (node (lf 68727732019293) (lf 9932767252) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 999903581552459926) (lf 878307491728326696) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953526433) (lf 9150593972437638709312) (lf 12953526433) (lf 12953526433)) (node (lf 128108608413863) (lf 693629114774667272) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304224751857) (lf 130852219371546) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 92919001325703) (lf 3424565) (lf 120958090969136) (lf 92919001325703)) (node (lf 15637749897) (lf 1144031966183538774) (lf 15637749897) (lf 15637749897)) (node (lf 6107603027) (lf 999897532962947084) (lf 6107603027) (lf 6107603027)) (node (lf 13503584176538450182190) (lf 84671790792716) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 954848893111279762) (lf 3539297) (lf 9445732873716808532038) (lf 954848893111279762)) (node (lf 1515701) (lf 1026922979286351930) (lf 1515701) (lf 1515701)) (node (lf 68725718605909) (lf 1044923081459916832) (lf 68725718605909) (lf 68725718605909)) (node (lf 16712114389) (lf 8781713105571002810380) (lf 16712114389) (lf 16712114389))) (node (node (lf 18143888187405) (lf 16107307075) (lf 18143888187405) (lf 18143888187405)) (node (lf 12550840477) (lf 9298167906335885885470) (lf 12550840477) (lf 12550840477)) (node (lf 140752589668512) (lf 16577790056) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304224653533) (lf 8781641052375011262484) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 88521357631633) (lf 16106676268) (lf 88521357631633) (lf 88521357631633)) (node (lf 1728707) (lf 1144039663100477540) (lf 1728707) (lf 1728707)) (node (lf 136904835916005) (lf 8781370829800298774536) (lf 136904835916005) (lf 136904835916005)) (node (lf 3195139) (lf 96767761055776) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1206988891270258692) (lf 3375425) (lf 8191246189211708604484) (lf 1206988891270258692)) (node (lf 7449468967) (lf 1144040762276560998) (lf 7449468967) (lf 7449468967)) (node (lf 12544308434414017740820) (lf 891794098066341908) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 141303419363565) (lf 7231916387398939181068) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14429642887) (lf 3285391) (lf 1153042459476590672) (lf 14429642887)) (node (lf 2023609) (lf 138551888052348) (lf 2023609) (lf 2023609)) (node (lf 9298167940976811344076) (lf 1112497972765573188) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2023639) (lf 7231844334202947633172) (lf 2023639) (lf 2023639))) (node (node (lf 88521223348365) (lf 1116999920173121560) (lf 88521223348365) (lf 88521223348365)) (node (lf 8523358271) (lf 131953072652332) (lf 8523358271) (lf 8523358271)) (node (lf 13134604257418583777378) (lf 1112518865902731368) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 141304358985951) (lf 8117360110635189665818) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 123705863905425) (lf 109964250480692) (lf 123705863905425) (lf 123705863905425)) (node (lf 12027736550504384708614) (lf 9298276029010826690656) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136905372803241) (lf 8560181037701221892104) (lf 136905372803241) (lf 136905372803241)) (node (lf 3293453) (lf 8117459193125526880288) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 872488965) (lf 3277083) (lf 8560289137286418513952) (lf 872488965)) (node (lf 6912532515) (lf 1035935129564659776) (lf 6912532515) (lf 6912532515)) (node (lf 1679555) (lf 74772159815688) (lf 1679555) (lf 1679555)) (node (lf 68726792478821) (lf 9445723832432693313544) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1812111379) (lf 3178833) (lf 9445723865418042146884) (lf 1812111379)) (node (lf 106114751783081) (lf 1116978479159509020) (lf 106114751783081) (lf 106114751783081)) (node (lf 118211661586583) (lf 84667764465690) (lf 118211661586583) (lf 118211661586583)) (node (lf 111830139851395718072385586) (lf 8560181039900245147660) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 720660063086346376) (lf 3391869) (lf 130857722298476) (lf 720660063086346376)) (node (lf 8120639513) (lf 1135043455203901560) (lf 8120639513) (lf 8120639513)) (node (lf 140202699612375) (lf 1112510067527876678) (lf 140202699612375) (lf 140202699612375)) (node (lf 8523833435) (lf 8191237155624174780436) (lf 8523833435) (lf 8523833435))) (node (node (lf 86441664369572614550798358) (lf 109964250300446) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 11806208975238511067168) (lf 1144024268192858158) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1892455) (lf 7231790284410349322248) (lf 1892455) (lf 1892455)) (node (lf 70926889394241) (lf 9445624763136495632410) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 13355786375) (lf 3391789) (lf 891809488611885104) (lf 13355786375)) (node (lf 10920940896786378440712) (lf 1008922877850550356) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1062970472097415308) (lf 806229005090111500) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1080994218402152652) (lf 81373255860236) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 83418980840614172431630340) (lf 3178845) (lf 120959567364166) (lf 83418980840614172431630340)) (node (lf 1466419) (lf 123154966773804) (lf 1466419) (lf 1466419)) (node (lf 14967087323) (lf 882803943993278496) (lf 14967087323) (lf 14967087323)) (node (lf 8389599349) (lf 8191345237617185357836) (lf 8389599349) (lf 8389599349))) (node (node (lf 837756402579759250) (lf 107214061830190) (lf 8781713156148537688168) (lf 837756402579759250)) (node (lf 1414197357163462682) (lf 1144024266984898588) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 53332555735073) (lf 129750358917200) (lf 53332555735073) (lf 53332555735073)) (node (lf 14020102025499227619420) (lf 1062930883168305172) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 53328528793629) (lf 1026927928699289640) (lf 53328528793629) (lf 53328528793629)) (node (lf 17248559265) (lf 1135039060378615872) (lf 17248559265) (lf 17248559265)) (node (lf 9076870068535266394310) (lf 8559982879317617229832) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141304224686273) (lf 8781641055673546145818) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 110511187435657) (lf 3359031) (lf 130853695766576) (lf 110511187435657)) (node (lf 8560118009301034123400) (lf 131956429316192) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14295916691) (lf 1112516660705427468) (lf 14295916691) (lf 14295916691)) (node (lf 140203907735759) (lf 8707556834106585333772) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1237015) (lf 3539301) (lf 8781713137456840015942) (lf 1237015)) (node (lf 2007221) (lf 109964048859200) (lf 2007221) (lf 2007221)) (node (lf 53332555767837) (lf 1153009474127421472) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980549813) (lf 6493947549655459119124) (lf 16980549813) (lf 16980549813))) (node (node (lf 10478164982626875818004) (lf 139651064135806) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 16980123829) (lf 9150449844055423057960) (lf 16980123829) (lf 16980123829)) (node (lf 6913024035) (lf 16577822828) (lf 6913024035) (lf 6913024035)) (node (lf 16980549869) (lf 8707908119275567382548) (lf 16980549869) (lf 16980549869))) (node (node (lf 106113677910169) (lf 139651063988268) (lf 106113677910169) (lf 106113677910169)) (node (lf 1459212463387459588) (lf 136355549610104) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 132506789404873) (lf 8191147077034557440008) (lf 132506789404873) (lf 132506789404873)) (node (lf 3326211) (lf 8707655924293503942688) (lf 3326211) (lf 3326211)))) (node (node (node (lf 112160656195725) (lf 3522881) (lf 13153992772) (lf 112160656195725)) (node (lf 12819243183) (lf 1135043458626453624) (lf 12819243183) (lf 12819243183)) (node (lf 134705007206597) (lf 9932529684) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419363505) (lf 8191147079233580695564) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 18143619751945) (lf 3359091) (lf 1062977062656868432) (lf 18143619751945)) (node (lf 1564839) (lf 1135023663994601556) (lf 1564839) (lf 1564839)) (node (lf 9298154428528259072156) (lf 13153894451) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 113643749955258445950943288) (lf 8560009907512451268628) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 121506840682637) (lf 878294296783290396) (lf 121506840682637) (lf 121506840682637)) (node (lf 4228243487) (lf 1135012667535654956) (lf 4228243487) (lf 4228243487)) (node (lf 128108474425541) (lf 5682227753418909384712) (lf 128108474425541) (lf 128108474425541)) (node (lf 140204578824415) (lf 8781442897289941483546) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 8264866511433774596240) (lf 131954483036212) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 7896134315035445444742) (lf 1144050660901109880) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8855486620552901755048) (lf 990866690986868744) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3244303) (lf 999887084515360800) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 4630618117) (lf 3440927) (lf 8707908125872637149216) (lf 4630618117)) (node (lf 11745419399) (lf 1135014321366990912) (lf 11745419399) (lf 11745419399)) (node (lf 1794255) (lf 9127780360) (lf 1794255) (lf 1794255)) (node (lf 1639378441399517284) (lf 9445732839631948070920) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10403111059) (lf 3293521) (lf 9445732872617296904260) (lf 10403111059)) (node (lf 132504104607919) (lf 963857191340261406) (lf 132504104607919) (lf 132504104607919)) (node (lf 1108003719927611542) (lf 12013748250) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2007251) (lf 990868890010124300) (lf 2007251) (lf 2007251))) (node (node (lf 828750302635262088) (lf 3539325) (lf 8707863122861712195676) (lf 828750302635262088)) (node (lf 16711622837) (lf 9371756720948718764056) (lf 16711622837) (lf 16711622837)) (node (lf 9371954918371161194654) (lf 655411) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 16980598971) (lf 9445615752638705991700) (lf 16980598971) (lf 16980598971))) (node (node (lf 122606352326807) (lf 131954482855966) (lf 122606352326807) (lf 122606352326807)) (node (lf 96718788228421268019740704) (lf 1144024268998164538) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 57731273252903) (lf 8117233999950018412552) (lf 57731273252903) (lf 57731273252903)) (node (lf 141304359002337) (lf 1044919782925271066) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1122313) (lf 3506479) (lf 8560181059691454447664) (lf 1122313)) (node (lf 15637749927) (lf 1117009268907638868) (lf 15637749927) (lf 15637749927)) (node (lf 130856783569094) (lf 1112496869495832588) (lf 130856783569094) (lf 130856783569094)) (node (lf 1957999) (lf 8707529812508821061644) (lf 1957999) (lf 1957999))) (node (node (lf 117108257235091) (lf 3342685) (lf 130855172161606) (lf 117108257235091)) (node (lf 417811) (lf 109962840899630) (lf 417811) (lf 417811)) (node (lf 14967070931) (lf 87966299349024) (lf 14967070931) (lf 14967070931)) (node (lf 8389566565) (lf 9445723834631716569100) (lf 8389566565) (lf 8389566565))) (node (node (lf 981886983952621714) (lf 107215269789760) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1532059) (lf 1135039057962696732) (lf 1532059) (lf 1532059)) (node (lf 12987084341976316379168) (lf 140754065293392) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 141304224768221) (lf 122055723565076) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 35736342732825) (lf 1135014319756378152) (lf 35736342732825) (lf 35736342732825)) (node (lf 9445602264933327044768) (lf 9372081002112122585152) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9076870067985174806694) (lf 6493974564656153624584) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141303419248833) (lf 9445732849527552720922) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 900803498022609030) (lf 3506487) (lf 8707854091473201627184) (lf 900803498022609030)) (node (lf 1917114) (lf 1035953271707844708) (lf 1917114) (lf 1917114)) (node (lf 8043744303020015894674) (lf 693635709898276884) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203773452463) (lf 7231844329804901122060) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10268893331) (lf 3539303) (lf 15570108496) (lf 10268893331)) (node (lf 974905) (lf 1135012668878323776) (lf 974905) (lf 974905)) (node (lf 12839366271999406669852) (lf 11811577904) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9298276040562678857908) (lf 84672327663636) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10805813403) (lf 878300893584719896) (lf 10805813403) (lf 10805813403)) (node (lf 138551351525556) (lf 1035937876733116456) (lf 138551351525556) (lf 138551351525556)) (node (lf 1053968771944571074) (lf 17181892736) (lf 1053968771944571074) (lf 1053968771944571074)) (node (lf 2089087) (lf 7231844337501482516506) (lf 2089087) (lf 2089087))) (node (node (lf 123708011454623) (lf 954870335063883822) (lf 123708011454623) (lf 123708011454623)) (node (lf 954875284611965122) (lf 1144052857240010876) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 128108608430249) (lf 107761266884616) (lf 128108608430249) (lf 128108608430249)) (node (lf 3178761) (lf 107762877497376) (lf 3178761) (lf 3178761)))) (node (node (node (lf 18119770118) (lf 3227973) (lf 1071964470836330564) (lf 18119770118)) (node (lf 16040452263) (lf 109961364504600) (lf 16040452263) (lf 16040452263)) (node (lf 1098999269653364932) (lf 990873289868673044) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141303419314353) (lf 7305793435686459179020) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10330428900450345598996) (lf 3539315) (lf 122060555403356) (lf 10330428900450345598996)) (node (lf 2023591) (lf 1144031962760986710) (lf 2023591) (lf 2023591)) (node (lf 53332690001951) (lf 1112510067393658948) (lf 53332690001951) (lf 53332690001951)) (node (lf 141303956283625) (lf 7231916391796985692180) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14832345237) (lf 878307490923020316) (lf 14832345237) (lf 14832345237)) (node (lf 12953575599) (lf 131955623100460) (lf 12953575599) (lf 12953575599)) (node (lf 15369789637) (lf 7305541231908302716936) (lf 15369789637) (lf 15369789637)) (node (lf 9445881521099733975230) (lf 8117450182627737239578) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8265006124671490523280) (lf 878307492936286266) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 128106595147973) (lf 135804450734131) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 1071931485487497224) (lf 7449976939) (lf 7449976939)) (node (lf 3195157) (lf 1153009474127659040) (lf 3195157) (lf 3195157)))))))
set_option maxRecDepth 524288 in
private def p39457 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2044488887a915f242445752d187a2184421452cf8c264b2a966c3d100294b2e30886b2a59320444888822a4a712dc929482790da209a963d2c5085148ae377922aa58b183430586b291470eac18187010f95202640488a2a58703cc06752c1865e097a95fc4c302754a162a29284a57b1de429052bb8ee2199a8e2c42b23894ae61e886b2a56f099c95352b5896e4aaa959c0f300814ac61978260a55f043402f52ad898604fa3f8c86d0fe1209647788249173244c45c52ab8c1e10a2954c4b70a414a9e307825aa54b0f2c217858b07c14a8e04d91cea5430cbc94fc60f04c14a7604d929b898604e294cc01700d54a5e37786eb0a494a5620c841525271bbc375851aa52305e40ff528f802e0112946c33f02754a2e067835501a14a260a29267012e48ba40bc8ef102d4a1e29b8fdea50b1dc429047418e821d343595283806e10041fc527d8836105433985ab0cc109e613c825a877749f403543ab87560eec1815281882e49fe1628014a4fb4564311527ba1fe14dc8015195802e08bc8ca52798b560ffc1fc52778f9619643e252758a6a4232423c8c5108d49ce3b887c0a4e322842215229803e48a2937c43500f149b61e6914f07f20fec21c801508b61272935c2550222018a934c42b08f20f7a8c5c4312315499e00e814f00d14996030805f064e0462931c2152275498629b844891cf23144734523864e047228fc523083e147a92fc421084e1472328c6570ca210a292ec0e9093947a6375838923d11dfe375877ea4b70ca412b525980861fce3f989110fbd495e72e814d1fa1495617682e9035d494e2a184f4912b2254209525190fa2262927c01f249b01ac925c44324931fc443688a0a3571ba48d547e392021f8a385c6e90e15491e23084eea48b1fd4921c91311c945ee374917aa48317bc91c523f87061eac1df523d818e046291dc1531edd0cd615d81230669248e15d83349243248c49052398dd20ca438252378962064c095523585f20efa919c097025548c6913806a90fb244c43e522f825648b68ae87e6a45348a403451ab8be646aa915c453093d48a61eb92278fe221b44425225911624043fb52239182244444b487790ee21e448f484f9212213a910c0af0599218e4918862a43f053476c521d8bb2486a6d4c14d1b51486e10e85baa43321c41cb5217815e3c6290ac1ab0599478e374832923c523de47b82cca4271ba42f48704a4231ba48f1485585760dcc09186e1062e036442a520f8da618ac3ae42cb8dc20c2c165520d871a1992903c5e5041946c637086bb22a61bec455d207115545b611982e522da20ba42ac19705ca46c440f47db8fb62152166c2b90599482e375871b0ef53d7e0a58f5ea413480c080485785ca1bec42b92079246240a11cc3150dc208e241ac8f51069481643989079212241a901c7d9121948062f1868a847308e437d91ff906a23d448551fd862a1b8415c86bd05971bec16581ab909a24120d3c1a705f206aa722c14b1c8947ee3ed8876a3f3052475b480b9212202a8fbc8b111bb23d446e51f58dd21b348f682eb0e0947ce37486d1063e1c1247bd1ef01fd202648c88088fbb1f7447b8696a3e3476c40351ef909a20228f6c5590b7547ae438884d923221328f4c7250efd479e3ee885705c920ce484883291b3248c46c51e581fe0b948b688068b7b088432a85bca3c71b2c3824ed582a63b52406c14d028a3bd23ecc7d91019478616186eb0e4a1aca8efc37123bb1c5419951db924622aa8ecc71b0ef9475e304825aa3ab05cc0ff51d3816a2204401c8ef100547462298484a39f12f409c51cd8dde0394229849ca3931ba436691a2a33b1ba48e44b5986d60e7c172916d10dd2d5e374919c823f1a6c3558482822f047c176811696ab2d645aa878d16ad472e3a787cb09de472619486cf0e11471e5da8bf50f162fda8e2c17308f213c28e1c19d2383026c09c51bf82ee01ca8dec6d90b2946ee3d683830efd46e6193825691c305bc03947d58faa23828dbc43500e921fe480887ea36b10cc0be8072a3670c9438551b19212216a1fcc3cd07f146be37491aaa35b10bc03a51ab86521c2a28bc321064e07f2244c6ef0ca210a422c85170e46127417c877e8903120434f8488a3531a6c355847e907b23d441e51a7858a039c8a751a5843a16f28d1c3290e1146860648484a33f0cac385519d86561c228cdc2210ab216e28ccc6cd0e05465e0768519071e1274355877ea32b01ac422c28f0fd2244c422519384f219928c8c3c30ad2006c1ec47d380d61fac3e9887f07b1463e3f6918d91de22f28c5c6090851462608680cca30f12fc35951858676066c09b518380624606136807ea2ff130c214517d805601128bdc6cb0e0d45e61298060a2ef0c8c1df5175891e1a5c4569173923223e2443c911110d45c6165916f85ca212c8b6c92310ad45ae1238060a2d303dc0e35167806201fa8b2c24f00c145461c7871b22a1458e3f3916192221fca8afc10b060545764888810a2b7204c48987f4a2b3239c46287eea2af1354360873691972334465515586d20cce15d8332a2a7113424751518dd614543cf877ea29f1bb410e8302a29b10bc1f0514b864607b408e51498dd6197c8a3c2210b7d451610e85b8a2870c148a0c2b9059544fe072849ca27b0c141cc513b8aa6168a37ac6e10de9) (ReplayFast.packedGroup 6 0x4ec62b08636a75f180c3368636a75b12b409753ab894e137a8afc11322bd4ea624c80f0a74f22149d2c7f100d14e8e443887aa74319ec2c28636a73f099c8eb539d885a163431d86d507c924a641089290ed54e6e44387dea73310b433d85830c6d20464089392a4fb1dc493e5397849e01729cac401006e017a9bac67311fe1dc49ba5393812e052c095539186064e3e07380eb00294e368b0807ca717205c3fc807ca713121427b46178c2e138a408c81126b54e1e2d583f4a2ff10f48bf538584ce01fa9c1c7310c454e068e683f6a6ff096c133807f0fea204c960934ca6fb097c12d8267065e01fc8ad812ea6f7021c8d65379a62a01729bbc02523014dd62138660a6e70534036537191d6236a9b7c15b23810ace0448253056521964328870a6db19ac28f83ef8b2e122c1f7412d895a04b29b5c4750d654da6435892aa6cf055400e806ea6cb16c42af536382b649e29b0c57f0b261aca9afc4c311fd4d760ca8860a6b7119c1ed53598ee21f1a9abc10b04814d564628648a6a700dc2008060a69f4574256934f02554d468ae84ad025e4d3e005885aa69b12b404b812ea69716741f65349848e01729a3d2fd22cd0ee61d483b8a68b005c0345343885611e41f2534187fe472299fc60f267b10ec99dc5ab0cc924262588908a67309d41815337804a01f299ac2632531043e083810f06054cae21d83f6a5b315e42d3c5a70abd4af6012807ea50b21dc39b52798136033a931c4b9097615fc359525d8b5a0892917c06b2397000403f51a1832648dc8b6c00700f9454e2ff826d0c9509462d583f8848309041288302a27b00943f3913ba2c201fa48cc42b25cd245e01b83cd0029244e00b916c922310c48e544898cae1222354c6a30d511f4e00f87d292130074917490187864b6242ac1b310a90b2e35e82ca91ff10f494248fd887a4af247dc6e524c520360a4880c91f31b748d048f58dca44ea2d2c6e50b49168e37285a287af0f0c1eb43db87860f6a1eac3c307a90f661e183d886630aec198448f8dce123a466c6e722a51be637086f88dfb1b8437e46f78dc21bda37dc6e10df5124637384908ed71b8c3b547678dc61d9a3b4c6e30ed10fbe1e283ee866f0aec19b43e9878a0fa21f6c3c507d90b2615c82c887d70f141f548a586d244f243cc43b24f120a643c882890d721e4435484190f2210240ec8791039203e43c880e911b2424446482b921220aa436c90911491f5e43687d6903321b440c480590da20123fec86d0ff9217e489885e801b244c00648b3919a22ca453c8cd114d206e466881a840323d410048d591ea2352475c91911f11f3e48c87ce91a7246448b48c19232234a432c91910c920de48c88368fa324043e8488b9202222a42dc91110b51f3648887cc9127244447548919222230234bc8ff0d2d223e47e8696911b23ec34b44139122104a42fc88f08252176449841290b7223420942e590be0b92416c85d05c920ae42d82e4840320ac1004829905a08023e7c829040100363e7800c8faf1f5c00647d18fa200323e6c7cd0019486e376921aa43b1bb490e521388b649728ecc6eb23b147d619492128b7b1bb42de45cf8b9e47d28f6c6ed23d946ee37591baa32f1bac8cb519f8dd2467a8ccc6e9233146ce37491b2a3471ba48d1519b8dda466a8d2c6ed23490ff61e683fc87eb0f341fa477b8dd61dea3c1c6eb0f051df6375877c88bf0f3c22f47098dd21c22382c6e90e091c0e374870287bf0f2c1ef47818dd61e02052c2c501491c1e37487068b771bb42dd51478dda451a2dfc6ed0b7d16de37685b6a2871b1c8a151458dda45122dcc6ed0b710fee1e683fa87ef0f341fb455f87a2157a1f2c3cb07c90f8e1e583e2a27f1bbc89f449b8dde126a251c6ef09451276377849c89431bbc250526987964caa8e4c3cb24d117a62f491c8a29b0f2c8a648ef88c213c2461c8ef118548be0a48097245e01ba999c5b504494cc6181810f265f0b44066532d84920822995c42b08ee164c1f25329887610a297ac4bb25e94c9e11393258ac20822478c415083e13c2462c8c511e14c8e2bb85870d654c8621583e1879610341f0531f8ec2192a1dcc3b926294c7638f825ea6371f843fa804300fa03cc0c281f6a62b00cc98a5319848e082298bc08326154c5601a8302a627021c98553118bfe192a8b6d28f00860c4c8b651bf8856021c8df530f85ca216c484883b04e54c3621e84b70a861472985c433237d4c2600f9304a60f005c98247e590da1f92982d30108894c0e0b091cea603226497fc7e900d14bf6133825aa5f7094c03252f98c1e09e28b9c02b251d2166172869722e6216297bc24d06054bd625c86b284ab0954181486185ca21e443048139226204a979c61104c14bc637f87caa5df11cc35952ed845e011a975c7e10fd3244c3f452e9879e10a2973c3cb07c12db65098a230f1a287245ec8bd11de22025b5c7230efd2da65b58b690f1a2db2972c38b070e4a7a354c6a90c1a16ec33552e395c22b643c68adca5c314e4270449f8dde127a962c6b3258a0f4421452df8c261aca424c86d10914b7622986b291f323e434b4821919a208296dd2d10d654b6600f85690fa54b5e45c889891cb239448988988fff0f2c21592aa8093244c3ff40478092000402352d588ee11c496252d38172200648088009023)) (q (ReplayFast.packedGroup 6 0x23caab6c03107d54e4e2569392aad7182412f5569903222faab3c32f04b1559645e84dea65f005c01292bd00fa4a3c021837701b20a1c1098912822304449975563800201f2ab0c41b2abf0cfc12f555d803a0554034555b80560faaaacd25107ad555e0a69555803e01a2aa9c3c3003e119c0aa80690fce1fac3f6885b10fe463430b83daaaa3026caa7c33f0279553621a9466aa9708542e28236a347081410485e123e518f63c0877b05d21a6c38345f38be6468a31ac635083618f2aa4c2210b71233e40788ceaa8f07540d6554586f21da2aa1c5c311e90946201803704a155061e5842b085154fe3e487c70d96468a3e9c3c30fa554f638d879f0eb954ee35e86faaa731e741c6865923b1480e35d80ff24061be2a9bc78b2a6b0dbc1cd55338d361a7c288849d05f21dfaa7dc6530f012f4e1b6839a979b19443be4bc9a9f61be25b1c0d916bf02bc07f4b5d97922d8c5af85c316b92f265e685c90b8e2f225e6cbd30b8a2f32a98c44124461422a97c36d2a5b1e5418886f92a5748141cd5529888a537403f55278c0618e2a92c71b0efd548e0c984b1296a01f241bc23304ca20dc4185521896e10f4214551f8b164cb2a8ed4dd22cd546e0159519a696545e4458444aa2b054c9809260aa270e3c3c155118a6a1102a87c72b09dd54362fe872b0c71528644387e32941542e210925f0a360e3c3be55098fc64b0aa50c02b094e5282a83c83510a1520ea4191c0a9ff08cca7f856e8d2b1a542475505884e18daa81c161097a13c2a80c26722cd53fe4608830a9fb109c27854fba40a0e62a7cc17d00f150a600c9428a6d711f49b554f7898653d60b191c0a9e7054c03454f1a9ae110aa77d38d0fbd470e0ad91c28e3b1c749ffc6e90be91c7631e86370e3a4ffaa76c583268553ae3e887eaa9d3181c302847708e21acaa73c3bd056953969c68896a9c714dca70c18729bf536422154dd8ffa2282a6dc85b112d536644b9161266d535e3f288a0a98f531c1f654d580564f7e00b93dea9a71d3c27754d18b224c82445c88b1135533e96b84e4a2b3456403554cda49201aaa65c4ad10bd532600e806aa98f17148be4843a2c2210aa62c3cd0ab200541fd83f90872484a963c3cd258d530e2d78302a98310e41fc54bfa2c25292a5ec00f00c552ee26181aca973021403854b78c06199aa5ac7fd11294d5604c830290bb4d5442e54b387fe4a92a58c40d229952be2b0872b0c7552b611382aea9571f9402254a98836096aa3dc4c128f5529e26084bf29015296018807ca587006c1eb92c30085528625584a900360fac02180db29414b0e23092c2a947218c19954a187ae0f641f583ed08ca154c8ba52ef88f64bbaa0ac4052829527e285848b07ed4b1e21d92c6a93b09b4040549b884a097aa4cc43302d601caa4bc467278a22f49d5549586161bdaa48c881110a200c3f280b5a92202d2a49c4f509e21b5438e86b2a923001c021548f8fae22141ec548d812e512aa45c5250a82522639283890ef9521e0c29336a90b12f40d69483870e04f29e2c021278952062bd858d0d6551fe015801926964e6ca14547da75650dc3fe88bea8f7184c2145479830e0204a3bc64928eb23143fd547389261acaa38c019004a50a43ef9161287151be0c39336a8db05ac03c546b885e01e2a34c42f28cf021403a546588024722a31c4310c6d5186252885aa8bf17fc310425584860952a2ec7e924cd516e25b918aa8b3201445f545788b6127a9d5c52d275551560b3809b0279514e3f087e92689514624a845ea89f0274a26c49308bd512e0c484b102554f7e0a793df285112d625984b508da223e453888ea5934b240e35449895a061c9c5812aa88f044498a54458ee2154207dc0fb2887218445a5441907a09ca9f4c3cd27d150fe0c781c6a4f3059c93c543d80be018c123808ea87700ec1815439830e01f2a1bc18f00f950d60188187028a50ce03e916300d145fe301917ea86316449a1542f880211e406780d301c20c7408e542d804a010aa15c01f0ad25016a028068a85303dc02154278c1e45faa12c25b04be508e10d9421870a0a0a128c43b04a1507e29584dca83b021c03b541ba44e4d6aa0cc8030fd920562d783fa9003200440a54178da24fb2a0ac42d0b064b9aa09d40322cd4bee04492faa82309d412d540f83260202a06c09b0029502e06686dd019d502622b8482a80f151c27a5405a44e0f62a01c7f50fd201aaa00c60727ff181435953f388624fca9fec097029248da9fdc74f0c7102de04a8205058e02da9fcc3ed04ce165c33253f78b224c629fac3cb085a10a29f9c6370c761d3c34453f1a3da19929f7c22700894f1e21693c6a677180c21d866d26754fb618f8706a7d7027422f53e98c064ca29f3d39f00fd4f968b093e3a73e459a9f0c42d0af616341ee92f509ee18a421452e9898a1aca3aac8db118215ba3a1c7550e864bd497486b2a467052491953dfa5d601a29eec15508ce48a29edc19300f94f663049398a7af10d49eac08300e94f4e23380b4a7a3094c33d82aea79f458c8b353cd8e921aca9e5c4310e9e18ca9e4c42d08024f1e2c892e6a78b119c1eb53c38fea1fa403653c18fce01ba9dfc59107c94ef61c487250f054eee2ac85b8a77310542108636a76f237441653b588a612729d9c6030ce218da209c8170825) (q (ReplayFast.packedGroup 6 0x5b3e0bc96beac1f1af4b0756cd8e2a248ab65c38d0f015b263c596c78e1e1daab62c3850ccd4e369c69344ad8721348a056c1a9ba503aa96c6b72a5959262569649245a01b2b5fc75309e95176a2e8898ad7b063c7d45453802e0094a298044ad7719c4a9356b98ac25012b5ac6d12d695ade016802f10555ad618f8708ad675acc7b1814d20015ace0a281531f4d5ac6b58814502923bcab58cedf029e3d8ab57c67d2d5b1d4431c56ab8326061c80156a98a6a3ad2b53c75b0c715a960a58e4e9293252400a56a38d9e2d5ab50c22105055a7e3ba81a10a414896912934aacb30be424e450bacb2142a463c7fd118d5a760a9806cad37061c0a280810fea1fa44098069000604a2b4cc2cf04960812b4bc5270a415a56041964eaa3b54742225693868a4afa147c28f061a0a42b48c05f0be20172b47c025045e5942b46c4bd2a9d5a2e3ac86b2a51b12f40b6928cad1312fc28d5687830a01eaaa8c1652aa1579e16a82048adb579c2b65685920a1beab41c7532c995a0627a84f108521d643a38473257159fe167824d040959f68b095baa56b0f3495a484390860a3ab3dc54503f145a60a89168acf30e4c1b3565580565952b2fd65f00fd59de01b8060aceb0d1412c567380624d2ab38c41b04bd4b5e96b84e0acdf109400a566da9b61102b35c02d031601f2a77d4ef008559a60128017088a226444b889b0fd245843f1934500fa010c0a09667830a03cc0fc5665867e4bca9b7c09b26de13148e79663a81611fc06756618f222e9ab2fc7fb118a192ab2ec03707f1596e2ac85b6acb3231c3fe807cacaf0094b2ac44529ae0112b29c899088d594622294d7251d4e6e22294d722e545f6015917d27364d2a948c3b32521066604f81990271593e0ba8070ac9b05c41db8366ac9708f41025649829a04aab23c24701120ad2b22c6092abd590e2c7857d0d655906925955cac7f14a4223563d876e0ecc344550588325412b1dd3c524a25442b1cc31d0192046ab1bc2150b4b154c2d254c78036226444b889b10fa221c3f194c707b158d68db81e924dd58ce19f825cac630e1412f562f924e1daab16d5a12b654ebe2c28435275d4fe60189161110e4fe403f562b858e0cbc3958364ac5310d403b5627895a051c095562580360f5ab11c01f07ad588620292e6a93f129c44891610a5a50dc0c78023293d56064439161006255b403e848b2b01189e21884270c4e13dab0fc02b07d95876395861eac37098c03548ef828223bab0cc5850c69585e2e6919aac2b039493253a582a622fe27093a5117d584e26184930146117ab08c7510c69534e25b854129a52d7e1ff92e685bb0c245af410581ba233207ec10505ba03f23b3c70f0ecd583e18586f8ac1b027c97281acac17005cafd481580762052a1dc0392875582621783deac0f0074982560580aa0c9c08a5603a3421f9ab00c0e10a3957fe0f68057022d57f601287e70fd645843f1807f00fa011492c80d906ee084c18991e4abf70094a78d4f1008557e611995f7a3fe1beaafac44d08d957ce44e8442abe3492c03455ef8c1e4ca61e6932890b3154c42c55ed828a55529c3c43b270d57ae072849eabd30a6412c55e78df657964608904abc7061c09455e188560f92aefc193266d037e06f80a4abbb05fc06a55db8d761be2aecc4e70daa1d72aebc5152bab0e3c3c055d38552023c2a895d18866060403c54c1893e530424e55cf8dc20c5c06c882aab9b02fc00a55cb884600d400a55c3a6c20f92037c097003a01bc09752f185860b04ae1474b8e964bc2ae4c17906c500f63a9803cab8303840d7403d807a109c1db927704b556fe42088de81c7038c06f8014ab4b4c5400a558da4a2110a92cc01b008517ce00f806a8b5b009492c807e807b569425c84b70846107c19595bf2b8205cc08681070e1244fc339958d09e602fc06480150b5a00f49c385f30bce082a2d6c427083e16b413f8664ab1b19cc3748427083e1e6c333866104fe571c2d5958cab8f09fc1408302ab8b05e43a984f2ab8705e41db875306c15706adf95a506561ba425c84270e1219cc0bc83b70ea61f1c27984850b4e4bd48f082c106c1169e2bb85a6ab7f1d2c36795bd82f213caaddc897088946868ae9161234156e640b889cab6f1fa4adac899088956ce2b483d8ab6319bca9354a38e2a0dcca518902ab4b05e4ad25405803e5012ad7c0e9002956b62d883fc80df205c3f6806eab571bb4375866aab4b569425e84b7084656bcad284bd096e108cad595acab5f0e1cad6d38f035d01ee012807a9193248446455ab87164a7aad4d2e5035d569e145821316b156961db81f8ab47064c83d55a1a4a21112aacc44500425562a4ac6bd2929247e3ed891eab3f218c48a559d803e48c41eb559b884e107caccc6ed0dd61982acbc02500895656213825eab2700e41fc5591804a54a2ac7c0990199563621182f5007a49faac5d16122cd5626a079237a2b648daac3d31500c52f2e5b08bcb0b922f5aac2c5ff10b54e36012938d0fcd560e1318622ab03061428e557f82aa55748c784deaafb4984abdc89910fa4f12abcc4a710bd55de3f587e910fe22641eb844308c2149c27944f980620fb2279c4f3083213e2a3cc26d28f1558e3f491612ac601a2075c0eb01c2017aabac01f29e555ce8c684e4aae31d84286556f8fe2) (ReplayFast.packedGroup 6 0x1d6c0bc9252ae63224c44b56eb8ac24c62b71c01f2ea149461ec92512c7d5b5e0708118ada7008c00a56c98ac21cac31a56a781d25cc29abc08926ad21de3c58876a6df056c9b755a7861a569aa62c6a5298951260a3944890230084408542fa85e4722b4fd20b2dd5592635f96e2ac6f0534b24560d8f2a5b5aae2d60d034d01be0a4806ea4070c5c9014b6386122d8aa97c6b72a5d4dd621e937483570c2c0d555ad8a8a5a7a01ec5470079551e1c59546a75300e49d453dd87864f72414c2bd1051080615e82008f9f0af43e7535b80424d6a165c2b9059554ee18596d2a91f0dbcb64535f810e593a9a6c5c52c6d4b6621d95ac8b4f18442d3522b8a8e5712909c30b2a7547d60ce935e9a7b052c9a648fb8b8a23ea68ac6110abd332e072922a8c17182c96c4cbf8dde484a614c6cd23e92ffe21086388fa3149c27a41298252182400f83c3057e0af43e884310eb618ec2b09751182e0094a4741298c120adc0948bff08621d6c31c863b185200dc65f91d704be245c2c7857d06820ce414182ff2c96590c97a834f08ae13da65fc4310c120adc21d9329097212ec8eb96430caa1bbc1fe4c2997fe10c4304875b0c76158400f976519952ffe09486091852007c15b8bff2eca345401b91d704be245cb4c8339197e0a0c11e82091a4e34b62b09750997f182412f834123ae10ecae380e9014256b4b218ca38d662fee16b820c8253182400f8bfb194610c43ad86390c7619f433885611ab25a9cbb481292ea232fc69e8089076605e492983671a5a5bac8f98b1b8ec22b8658c8ae10f2a2c6ab53c16d067e58cc14f836299975d446854ca38c1230a400f82b717fe5d8c68a80372abe328c0948ccb0112475c9a4827504ee457a5fdc6090cf62fec9e8c4312d4d2fee33d82532ed630a49e88ccb1a2a04a45fd576b81125d9e1d982b482530afc15d814502512fee2018037079a30a45fd8ca2a7a31824614801f078600c4bb382672c664f446518089286a332a5fdd40d17f51f46614801f07860afc15e8c23004a1f443fb93e6aed35d4464b5767857e0af43e887f700fd5d9600f976387860afc15e80310fa21fdc9f1576184a64d9a969d4170be904a60c39555245a04a2662c439079a516a5fdcc7717f630a46a0875b185233140a792d308c25d8264ec5610c752fee64e8bfaaebb12f40b084f4993b30a46a08c9d02c212f4218875b251a077427a4bfb806e018401b975d06362fec02f57619a823274218972a97f700dc61482b70216350464e8bfb24da5d7e0cd928caebb0ae456252d3803e0afc15c92d32aa95d6e0c2928caeb30e54148575786fe0a0abaac75b2e555d4e304875b0c75089613a8224aea356841ec574f88621d6cba6c6090c714f9e01293e6ae97093c03257498bfe1922321c4a70a52190cb1f9223a4461432ba2d551067e5652b98c0e5092e598a6a4d5a107ad30a6614973102a605340aa97451a92588c23097489a9321fc44d963f18ee327466291c31a915d16614973102a605340aa8141197e31cc64b810d01360b540665731829a05540a0801f07860afc15e97310f9a1f7c43d88972c46135c2218c73192e305c04d92c2ae63009460d4c2987865d2ca7595552e6200943f387e9182e30248ae88992c7e4984ba28c291822470c606574bae9655d43f4889924c2347aba5c3c324525554b9884610fce4574ba29749993a31dc6629747821a4d8aba2c2bf05764eb2a75c2bf057a007ca759554a41b48343305743803a01a2ba0d31500bd5cfe2ac85d322895cf61339632ae7712dcb9cc54309e15cde2a181f6ae63007c15f82b92aba119cb98541b803e506caae573585aa5bc408780ccae67162c1f1573182aa4b4e96987ea91df588c4779554ae5f0f0c91447d787860afc15e8025003611143eb88a0816703dc05952a382ce4a8ab96c40125cd49660159258ae5712f40b684f6a92f0544a4b518582be46129abd72b00be4d5c030572b806a00cc8af824100c95c9e0ce9726ae530ce413b8258ae4f130c0af8138ae4b182419c825cae4704349a45225806248948c156318c1258c48eb5721849e4d9e2c28208a44f489c9b3571f86561c1ab8ec2632e374984924969ca2f310148bc57198c124fcab8bc2672a395c560cc8302961f167458755b9adea56e4938571384ce4af2b88c87b110a45843f2932eae1f458caef531b804a4c6ab86c0bd00295c2e07483fca8c71824a315709804a50dab83c4a709c15c161318900a5730f3c95c54ab845e52ac8c8548d886653e2938c1432919201629b801b08ce03dc0a892710fca201405a57038d9e1c0ab80d2b722cd52b613394aca327183c33a9192adff167457456fd878a4da2b7dc6650cc60e3c30696f98a2a1dfa8e1c4c3238557ce26f918d2be54efe21693beadef10041ef54d9a9b24982b7ac5310885142e0c7852d094e142aa55d4ab11094da6253885a8cd30dd438c833326d21da2331c6690842198a0d5d6d303565252b79c09b026d5bc61e6803b00295bbe04391b6addb039408c56eb8f0247a41c1836290ef1c3c43b9536add31c5439b56e78292052c75d56e589fe0412b71c61d0e695b8635c85c92dbf0c5437b56dd862e576ab6dc0db01fd5b6643191dc859b1b0c16656d786221adc38a839b10ef21dc39a56d58bde46bab69c6bd22815b463d9832522f5)))) (q (q (ReplayFast.packedGroup 6 0x7c9f744d38ad2007c1ec888311ce21ec1e1987b25f237fc2ff885b0c3e12b426684d31b5e057c59d5877b10e15a400f83d9110a1f941de988b0a8e37dc9f7c02527de61dac45c569003e0f6444188c5077a61ec6fb875325f21f1cae48dff0ebe4ef498884b704ce617ac3dc569003e0f6444287e510f645840128043285601140798141044e07e4c3d82acb11317fc97c8dfeb10f0ef4c4390e927ba3cd40b8977505aa15841ae9405067e05347cf5887877a0f0c915875308c25ee4ae492291e6a0cfc0a48f9eb10b03840fd582f8e964be4bd7801f2c5a0f0c6b88e230bfe111444c87e910fa217c03483d709a211849158e109ae3007cb1684450fae226444f8897113621f446291610fc60f6499786192f9e35c2451d0db08ce3cba3c1c5450a8e37fc6fc982f1bed1d2e3c183d325f219fc1de82490e960ab23c1c67f077a591c3c188a2b10736bc6fc9553833a6112451c67f0492579c1e984811c06367423381552aa62ce4256815f1b611d2e13b82750a8e1d2c0bc875324564bc4af387cb0f8e0d8c37493bd1146474425b9253033e105428e53718e2e4dc2b3bc4032ced475608691d4b0ff457c9bc478384921e0c33f83bd30fe61dac40c0250bfe597ac3bd8773003007c3fa887d07b2615cc00587f803e5a1eac88267055a089cb2b47838a8e19fc1de874b003e0924156826725f2151c1de83d302f21d4c91595c90f8e5ee423083890e4a1e0c8e883d7096e494c43d841522c25a1c28e587da5fa4af2c3dc18500f7099c03d5879830a07e2489c0d906ee09bc4895877a57a099c156587588c248aa8c9c43b0b56464ac39c24905694b860a992e0afb705140c497daa5c31cc497057cf8dc61b9432352f385aa5f3a96fc26125e64b7ac38c14900d14bbe04d8f652f064b341a192eeb0df093c2018917017a018ac36d8571e5d61ae1278208ae0f14b4b835869a64a1f4abe2c7532f89619e16a9682b0cb3d0c0a48facb0c7615c1ec44b5895a12d2be6c1612f9961861db815f03f1617e0bc825b083613d2c2ec217040102a60548042839714cc1ca81ca8c030b0406844af8c0212bc42d585b897a04fa464c76b119214f2422c8452c35616600f962cb0af1584bba58558cbe146ac29c61304b5614618c8302b09f1764342584da64a5b8a408c4ad1021200640080b8b097027423f58498a8612dc47e5847a2ea34f2c22d55f067e057c213813ab083196432f85f4aad36104ab49392b0874f1445e9841895a119c0a584deb07f127c292583da0ba40ec2ce9060b0771bbc375851eb0731674534583782e20b5406a581f8056006cc0f8044b06b036c466581faab60fb492c80db303d47663d091d8b0670f3c22b8014b06332fc1fe578982265e22c17c5ff26d16006c008f2eb05b4c941ec52c181ee3cba8bac5fd258111962ff885e88c711942319174a923006c07b93c508ce0544a48582b844e579ac14c3830f01609e00d962cb04b14dc8275573a78a119c0a895731101608e2da83fcb043119c800581f919a47dc47d581dafa63b9ac0dc787177160662948dc8b02f16ac1fe488f889a223cafa58158bfe188ac09c5fd04b560463bb8728b01f15841ea40a981521f323aac5530eaa168ac06d6e111ba242ac05c40f15d5236e47588db11f5602646c89030df5601e1138208b00b0b3c1065803af8e0172c00d3c521b54a8604a92a0afff12b4ac257fd91ce1892bfdc09f002947fe8ff8236aff314dc82d57f7804258b2bfad26122055fce9e29102afe305ec03857ef85821a84357859504155fb60848099019d5fae125823d06055fa60b2813cafcf0f640108e36afcb038418157e38212026407857e1ab1a0f52a61c53124f549ae201926b29860fe2bebc24b2fad577616a95dca7a7051c00d80f7012e4f4a950d2a102615f7e256814709bd5f76070809f239d5f6e1ca853303915a5e256926125ef561444b423f847e4bda325c5ff113223b4223864b0ebe5a5abecc33f04b15f5e1688204afab10cca3657d382d2558403c53ab82a24eaabe8c09b02c6033abe7c09b02ca03329d5c46727555f3625e813aaee3130cbb857cb82f601e2be4d49308515f1e18e8204af8b05b427957c38b2a1b6c10257c182c65bcaa2ac89311c53d9625e94549dab203476a814f02aa3d9276ac80d1daa3b82bdfc20706ae0ad2bdec2c104195eee256814d09c15ee616a81712f695ede1e6840b12815ed61d98366af67106421386388c4f10c431a86270c755596233956527895ec625684a71b69387e29485351c3d489e91393c4af5f007ca66d4cd08895eb63048636a04f409c297901aa03b14a429a901caf57403c0aa8ef6af531bb41fe57a7880e0182bd2c4310c66109c2774bff882a2ffabd1c02b298d5e86258885aaf3f19ecb0c579d80564d2abcdc2452ee55e6625684a71f395e5e16082c306c95e5616282c302795e4e07380e101995e46298853b22455e3e95c8014af1b17f442d578b897a5542bc4c24b00b95e1e36c8484af07026c0b29782af0b026cbc1c2d501a54ba626392e8af0308341a8863aaeff108c00a577dab1a0f5aba9c4312ea55dee20c9779884e18eabbbc8992c7d5dd616a820caee70b3c1035771813604fabb7c415084218eaa2ed45d08915db637780ed06055da61af813306cd5d963a89524a7ff1bb49ff57638862) (q (ReplayFast.packedGroup 6 0x55b4a529167043223d48fb96e4b16f505c38386cd041562d61c18666b15309ecc544601858a1802c59c165238162c61da82b4b15f0b0410240df848e579c06f58a584ee0e8c15540df848e4c64b949699040a0b0416b85950d4a1ab41e8855b26f24c5400a955f01bd3d86274848080f7629403d8f60a6d3118422f407b80f6007c98c856107b2501443d814f028a054c8b096e31dba62b47984f61b14a01ec236801f263215841ec940510f645849b48ef127ba05247fa8f61315b5f64c56928ca6d3007c9b4807ab15b06141338080b15309f418158a580f6614612395e6ae2349849249574ad1b5e4c08e542b82da5a326e1ce11028a053c6e18db6a323028c3594dc3af16368a6d7c72b18e535c61609850846b5c441ec407b88da08d46b8807b1b8637ec00f856907b222143f8942b2aea499c0a28dae80f762948c888850fca1fc443d91611ae2007ca1598a924ce0514c558edd285a5f640d9807ab157579c1139596b153464443d846d07864be47fe85ff22c2009442d92bd00fa099c09297d91ec162966b8823521bd35c611a8d7108da007c1e198593149629e44d8444b14b372c97c8e230bfe111444c87e910be01a493384a5028a368caa88db69ae335c4bd758a380d61fa444c87e722c24bac99b81bb088535c611a92f91ae136be6d78df72f16366ac50c67f3101627eaa884272c656276490876ab1371584b715899a5f24022c4ac7b1282d62061da82ac846b019c236808b046a17041248833055e0aac33a83a304b6184c12c877d06920d3410385e30bc22bbc5788ac515da1e1c0d5581b9132225c44d87e922c21f8c9a29337036650b211ac06708da022c11a8833876a606a11ad899312a624c23680670116092455682670b820a1400f9881053e1114a94987315ae2264017836d061a1fa411a8069106606d44398396b12b6254c4ccdf50492099c00f82090ac20f6443d9897a2c24af2c4ad89504ce624cc40c249003e111444c887d07b21584c4058958536178c104589384ce5642c48c75f25c61e3c3c88b0285670ef433f82b2b0f70b0c130581b849219fc15a55f9862a57e2bfed749118a227c22257238a5e110290cc84d24314d566ce91c31b6145668ac8624a5ef47cc1054d33a22a383412890c09a63220440180ba92275ff43f74901848a08ec9aa48a984920224b3b4883806e0fea40ec08922d5134e13397d8896b0d4412f446d88da240423684b509a6007c97c83b3050a18543409647299a37ec6998d3130f643e2236c4b509a611b4b9492f9103a1854340801f0ad20f6443f889b088a220c473891318e622a48724913803e15a41ec887f1136111487148a987661cacbda92f706c511b645484b509a65c8c97c83b303620a1430a86812c8e007c87c8f351a6634c46fd891300d211b40a482672fb23e7ab91d2f9076618546b886812c8e381aa77d43b09320ff297bc34123e61df48e38795303544ee11d8d3b84ea0aaa64bc0892e4531d61dc9348915331d497c856905aa05c4bda872b003e0f6444188e718e621fc44d83b306ba111416182d502e234ec45495e698eb4be400f84b530ae0f6443f889b1106239c0b882d52f6a1cac22290f918e717fc30f48a9848a08ec19c810f2b1e0c0a40ec14128551f4e01294ee89bb129c26e44d1a5ee111225ac7d32276134c64b446d803e0f0c2d692bd0fea1fa443e806907b20f5c2b585650c3202b442f8c7318ea113c26884b508da055c40e88a8b11f225c44d91610fc64cbac45c7e10fea4cba64bd88b192d6236bec8db0b1030f4c10394170bf617d420485970b56111444f88c52e92382a64bc089310219d404482a11bea009487185ff0b82007c1e197d9265a15841ec9405110621ec44288c522c2216c3f297cf00fa4cbc0928c96b1030ecc124801f055a099c97c8df521c617fc95e87fd110a23cc1ec86490ac2165c969d2d3040d4a460c298448fa71f4c2b0932ca27744ec9485873888a5374040513b849261cc1d982ab04ce007c10485610bc60f648b2887b004644ea913cd9b244e37dac00c10d25f54a462e084d30492622cbb3867521ca4a446fa4ba78f0e2e9a948c3b30556099c142801f2522347c69190e312266204034876102924374aa98f98a52300941d982ab2bce099c00f8f3900fe62043fb98010ec21f8c799942d0a8603cc948588b84926132c44c445113260b643e982cb10f0ecc15558838492579a9d1d3a309f14bae94c92eb285961ee4899298b0e70eccc39585f806e45aa93fc6e90dd61f223a5d27f22bd134e26980890e960ef430a83d3048e0aacc2f827704ea082410282c10db6457c3528594b0bf0224123934900ca60be01b8406a6d3111444c887d2dd60f623c1c01f299a437a33bd69930fd134ec17874b09a619dc00f83c3310e15a41ec888310f6239cc3d98890f06187c395885b094a617c6fb9369095a620ac42c33f257d617e1de922b30be05e415097b5252261dcb1c587b803e15a41ec88850fca1fc443d9161077a0094021942b01e60504c3d955727ba01f40c281f90f6a5ee41b1833f1db961ee01283bd30f6151c86d587b83f2061403e4913804a1f9c3f591610fc601f403f89130085456600f9158b0ef62140ff53ef84f64cca269c74b305e621c2b4801f07b222143f2887b077a0f0cc3b84cb09a64fbc97c8782a7df) (ReplayFast.packedGroup 6 0x6dc03d80a925d63822100c07b1e86053c80340a980f6382400f8ef500d21fa444c87eb0fc61f9c8b094050ac60f0c914807b004a514ca1694eb046208ac2228c87015203d469b92f9040243ec41682712579321e00f942d036201ec64391e49deb5e14bf98141003e0eccc3c8e2587b21584c0396569adb091411d8302842361441084d6984ee59d23f0c18722da589a108c2111ad21f84c2b94048fc30b5403d801f1dea35b43f0887d1c493bd66e681531c2535a616a807b003e05fcc3195e7110a089c12287f10fca565c0348dcd028a36e4951968d25e5084603d821121c109060a68fac842305c4c2882d5076601ec00f8e0930f238920dbc241036e08447a093dd220134d61c295c8842306dc10890df0fa3007c22288990fd201a40a087d0990b0f641eb86278ac211843134c7f82f20ecc3ad836728c6080cbb542119a6a06de1089761036d20de051813c85c7005410f8302846b0cfc1ae41b7836e084433d8241003e01ac3f5887f07b21584171823528c6489a11ac2e3003e06dc03587eb10fe0f64ace824100f60f0c14282351e5d0b8e0db97ae846b1b1403587eb0fc632143f341b785c608440db98bd0cf64f74142807b1bee20dc0a48f9b1a5204a400f86092ac208d431b4837803e0f0cc6642e3836e0904108806705c6022c41b82e30cf6372c03d801f07860a146b483d907ae1584c6497ad2ac23b52171c3b305c620de33d8dcb27ba007c98281492c8a36ca171c67b003e0b8c0a0987907ae02b49cf85ac85bf19ec12485852f7e5e7a0dbc2110482019c9ef808b1e5e19ec6e581b71b265c446cf41b79b9604a403d801f050a35a41ec85612c220b7c22181b72e2214d477e41b798fe3bd40db88369b97518cb5c87d0906f007c6e542e3a8a64d1411387e7055a4584b8942df803e226cc4787e305be0b8c41b9596a7bf62f479783b3036204a400f8d9d18f23cf4afe988f00d2110c0a084d730f20f5a7b3c4310c6a5eccb5c84f491df099c113988a842301ec8708241319601ec9ee9103048208449ef825300f6007c1e188ef245201a423087e70fd2458444c84430a4e401c29d911931425f141338fad030e0202477d8cb00f6053c0a48f6711de5fd443d48ef897a5fd43f388970886149cab088eeafeb4584c5653df8482632c9ef97f380f643829efc07b003e111444c87e910fa01a4bf981491aa6355c7d683b32595084603d8e0904820844975c02500f6632c9ef900684230904bfa8210990b4bac01298c72b2d08460d8807b050a382400f806b2b3a1fac43f83d90d8a1f8c3f383c325d60094acb8313190a08440544c85990a321cafe57f584825fd2c66d4052452632603487eb0fc61f9c36298c8b19701ec7a158c9804a514ca1698c7815203e41085879804a21ec442887f22c21f9444d9878afeb01ecbfa58c5815a0f5abfac01f21c21114980801f088a226444b889b10fa45843f183d72fea02b4a168e08afeb36946428c87265d4b2e25e8179067e572409e87470eb2028c965825e8f0705348d04241afea09043c151e58626009495e807d04264792c45c2ad03e60aba70fce1f1c1e14bc70b586984a619ecbb55739896e05ccb9c582f901e03fa63ac42709ed15560868c74842308442aa94feafeb09241209868a3cb03641bb91e4af0b01ec70456ebadd65012b5cc1412d7155de04d815b019934d603d91108a4712fc29242418a46090469a95772f0a437abf6c1872c4d5e16b88978502fe4402bc2c7d12e2244023e8c01f1a5a1f42abbc07b003e43dcb88912502fe5e2c7e0814500d21fa4abb88990ea6110c29d91389a6b5d8469a558d86a2034a69ac07b003e34d40a0817f00d21fa444c97f521c134d603d8d3521c152b620183f69a6b01ec00f8d35295a01a43f488992fe952b60a281532e8a3ed269ac07b003e34d403487e92aee22643a984430a76446269ad78b00f605147d642418a4634d41e982411ff202241238dfb821a0194c17805c848309046b590049b8709dcb924d6f898655426b5c171011204341d981f503fe06142938443112e45849cf8080848301ec00f8d6f1ad6407c0b88089021a0ecc6fd81ff0a4e110c44c887d07ae1184bf69729048134d6129807b1b864d9c69a4ffb82124de269acffb1a6a34e40b88089021a0ecc155805d03ea003c01a8033071604441814dc384a64d9c6e152ff89ae110a6e1cdc3261137ee0448dfa9b870504129807b1b86401c6fdc10d076607d4155818504ce61ca6e1c07b0112401a668d58d07b1148ec418cd11b8637ec2919405264e514a291c1b1028205140a995e71f3e43a497997dd0a45370e9848153036e370a6e5d2ff311506de00f981b088606dc0e087d29ad321ec44291610fca52b2668c01f05aa620c6b48dcb19a2333cc624e2587b215841064d6985aa01ec00f81712f7235a43a8875b1c4a37ec87495e71ada089c3f0945310fa05341eb8f9f08c25e12712c2d5003e08342b083d9110a21fc3f2889b088638946b6c01f315535a600f8e211ad235b4c62c20d046b158411a5879a85a110c03e80f30a4e61e2712ce110a6a38923e8c75b0862630cc5d842708c21f44bbe58c38eb66306218863aa95b565ca5692bcb17f1a9c23f58bd8cf65d3a6d4cda91b8d55c625881932ae162ee3ad8626b173063ca52544780c2511c03251f789f2))) (q (ReplayFast.packedGroup 6 0x10549c05977806e4592cbad2b72a394a9620292a4b27f2264c9f8896b24316c4c9059738e9e5ecca035971886660b60bb8078a9af089cc16542d888a535ca16596f813a4d82cb6c16f00e165ae97e9528b2d3098ca6658a3802e628a922d45f248a460acb3c661241a2daacb2c14109c9560e2ff9582b2c71ab434e8482ac2f1954b0b5961893a0fdaac9d5932769144e28993b4899f15a42ff83c3248621f442f84cf18e5657eb1680012a516576a0b80ccb2b71674ba451bda37a1b64356847eb2b30d2c12f5957a7ba3d0acaacf69032640c2ca9c659071a1df2ca8c00f00c1653e1c595c0b29b02bc7895949a38e651cca4594b87160a0aca3c78f328d65263c38bb6b28f1e545fc59458f122eba5d8c7870f1a2ec2bf4d107211a119c7a353a7a05a413c2338f048d630bd4358849ca727007c9d383da8a2f495428b4843908601fa32ec1932726456ca52455d8cba08842ae44c7898e5fa2919c01d246648b4c38542f813650baac6d58d2e55501e3a79406b2875ecc27a5941887a19ac33287710d1564fe40991610fc164f621c993b806e0fe4b9f8060ae7311e4b9c5939830201dac9bc19d260564d65ab87c4a6b315149ac52d5a5aa647a9c1c7512b614b86131969d0fde1fb4473918d270610449705933829a4d12c98c16900f1534e21894d2b25f061ca52558d82fe026cac68f64b25b1eec2f08704b2570c9436687bd0e0d64a60f883232dd908de8a09507046d5e3e184922091b71b942a988da8d43120404d8111317e1a848d493152f1e032408497eb0416005436c92b8af1f120404d98bf0d4246a4a05978eb17f1a64c5f46a18d621a8423f5925b24a441c29490e495bf1e1c56f5927b1222c1ac92c52b0a5e436ac91d10f21ba14d487f59218c0a157aa63c02b298e1112c8fc3cb08565482c8ed1812f5753742244f4b9e965eac7334f4bb23a3ae40a78f4ab23b05440a98e3c86671c64199591b8b220822c8cc20906365fac98a97fab22f1d3cad8591597822d242808bdab2270534034591188b603a4052585f8d9e1c1aa8bd5172c3d5b4e200985e9827111444b9161038e354c23696d3321a63ec13392bd18255b4eb69990f84ce64361618258ada70f2c222889722c20b14b69807eb21705d493759098492641e2c28206b20b1114a6e9376b2070584c7858ff8c0610c4a90585b885a616a6a9d8fd1aa5616e2c18b5eac4f0b0c160875b02f20d92af4c28505e60b9c160820d040a162c12b55639132225c3f49161245d52eea9480012999071e0e382851a85013e02780148d5f1abc35082c1041a08141278594a55b59c403a4d4385e60bc4161825904be183c1414cc780323296117965498fb02448d64c258d5e1a8416091ad31fe165410641c799c2071c6634c1d802e53320e3d8fb038d302e8b19554913b2264ab18896838f22740c381c7028a4e3460e489d993e63ec0e392ad0282302c3f387e922c2226460e8025271a50dc0c2889d24c23292605c14124ce4d140b28c0a913b0b0c162985a9047099c12c41c79892071c64f8169255918062199466838f57a462482f105ea04840d28187038e025c3009627102e22749304601a8e263ec61241c7830e0b140e3808512620054011807d22c2225c93097f118f9071e0e38c7d29c6302a0e3c1871a86309429b8147095a52ec41188b7038e137c07984610c01350ea718d42b203458444b9260abd331242198075058657a4c5754bf912e111aa5dd16122ba1f82956c2f105ea0b0c162813729765e526b0d4bf0fcd329616182c5194a4ab46b058ff849262bac7ec2c32ad563ee12398aeb1f310c49f458f7858a245ac7ac2db066563ce04b9448b1e312f4bca58ef819e0c7406958ed84921614bcf835b040d63ae0049584b1d311e49a1842b02fe12dca27954109ee156c8b657e981360d0cbf458e78e82638ac72d16d09ed638e3e587c70e021dd418158e187fe635ac6ad8d521b915762ae85b8b1bf152c3e358dd8db61acac6dcd210d656366877852d21e9635e2c58918b1ab14b486d58d382a23a0ac68d5b724cd0b4e16998cf8b12081ac66d6eb1c41632e0bf84f6afeb007cbfa58c9a34a596c10458c7a7fe5002c58c1451efd62b60bf875b2f2e4f8621683cb02fe1d6c8e4847926864f84c45c41f09ed45cec159172b0f3162c1045821a3924d0c2c5840cafeb5684c315777aaf25ddabf9c02b088a5f16a6b9428af7f1d6c31357a5aa363abaa50c899112e226c42d887d29415e4644c889b0fd221f43f193452c4a02b492c550f885649a4af085610afe187c97a950eaf0b14dcb2056eb881a4f1ab5cc74f2f4958762b0961ca9ab5354797568d8e6231ca209c41327255a2e18a8232aceb5004c6155fd828a01a43f488992de930e629d844691cb2394a2f44cf899e0f5261bcc39186e0c0aa75c7611d69518e71b93c51d55514e1b3976903054f7e1de854703fd4c160a2814f1dcd189e00f87e910fa01a41ec83d70282189a779d8211de54bae26b8f3ca45319f4c585227855e0aac1da8680a2db1d1cb454efd8a6e5e4277ac53921cd36a6239809d019d2f5e6d48153028a36ca5b0cbd717a2171c5b04d37804a50a2643cd6d0411158e8de86ad09090846a5d813c8403119c88140dfb0ee046a054c2110152037c10096ea81bf06dc05480890b820f4c06f40a98422) (q (ReplayFast.packedGroup 6 0x90e1218f15029e3f82121c15302aa3bba08ec1ed33b502ee00e80ba822b04540f682d52c0a082208ac35706aa045419b824303e267eca0c811d05aa2a340a981551dda098c77c4337957a2a2426d8ab4823b07c4c5883b50aa1045612181f1023a67ecc58835506920d5c18e8ab3122a2a4c5858af5159e2c3435b87151236098c16a9929022a203457d833710ce21b4afa814f26323f4248dd8b128320d541a49011154605140a783811f6a5bcc7a64915b3f60474576835733f6090c55998b128322454577861d15d61efc8954915b3f6090c55981f106aa0d5c5778a8d0c3a1e1c551838315e1090ecfd8ab306aa0d5c547811d33f662c4a0c835506920d5c5728a8d15de090c0eb8381154618745858af5159e1e4c35b87152dd2246c48a890710c663d4aed4aa3b16250641a48d63202235c40a79a031e99090e1aa834904861874551959502752a8e03382d52295090e5858acf15461e4c35b8715066a567cb74411db3f6090c08e514b9e9a5b9c7da411da2960472121d9fb0486511e0f6811c84871b44cfd831d2d6a1c1c08e8119074e1eec3d3805500965dfc2fb411d8da21ba418e82c12d6a1c1c1db83a7023204746b88243288d6816b378d70b40702f4b375a01863a6802cffc31d33fd59beb37821f04b167ee18e99fb34030b5408d59fb80b6082257fd9dd154e35c255dcabd15762a3c57f8ab6b3ab0c74cfd566facde097abbfc2d9017a0d241ab82c10dda35c4bbf966f0e524ae4cea58b1863a62c4cffc1f133f567f67f2814f1e3162c61aa835706925654b3884f4955308f41044aa7b0761ba43778a9f1952359c5548aa695e762c47f04a8f95e62a3a56ac4671dbd2b4e569814d0296390a569cebf02923d42554caa915a6048c548879315312b4e56a879315992aa6550879315512a9e54b8ad302462a9acfdc2d5023167e68068eb7028a3ecab52ce372d4a3aaacfbc417084a18eabbcc42d07c95dbebb78aab2ef21482a0cc3492ad502ee0aa955d283202ea464c70f0a020dec464433586e60cd2cfac9070df167ce280837b2d8d26064c08014b3e32a6454d8787152d67be2f396b4abf30a1cafc4b418f261e245a059e98a5a14a47e64b5d8b8216ec5ae4a8595222a142808a9ab1171054c454af7a9864002579c14115e62bda57fc793220d2aae20a84190a412a7ecf48aff155613f454f4aff89fe140457f5925870206a2c91d9253245608e01d843b304567b63c98b3ead17105c21184f0abf3084cafc55f784265a2c18a86bb2bed31d620d8c74b3d7141c08259e9960e2be42838aa0b3cf1ba437587c0b3cb16142fd59e3ade216e2cf0c3810421677e27b8550b3bb1bac1c18d70842308440d259d9b3b229c2cedc31d023108461088136b3b317244dd59d789b6136451b59d584465c32579c4db09b22bca547caf7152213545474af795322bdc26b8b04b297086cca5486586d62192ce9c445111655b2ccac14d261164f6c9e9994b037005cc0d48e591ca11123e9c18f0fa567460189518a807007ca019436b39f4834a9259cd830e6406c80807cb397063ca4e59c990f621fc8b0888711365294ab684ff0885455635c86f890cb0a248aa88650731671e2f183dd0ac51c86390877aaaff119cabf59c584360a0ace1d14d30a64d82ce0c25b30a6106c30899bfa6c2570c35986dd04195af6bba97d90149533e29b94cf24c153f620d94fcad575aacb5e8f62b37b47a41c781a7035a2dac073813cb377063c7de46ad8d5a1a7423f59b981c266de28a81a8b36b32fc00a83f301de1282cd9c17b24dd52ae00d94aab363058c03c59afb27e4982cd6c17b28d566ae00d8cd0b3535eaca5252b588724ad2cd3c19f03425faa9fac603087a4fd2a84c87d2a11669621696f6a903520497359a1828a6682cd1c0012c5957f600f95fca97f5614a5f59a1a3421f9caf6599f81061022ccec031331d0cce4318332b3374ff48ad95dea9e300aca785999884e4fe2ccbc45708aa04f2b01d913029a580a94fd1e9253d1cee109828704651ce639c868d0e750e86160831b06050e761d082db07394b7e1a392dea92b1af490a9494a38f64b48e399471771665601b8401272a01848e6973f1105664e8d6999182ee0242cc7d43729ba5bd2b9cc42b2e716526200803700c54b260c492c8b25b1d7cca44bb18f1e2ec2a03c431280d61c600e9870a4bb09fc92e54c38362530a80ec537203958361b4960cb24315f4c90578f864a64b2a41c09b290530968db8c2486eb1b24bc7433386ea0ccacc6c43527050b4e12682d2a89f12fca27585d8cfa5842c24c1a130915f8e2ab985caa8f00ccbf1545781c2551a289c0ed0a2503a607494569983071c660537f82964dfab40c17f2d014db621e936cae6b05c4b9a526da87649b2488d27f122102d600c80b4aba707ccae95493884e524acc5c721085166265cc96cb17d9661e329851aab13025c0a59588b30b1b5c10559838136520c35059818db2120a8bcc08922f165fec809182a6c712f423c92a3238a07649b151f7a2c2221c8fb597d8136058c2618185027165b6043996ca67f099c99f597ba2c2216c0049436a59349c4298814301ee4b22935c03724d565e61e29584a69f05340c3934f0fce53cc000800328915dc60d183452ee14fee304843127f54e062008037049e162c031972d07c6) (ReplayFast.packedGroup 6 0x3e325f8c14f02923d8c053814117e23df4b33d7630eb610c4b3395bd09ea12e4bc3977aaccf151c7d48fb12e46189c44c4bf197e2052400e8fad32d23db25f8c14917e12fceb33807c97e32fc47be807b1f592fc63ad84451132189c7be4bb397e22fcc3ca8bb2aca7189cb2953898d561a6c3939388ab1b05240aa8fa6971f3cf40a68ede971b4adccaf4b8b85da0ba40d646298c5218c42144b7785d20bb40e9813303512dd65c58b770f0e2dd25c5c78f0f162e2a5bccb8f16f21e545c654a7885611e4ac653f5a94e4fd2cf7d95900f167b61be837f04c167ae2128417333218e2cf4c34f04bd676eccc99f6a92b0c2ca4a47498e7a1d2495c59998e8a1d5c95c541f894e1cc4a0f56cf82d251aaaf9c2f705d2095aa96c25b0532579a026c04d10020052491c3731246065c4108868aa1b084c1458232a7630daca9645098ec24c7c32684110b2e14242458882917712dcb6748b788ce0f0c26f88b71176216c43f85fd27624d6a270c8b910be543427054e580025392a2fc529094e57ca549d5ad22bd23a621e887b33322a4a471c26328be238c47491610fe24604000961ab3ab14a4b2059518a1a099c3af8666b21f00dc2018062b13710bcc1655a58b16601c9cd4e2580365684712524982c649ba916d67d29493f76304843508513f6e3d3877c9dab1c5419a4ca3a46e577a630c21b321e095a54dd36119452a5e1179656952721ec43f95811136149c2214a8781de551a04ac263012a401a400d5e701325faa309c6130682097a04ac8010b220254c4d8ff290ef0274543412faad60d04b214095b1fa18247ee8cbb04b61614ab5858f0afa557c1a082671fca0cbc7b19643257221dc54b8095013a3bbc0a498710fce45740978d3d09623f845498fe2952f5a3ca8e8dc1122e3f6a549d18b087254747ed4a8782fe0b5423980d290ef32ec25f92f508ba11547f18fe12c7e4924aae99131dde005caf382d501a2013c6e04801841a019c13197532eea59140c197811ec655ac1a0860904b60e1476a98fd050a0b1c1678351069267dc31a880101262a4c54c8a8b0d7e0a34543821b04ae19e433685ef0efa2a5c54d831110ed2006ab5832f245a3fd47788fdd18c2007404b8467100148b69848fe11dde3184916987098c334f49d68c61012a5692ca1c6092ad610d4937858506a618eabc0c609085a55ac2c89780b2530094a55590f85d20a0a449c03b0b6a0fe2266c4cd2b05212601295970fe64602282c26d11c623a447385051126212444f915305221e4422358f581c60462c69c40531ad2a362b0820501e60b1c54658b1849e579abf2c7450d65321e04f8c86a577180c2a58551087a19bc95d577f85720db48b7d16f2be923263c488c8ade7219c427953a8f371e6ca9256e7862247be0da8bd291571aeccf588ab0df12d8e18886bb03722d8c8f79220aa571e64a9556b7837e02b43ca952d05c2480ab38c3250e091ef619287bd30bd59be1c18b6aa50b070c26c92852a6d54ae18881c32a56576a475c6bb089a23aa9c8c38b272158be1c597e4abeb1b0c8a055af8d9e5c7a1bac37523de0b72acfc0db020503be07795aeab2b038c03b54c181b206ec16e544781b60402918c6cf23a1462622994c08e431c849058638a29706043ad9942a27b391467c8b6996d2354a7dac4e708fd3d7e2ff88949807045454a4b699a4233840e3846d1df22da46018025321e54a25b4c1c716d2338277cd8fb19c139166708e4518263482731c1c71a41391662482c3058246b412c8d7185320812612cd4305863092698d13d25313096c57829b04b12f8e124820696d3021c6124b5596aa2da43c587950f2e2fc259cc26d108514162ff88e311265f3c474884922c209b48a9918101020a44147836f31d61414b5b87172c5d2c3616082c523112bfe4ab878f12a52aee0bc81fa954f14641c780ed0efe1aac2514a8f87fe4e1c20d860d07be4b9c22993229513006c01284452a5250b4b2b889704260c4c8b0873b00fa20bc09bc37701b2479a03bc077340104765818b050f0e2c1a05ec3b7074a075c03b99ff06aa0d241ab831d023602f4b79966f15fd01decff807706aa0d241ab831d33aa07b40eb83a5076e0434101811d101a014409b480d89e6080c36d806107ba60cc242411d80ee6754086820303da1b6c160811d101a2c3401a8060823b0d54cea810d00ee67fc1d983b72d2a0d5c08e856101e60b1c8278f051ce60554546902d277e162c3458a88823b0474cff99d503da0edcb4a835506920d5c55d8a8f1d56098cab59102826f0b040309951006a4c5409b99dd154d2c361ee848096173f4ccf48fd087b7007c91883da95f72ceccf68b3c95eb1ca495c4af386fe0a741df4acf86fe0a7c1df486d8d761adc5f1411d90da02f43748349023a505a55ecaf31d052ad61c1877e95470e0c3d383be951b00849ad84671a612a2659c8b3b09aa2cfa48dc2431cbe634c71841159daa04547288e390286398a391c723230d24567248e83029638c2436c07733de0c74a23811880ef01dcb1c807701921b74c58831d05822aa408c880d874a457c1d3c6a709050cde19b8f5f1ddd0cde0a381511db101de16a8076823b0e9cd024077863a01dc08c4115822a3914716411582a2051c7154077823a0d541ab81f1151e047408a98b106aa0d24755967100ed))))) (q (q (q (ReplayFast.packedGroup 6 0xf2c2035787a73e5472b73c3cb2f6d5b0e3698594acc71204b31569387964232b31d7e9128559261e583cf00260434b3154ad810a058c0385409a11a02a475a520981b60c5c90486f8a46b530cc6a4bdb85da48d22d9c0372959156e1368ebc88ef106425f92e733020f7a075ce4d1c6a052c74f40e9821a03a42a181e503b25b0ca04841b08321054b4999110b661492074c2c5021a042c075841508724b9c1ef940901d2115c052819d2f9a60ec28f872526c103ae162810d02160f2c07592e707be502423b8457096e550405292930ab60584bc340eb883603ac0d08aab0b670e24b2440eb885a4a5420c82c5001e0434089915f26ae03acb7381e103aa07b428e80e93222116c1fc88930b5e4afc2d986850e4a47843be8bdb07c65a8c36a87ca97b72f6c36987caadcf4a54162800f02165fac03040eba52a106416281131556146c0ea80eb01d15b0e162800f021a042c089854303de01848a796c32812105420c85252cba03a2a04d2e707be1b64a0456c382160b1400781ef00c21bacbf55649871a0982467c4b7079611dc23892da81fb14f446780fca3ab150c8ea561782be067495f558d81aa612c06655738b0a3abaa83c09d025d511e00d9250a64759f48c1521f89c222628eec2c50146590a8aacf3b0a563cca61ecf510a5e3d22619d58d243e3c525efcc4d187a55cc6194bdd844247b433048a3914641da5c4c4c12c852ce65c28b890f1a2e0a3b5c08d15d51a36346876a908b098c59c826d000221125edc6cd26461c225eac3ff270d2f3e0579a12973f0c84152923e8d27187435f85c92dc2242c48288d511a615bc349964897371b342ca45638db2158a4f4c9eb0f2a27a25bec24b2f8e01925b2c0332ff52cde07280e10a4923de191837f2c5e0c0c0728524901306dc730446f889a511c404846e90cb1adc3c986f88e770dfc14b83be8e731b0c8a095070e750c2618480ab0d8623da16ec0db05b91bf65be8bdd2d862e6c37e890f23f62414469890310c62eac5e38799062221945ef8739166e0d3c5cf836923b91ce60e184d9073a1ce4146861d16ca080c5e7486586b62cdc0e1839b06d20d445cf46fd97562f1c3cc915516ca2df4b708bcf06221be437e868d0d6e171c5ed8bdf17aa0d44b0b8b9f10ca2e5a8aacbab06221e641019155179d5b0e5ee8bc717561e64b078bdd17561af418896c312091a4606e84ff0f325b9c1888873120e22bc348550d985218d2a2ac6cd2f1d188e1868553042a1b1c8a0884b10a2236446a883511f615bc119950d0bfe0a3498894550c455b6eadb806cad9b036cb6d8807101e476c4878691891e1a4437c4157ad9a055c40d8868adb35b64d095a15a8760ff2b52cee1163639420acc157163605625c7d6a516362e3a491c1231245684e18482ccb3f7048ccfd5a11816202b44af42378d8e08dab58d6b11d01683e0568f3ca2ef07b48bb5a0b909a54eacfdc0d912455b66b6c884ab29f178c203563987ba23e422b80e3002a0144b1c42218cc208843335935885a164431b52dba8f64b6a075c03700c203ac9365481885a5202c96d2cd0b7551de301866d0cc14b16239847b2589072e07981ca96f3162cbba468fa6ee09b4a3b45758cf21cf431945718ae21a3c2ba4b7596ea2de2c34d6c12c7d5ed63a88fa8ad7f653c0fd5263a68647149349262ac9b007cb0d55c1a68621dc9b04fa985aa59325f8cbe917d61e545d64b1b97e2052458d8db09953151cb5f4c7f83f249543844b1bb3f613ceb33814f02923d8cac681411f523df40a781491ec6599c04484f3272a05041d981f5030a48b47c644f382923284b33814f02923d8c1d98285227a13cc044913b22bd13ce0a0958d2cce0a1489e84f305f632a40a781491ec6599c0a0958d18fe13cc3a98b1a995310ac2029a0509ce0f7a58dc3a90112091cbb382ab04fa1a02406c33906b913ce0a080a70292053c7b1958d2cce0a1489e8fa901120ecc58d854727be07ec0898ca9192213cc20a84192b8256b498a915f2f6a203455455c1811207ecca795c105660e1c1c783612d6a1f12279c4f324a613d4ae084b9070e23e41b04ca98112151c0fd84f327be10ac23b9253329e5704159838f32692c6e0a48fb1028205240a78f632b1a599c142913d1f5231fc1d98b1b028205240a78f632cce505cbda4b1b96364be47be842b24a65a7a58dd2f901122b84c488543325a1a041298b1b2b920e141554b1b8112682c58d8f81195261a2d05cf87196261a620293569f53682c63fc43101121d6cbb18c7f076661a4b5d83672b9219f49de96b51f623ea458d8faeb41711b47d657c984c65ebab33d7c92cce052400e9a0aa98b10acb7b847108ee5cb401b8401083e12ecb4398f7298a1acad06c52f2495682ecb48facb4134664b8195e0a497492cb0d5a07876e4d62d02c42b080a58841ef85770b0e11c497a916d09e9599e0a08149029e3d8cac696671efa50543ad85912ef6630c31a94070c061a22b33c0a707a6599ad01d8a526ad68060c299a8b3ff45842ff885b001246025f8cbf133f705247cc58d7aef613d2be4c1491ed95e1e97a97c8ad0f1bbc37683f4ab4b586c8b1918097e356345f8814f02923d8c00e81412b4a3eacbc0968f1eda0ecc97c8445112e4584012942d2d0e01f40798681030a151c0fc55a582922fc4c6b83ff2b4a) (q (ReplayFast.packedGroup 6 0x25ae21283cd0b820f4467c86f105ba25ac4dc85b70caa096a4dcc3cb079a29ac2e48a5f329e28b24b5c2dd0de233e42e08d5d030225ac535969314da26e43c38793064229bc529923f03e625324b5c3d1079a16dc1e883cd2436194c4de89bf0f0e270216ec5c107a20f3416e85bb05d61c2a16ec5c10de20b7431591e304110b762e08cf9030229b416e8a6f0f1646cc50b42dd99f229b437885c11aba109420b82dd142e515431d42dda3e627d4361818107960f3c00983cd060a1e5c529919f2e0625ac0688a3b244202bc4298eff0fb20e5416e8a472cc7144424d46f183021704c0f8cf91aba0f441e68a69243616ec17982eb05ee598ccec86f114360efcccc93f92e5707cc4a84cf98b825cacc0f83cb33c233e4ccc59e1884a105c31c581f884a1074acc981eafd35fa453859818b8a26ea378ca71072606041e583cf0de21e3ca048a6114ea1bac38d8cf92c855cae2e08181184a5caccc099f7041a478c36b9a1b343a67842e1878f14ce687e375871b2571687650e85c31429686eb9599f734330d5c10659e1b3025cac2e099e1307263544a955f5860a57d2d0bc425083a67ae5cf8321159e19aac1cd83914556786b6a9981ae561704cc085c50b8e4bdc53159818b820f2c1e6840713615cae2e08d5d2e561a22cb5c5c714615caeb9591d6b0fb13544c3572bb0fa08148d1862b03021964a0c96e70b8e29dcb958a78b0fb61f4614862b03026394cb5895712aa1e1c4a9596b8b820604c6a98cab1cb19648eb58d587960f3402c840ab19728c45198787146961f62e08d5d0d11612e1e583cd19de167468349e993d2276ab73d6e7137d60e62e18a30b03f0f341e885b7079633bc68298391a0d60366148204aff729c453497e98b8e26eab31c425082e484438286cd0c6535766ae8181084a0f2c20e96631a0a5fa468386712b315fa61e583cd19de1bac37483010dda108c20e80130b3a29ac53787870f1e1d845368a171a020ecc1a6835933c24a5ab49d69314d927364e989cd0b8e269ab31c425082e598c61299990c760f3c097572b8f162872b73c9af0f2a26f2b49ca6b0f2a285ab3ec40b2ccf283451887951465598ec7e99eaaa1329d4538878f143550265398a710f2a286a9fcca5714e61e4c5384d5f94ea1e3c5384d5d884a105c9d04c8994ea1e2c53941ab831e50ca0c0c1ab2016060475a81ab21ca071c2128423082e10746449693003e5c449fc8d5f1aba5a0423085272ef94fe687296932e22441a644c3cb211a4394b88801f0356071c211841707a20f3c6a4930908c205040a78f511912639239dc3210e754f56008801312914e8e20b83d1079e45b4b954d5d8846105c1e883cf220e357c6ae916d319516b600b85ac83030f340c090b5006206ac7ff841700f257440bd816921de3cecc798fa4a6bb43bca4b90f4a4030d4c12f50fd851a28bc2f589ba91f767a4102422d8fea54243fb41818302416420b8075010a08b41e597cb2ba264c447d90fd1c2e3d44a388fb8a1fb55f4cd78eea91f737ac84b94e31f1108b60d583cd1fe200c411644f384ce54a20c0c1ab079a0a1427981811fe223eccba868692bb4adca9448fb835606041e697871fe120be113936683035a4c1e6882f082e060403c482faba213cc41782850d161a1c31f8425082e2574cf788fa92bb105c03a84f3105e0a1434581ab012225747cb824f13613e5e14689c692bb0a1441781ab012213cc3458445112e45842f880570aa22574145916692bb25740e289b491f7283490085f10bae17b450a89af142e2874c0688fa905f06ac0e395d1336649bc0b4882f33b61584222975100423d44c9f8eea905f3594abe8c888fbf00c4cb544f3945e0a140d5842512a2024402c89bb07ae2744146995914350f5e20b8078830306040b490c9335e3e5a135c01b2caa4c9cba841ab89e600c40d5822d884a65aa114c229045a006cad083d707b200c422287d72a2e54a444b889b0dca23ec1359161110e1f8cc0f88df26ba4cda279d693035613cc71293d483575a4c0d584f31d52020c700801b079a42d421293470fea1fdc43e87e307b24c9cacb4137826e20bc11944f3835610941e684f301121f7c87e8df322fb59f4c3e50fd87960f340d584f301125a4c0db85c108164e8c1e583cd035613cc0449693036e170420589b1054e28ba3efc3cb079a06ac27980892d2606dc2e0840b003e109420e90b51c024e8cacb917d13621f7c87e82a727f14e8e2e0801f044e081410491f30ac228c41ec85c7274513ce279806703560234b498423082e0f441e583cf0026439498481412bd61184a0480cf2cce5fa4bca8d5f31c957ae00f8d48a8135a4c8729309028213cc0098461019e3d1a279c067035602341e783cd021a57ac0f781e103aa015c8728013084604e420e851d0022289c5148997130213fc2798f5491c31614ced41abad2623840d59059079600441e696e7048e5e9a470c5c1035641640db88e1236e3ad2470c41700ea2382985c6dd090923860d59059079650220d5c417079606ac98588e12cc506ae0d58eb4af9b119caac53d5882e0f3474d93d51be506ae0d5969187960f34204894083574394be389412d22044c02d81ab316e254a0d5c9412f8e5a4cb48805b1266042c2e097af051a06ac49f80bd12715a46008969112a15f1e4a0978f879a) (ReplayFast.packedGroup 6 0x641c4c686cb090e1d74a9e89830e3e263c364922112fa0ccc4255907858e25d44c597fb029225fc16e818107a20f2c1e7872b0f16263c1b0908923c21cc43678f15015e260ac5ac9751316467cb8f86cd131217bc1054975aff605244bf82dd03021e543cc878f131a261c4c7953d22a21b5436b8975130625ec5b189590aa2261c0f7892eaff705244bf818107a20f3cb9597fb13161e3c4c789890dd65edabfdc14912fe5cac1e883cf0dd22624bdbcc2522d95cae0c08423082e0f2c1e78013131a13dc3ca898b2b5e505c3679681819a1212633ca7114ea1e1c53949b58f1a29c24d6c6d509092646633916c829326d40a48425135a27d44c849ad83ce25424c8c9ad002603344c849ad83da25424c8c425135a264421180132d0204e40ed8950ad032624211841707962454b9584f4936b109412d8149136a0a744a853a38da66612908c37f316926d621289b533da0efa4dac31906460524212841733de10941e5801304be0d2c19f89b4a40f048c0d98f62829305248a3c42504be0d2490382049abf0c641024991882e2642579c0d906e91a0e28a91e882930524341829f884a0a7c12d4a3b87a20f3451d468385ba1a2c0a4c951084a65640a4456d94c2187453941498ada052416e8423082e0f2c00980790d062bcc15483ad054630cc6ae91f32ce2484436780d309ee246a6aed9d914c130ce1e883cb2f852bce2b68149084a30cc6ae8d5f15e6096a6afc3d1079a0bac19085bb2ff5357616e868a986747cc192921106ca0df41df48558302109412d825f15e619641a6832514dd1a0e34182a913111a0e16e868b131115b61d981e703b607b40f982dd030221542b68989130e1a0c212825b04be19641a6898f0f1226322b6c41700f2004c2118139079615b448acc3312292156212801313ea03322b6c417084610944d684f482930b742128423082e0f2c20e801321423414681856d0766079c0ed81f3206604e47c180791d0e098c4bc8149029a3c64b4090908adb0f2c16e90a1242e109420b83cb00f23a1c2b6897904c640cc417c29d04b515b61e58fe51a063414cfe814502a63e0c84884c7274611ec95c42dd83020f2c6ae82dd10aa20bc378837f0ada45dc83e8d5f1fca0efc29d8319228e485e1a5949aa28f0f2c7f2907d002649bc0668e8728ba3c626afc3cb1a063414ccc8423082e004c0f381db03e649bc27a81391d0e42447c18535029a261a2b6c82f0ada089c65bc3cb00220f34bd397b694df29bc65b8a5d0f0e296a65bc78d0f2629ea537ca7714f21e2452c49f58692097a4efc99b130e2814cfd896693b70f2c1e68408936b0334b588988905f20bc2b6499180f2079c03a4855932221542b6822705ba35740c083cb138a0a1c4ed8a1b184a20bc6829999143e468c50e878714de288a4d7c3d1079a19548a349919aba26424b5ca0d12d6179ca0448559aba21544c8497393be25ae2f185e12ccd21566ae818107960e544b98855135e16141e58cb733b521564b9856d051a25ac0c08855191226d4c0f85ed13e932ee65d8a7b0f22296a65dc7970f1629724faca330f1628d242ac97312d60e4c0c08425082e215431989dfa812179c517485592d625cc2b6866d10aa505c113990690ab06041ca828b07260f441e689e92292654cb6596930e1a1c9427d821513be21544fa8795294614444a98a091342292c0f480dd1246262a42aca7712aa282c52d81e903ba07bc4c689a310aa25c24efc7970f3229da4b9c1810ada0a2c4b583931aba25cc4ef89e914de5022533c9f514ee1e6452d49df92e60f2c0c0839505ba3f942b6828d051625accf089d50f2e47cc6ae919f13be29bc4ec49dfa3e65c0c16e8d5d0796004c0688f1913be28dc057896693bf299c4ef8a6f8cb21a22533c0af016224b40f4895892e70b740c083cb0ada0a344b58013136a607c8f989d50f1627f4b81919f01a2290c90b8972936b1e3c4eb49af99ba0e5465d496b92d60f2c67e4991879640b24b5d8fd333115b64da856d0dd245ec17399988adb26444da91d705ba06041e583cf0ada54e41c6952509f629c4188879914ae4544288899f149203748d88fb5147915b60c0861505ba25ac4c889af1abe0f448eb83cd0cda451c2b689bd0be228c22b6c3110f1e299c53786b90aa615b26afc425082e18da4d7c991136a06043158d5f12d6160421283d1079e478412f4991932225ac4d78a1b33ef17c45064fb58daa3ed2c0fca790f1629da4dad81f136a25aac0fc99112d60604b7389bb0bda26c2a51c18113ea1e543c595d714f127060c08a1f143a1e1c3c98a232bae284a4c8c96b132226cc4dac425082e18e42f299f6936710944d6c34d04bd26464c889bb135718ac104499192d60b746ae8181137e26ec336981f137a1e1c3c989c1136a0e0c3be87812bae1c3439284fb0a2226444d689b301ba686418c89ab2946484ad0cd23f036207ac4918976b03f25ac4dd8425082e178431d4cf993760c8450d4a478f26284a4fac7950f2e29624dcc96f0f2a25824b5c2dd0796421a378c42504b50b762e08cf90de20b744b5862b13720f441e68a6b243608224dcc6f112d6309467c85c1137217244fa86eb333128ee32985b693eb18ac0c08a3b0f1e68644fa4a3b87a20f34537921b138127d61e883cd142e486c4d749b98c56309452f86ed3331))) (q (ReplayFast.packedGroup 6 0x11ecad7941701a511ee0a0801332b90c26b4983090dca05040c08a67191e4c2c1c99409014e1e541e883cf099611ec8f08a0905760da436480c912de0c3c0df815702462684a5185130cb2292c4f480db043220ac43391de8d93029c0a0801313f2033418282cd1096218c76a89a106c30e3c0ec99b886131b940c08c8f14ce0e4ca04879507960f3c23f91a90dba54ccca989f9149627a415c8305059a0dac10c884b23ce03744d082dd871e5be2163c18107260f2c1e682dd12ca0b1c47084072ccd0b1e0c08795058e0c243ed89f8861305040c08a67191e4c2c1c994090f2a0f441e583cf079a0ae418282cd10960c244dc8ccb14961214373869b32a627a41b583612dce487419396930d9208648f3430983021e545338c8f07960f3c0df84852a66292c06d830891c305040c08a67191e4c2c3758393281230943ca81490846105c27b8a3f09b60f5c71c811511c23d342368f0704c6274a4b2d417028259e216ec2dd282e05040c087950726299c647930b0fb6259451f80ad1372299c0a0841700f204540f7895292cb0f2c1e788fb8dba121a3edc1410846105c1e583cf14850b760a081810f2a0e4c211841707a20f2c1e783cd05ba13d427b87db2812323c4fc930b05720c1405589b91996292c24286e70d36654c4f4836b06c25b9c90e83272d2608648b786c981ae037408c81d913410d861b586e7060a0ae4109828b2bea212c42691e710e2035c06e8397134206c41c799b685bb060436482c705ba0d8419588a7adaa62da364c795079627e405884eb890228fa1b0da1113e202ac4b242dd947a02c44fb42c7879612020a4c2dd0d920b1c0a088a70fb613ac0a48361067e23ea460d9d914351b2636482dd0dd259f2364c6c905b9229e27582dd058e050400980d32b5e03323edc423082e0f2c1e784f70d9e1212278ca730f2e295a275d41705bb526c163814102920b740c0801309e21d644608c8f0e3e0d44aec80d3114e28fc4fc8a7101621f6c27548c1830205242788759058e050416e8013143a286c5118787143e1c7c1a895d913da034c35e8975241e285a3acd9db16d913c60a4818107a20f3c8f091e90eb213c45338a1d148e287a278c2c70282108c20b83cb00260d4436a80d309e201e448a972712351d661e783d123c21c94163814105ba105c1e5801326165edc1a895d90eb2034c46057b7884a1c940a48181320e5022aa7c725320d0b661e883cf05b24782985c423002604f43418138991f607c3ca878f14f5290e98584f6935b07bc49f49918dd61c6c61292b892fb1b541e583cf08fd25d60c08149058e25f44ba8a230f1a284c2738a0f01620f2c789497d984a286a4bac6eb07a20f3c8b648a783020f2c1e7878f135a229c1638141082e0f2c46082c70282108c009954e91f70f2c0a08417118301e448a48a7858e108c20b814109e20f441e583cf00261d643ed88a70dd645448f0916d02723094647899f0246281a453ca43016227f23edc3d107960f3c63589908ae70d44a4d44eb85ba1d74907846b8dae0832163c14903020f441e782c711f625f423599e9114e15cc27599db0dd61f6c52c97b733d91f6e0c08149058e23ec4be846b33d2229c2b984eb33b61bac1e883cf0f325edc52b457394ce13a410294090b820f441e685e5243a5a4c2b988d711821f6c482897513f257d453b49758f2a484c4fd457392ea1e545208a650aa61aec2b9497594c629dc35f9958914f11ac4be814905ba060421283d10796229c2ca869b0da650244ba981f320f654c12d497585ba0f2c0c0846b114e0f442ca86d312fa1e54c8348a7b3d20832235c97d03026614453846b2daa3222453c181330a052416e83d10796082436689730b2911aeb6a8c2912fa0604163998533d225d43cb88fb099627dc52b8a610d8e57d4274966310a628f452488a7089a11aac06d80d041967a6163842533d167de52b99ed8f3229c2cedd9db14ba1e3c52c59db8f321e4453c59d994ea1e4452b59858dd223ecb3ec3d1079e45b4173917a938b0f2c1e685ed080d25f64be82c72cfa08240a48a1505ba0f2c84489c513da1b1c50b96d5143927161ad8a1f0c3a271250bca1507a20f344f6820b2a7648744288a1711aa170ccacc5530ae55feea0b820aacfb0b1c0a48425173667a450f8181084a08146148a1d28121e1cbfd8a229737109490048fb858e23ec21281491736480450f4b9b83021cac0a48b9b281259f4cfb896b041159f60c082dd07961cac0a4940921121cc450e87871446424451d8a170b8e5b9cb3e868a97370f2c16e83d112fa17845cd897d2daa08222f0c5e10bde08224bec149143523ee16388fb12f9598e1e783cd2cc523ee21288fb084a656461499e9041965660c087950e560524ca6c42528125fecc0f497d884a25f490082c692fb25f4c83c18114ee1e3c53d8149281262d621297faacfb0f2c1e68249048e59f2bfdc25b2a7b1094ca9872504bd25f6364897492f71b3c23f497585ba0f441e589750d9a16542f08a7292eb0f2c009941713f6082c194985f148225d44b880d1329925d68cf85ef14e51b2616e84250d964c743ae42c782920b740c0897f2ff625d44c582c70f2e1e444c6898f0d961c6c3ae42c7858e25ec4ba941713150b1e4c3897513165fec0a4897f05ba0f2c1e78013058e0c14c5a8959019a) (q (ReplayFast.packedGroup 6 0x288c50981f10e4a47a4a44868332a613ec2888653132a27a4508969306ee037410c82d9061226b44b043098dc20c5c081880723b61a548f342d987960f3401f84092ccd07c60c080730f2606e40ab8a1303e2077449f41f18372055c0c080730f26284c0f5c1b102b2078e0f4893e82b3004c211813f037226544ff8715079625fc19a812310ce21a4427881b02b2132c26d8a0f03c6258441089ed09020c2c05382cc83c70dcc15d84f10372288c0c0940905b2573a0abc18100e61e4c0d884f10022004c0ab814103ae29bc9fc89490706076c8bb899b12ce0c2450282bb0e2a0dcc76a89df10ce13ecae7982929f61964529821913c1075e0c0879302ae06c40ef81f303e225444988957125a075c184893a83af03641c1895105761c541b983351246219c27d95cf305253ec32c894d043224da0abc15703d607cc49741578022004c4c381e7129101ce0dc8425143a27d40dc8a1d13f22144275807312de684c055898b03ce254a039c18127f229640dc8a1d09e229e40d88423082e004c0f681d703c6268409c898b09ea01cc26c830914120dcc09196a5014e055a275c181037228742788a7910a24fe4212884b10c613ac4b781d703c626844c58ed52a9e2822275c0f310a61f640dc8a1d13f2214452c8423082e0f2c009895303b6079c4d084f5019a530427544f1837206043af84f114de319c2df8787143a1b2438c885183e6254a38cc1810f0e1c64a4d837d107f0efc19082048d9313c40dc81810b7e1e1c50e875f18ce29bc21283190d922b3c1a482608e330aa44a946c983021e1c0d881df03e207ac4d0896f13160364364834914111b2638783cf079a248c27d85070936292a2dfc18109e21d7c53781b9143e29dc2df86c9148220fc4b8831710a206c40ef81eb1346263406c80ad01fe0d244038a0b10c61c6419a48518372287c2df8355030213c43af8a6f0d92108c20b99de907f108c20e81f100ee2cdc2a746c989e206e450f81810ebe319c36482a912a91b263af818109e2319c61281b9143e16fc36e883f14de0c6436483be907f109421182fb06fa2bd2410c3cb079e23e2364c1f312a91b0617b82eb0552173e0f983be8b7f0604278875f18ce0f2c1e685bf146617c420345bf830213c43af8c6707960f34105994f319513c6a0b81810b7e173c107992b09e228ba2e7ca730f12295a2dfc20f064a229a107c1b91436271450641b9830206e43af878b191e32244e28a3283730e4c0c081b914f6173ca048a770d82299410785c10b8628ecb49420f837229ec0c085cf072629dc18886c114ca1ae410798090fb5083e0dc8a7b0302173c533839314ee0c443608a652cce598c52686b90dc2575ca4489a314160db415d80dd10ae0604a0483d1079a083c36485bf2dce5a4c2f882190d120a6c4f447dba81218fc32c865313d25a4c10c88f48d8306041c985cf0d82599a396c5cd14751b26a04821504265a4c4d789e88d83173c0c0839328120f2c1e6994e8b9f06e42e7883f14e5173e0dc85cf14e517861e583cf002656bc367985f0d920c7cb4045cf8372173c2edc5ed1465173e0dc91f3146613c68d5820a872f17b4b8142c78bc247ca0dcc1810f2e0e5c0dc82c7197613c4ca9869b24821f6a163c1b9058e0e5c4b285cf0bb627144d78a352cc6654c34d870d0e4a5c7c92089b1144a28ac4b18a27140228b418682150d82036c373844d05760da442c45db8b9e06041e883cd191228f4530966322921b045178a4914d246ac373844d3302154ca0b89f7057257d442588510fba2354396856e8b9f06041c983d1079e0f3461486cd0b9e5c7c41f8c89147a26ec4b68a692cc64784360830d0dca08545248a0701b60aec1b491e7109648844fb897323e506e61638397030206e4410896511c2176c64489c51469176e212841d079a598c34195d705ba1c342ed88db0b9e20fc33245db883a5e3c4e285db2df5236e31f8a2f136228945158a271402194c360844d0576236c51648e1a35628d416e869b248228ba410c1810f2e23823edc8210fb506e61cb81810f2e06e4470c4f12daa23843edc7db107e2942470c18109e220862f68a288fb7158497b41b9872e2084b6a839710421f6c41f89c5037217042ea88e113c626dc1868739282e27ca470c6bf0c3a23824b2c3cb079e1b3c364972b08fd23864d889dd145a0a2418682130aa653fa0dcc8210fb60e5c41f89c5233e47ccb8181b9146a26c44ee89ef14760c3439c85c5145906e651c899d12d227cc0dc8af2907f30a48d14821872e060464489e7133e598c52486e701ba28bc8d589bb282e0c34109977f13ed1f6e1cb89c5138d1b261e583cf09d225ea289c3d1079a28b490e89b088f7208441f439783021e541c9994c86131c94ca986f085b30b6432986592d2608644f442d9841e0604a0483d1079a16fcb498219042a27a4b73838d05360a0a163c1810f2a0e4c0098141058e029c23d940914ce323c1cb80cd12de502c06782d9037e28241b4851313420e3c28a94fb0611144e1e583cf0246055c265847e872f05040c0847b14ce323c98583932812029c3ca83cd06c226840da851306da032466589f90d92292c15c8305059a282437380dd1096213439291e710e2654c1cb826913d1144e0da80a70282004c0698a3f05b2136c50483690246055a23dc1410026) (ReplayFast.packedGroup 6 0x20d40c080ab08460f441e7841d0e82687c94989570e32352a41ac5df127e02ac3c889511322255a410c5df127e02ac3a686cb03021e644a9481b936a295a403c6cb343d1f6e05584ed87960f3c7da4487818e1b541e583cf09da121a39cd1db11991c561e883cd0e2a16da391c9c512811c6639c87188bbf26cc05545c794c6171c52f40ab815625442ef80112d22018439185ed12a51c961e583cd0cf2101a055c5df00225a44030895107960f34ca784070b82175c39280ab0f0a255435b96df121620d418a9691007e252caa5894c8e9726f42e189b68e7313ec27e84a312891cb61e583cf0dba11fa392c5df12651bde35e86f68e47177c65b47198a0224c238ac4250022107400983cd044264b4330470d87a20f3c16098dc8e171ba437587c28df729c4524896d13ee1bec51e45e194e229a42e18a608bbf17844a845bb843a177c2dd470785da0bf412b449f88460f3c20e83cd0936127c07685208df702bc90446f786164854b0744a3879e0f3407684a28d930c5c37c45e18bc25f1a360c3852ad51a5632295448d07086cbab45e1a28e17942f785c107a20f3490e81b90f0a25544a68953129624fc49a86b7062218742a986f72bca15ba0dcc1b900e6287a278c07309e229ea2dfc56d13a115d61e883cd0426085449b91491299155627f8a4e8a830da41cc4515884e542a0f8cb0d03e1078e17a81e289d7181c2ba446582f232a21ebc54111750e5e375872286e710d431d4361abd2391219ac7bf0d810c2600f83d885cb1e24cf942dd886664e216cc58b16bd0b361928aa2817b07b405e42cb8532652a163c43b11250a961c191d880e71cac039429f8582646213cd27f31c5083e21c98e880a301443a541f1811215520f5d9032595078e17694ee83af1efcae941b38836524a09fc43132e502ce00c80b2824700dcc3740cb878a1192055c95500e706040d980ab27f229bc0658073084a048c42a948904bd048e0c081b30156004400989530f262522055c0ab019601cc2788123027e526c1be8349107d04fe1548956824762d4055c0cb00e613c453a80ab13ee0d241aa8a0713124c2c1eb812312da481c4cf85153379048e211841710420d8427b899f2d66048c72740ab827e0f2c1e68409015625b409f805712a102ae0eb830b027e02ac426890524261704bc740ab87960b345e780a7015628f47b0898883af06cc538413f945e032c03984f108460f3c20e8013079a075c19082a5173e2f6c1df838106fa269409f983f2d55075e0d980cb00e6075c0f189b10e5a28c4516831532d62504154923f2a7a271c18c89dd0e7227ba0f1c1b3319606020ebc4f1146a078c00880cb00e606cc0eb832300c602440eb83d1079a0bac5ae831912a60b2c49c41e3853e032a0d9c0cb00e613c419281b3138a28d40ebd23f055225020d9c0cb064a01cc27884250e0e1a6c53a8383154609e47ed4159a3c2526a065c20f0195055e0c98f62819706e40658181143a1e4c50980730a9d032e0dc8181143a1e4c50980cb13da0c2c15c84f1144601cc27d85110a2a28444ca80dd02b227fc38a81570366233450784e90aa106ce0dc8a1d341622b20acc0dd037228743708181281213c451183d1079e1c948f0948932a618fc32989e92d260ddc10c882d05ca23744599543119a285436c8a0e82af06e44ca8a1d019627b44bf96f30669032e27881b914461bac0c083d1079e0b04a0b8a1d0d6e1e4c50980cb12fe055c95c91e10e1a27fc0eb8a1103c613ec28a899502b20cd406e81b310ce25844578821119a283a0f1c1b909e2288c0399417143a1adc0c087931426032c98581e3034e26520f1c3cf07a213c40dc8a2302ae47840399417143a1adc0c087931426032c4bf8423082e06140ac81b312c2208427b854c83af0f3c1e884f10372288c0ab91e1282e287435b81810f26284c065897f079a1444553913f132a05640d9896082af06e40399417143a1adc0c087931426032c21184170dba677a065c1b9030213c451183cb079a032c50796672cc628440ab869b0db60b7450a899501ba101c0dc8a1d030250242788a230b8217c4b7383150df646c448184fb11b21f6c3bd4157943a599cb318a110dc2502416086eb07a20f3c95c91e10e1a27fc15d978f0b8225ac2f885d7142a5b9cb498553062a23acb4240cb87960f3c06584e911f501ce0dc8423082e01cc0ab81d71426286c0f581f109ea505c0f141f18372055c0398a1b058e06e4039815703ae284c50d81eb02f2078a0f5c32b141a17b438541e393da286c009896103c6283c06884d5015e3cf20f1c3971419075e0dc815703c6055c0dc80730bc2283c211841712fe13dc26d89ad12fe283c0098961019e683a0abc42513ea6034039c18102ae07ac0f880730f2613c40eb93d483e30aa40f993f883d7055c0c080730f261b8427881b907a20f2ca048a23142607c44b0831705b227fc15d81eb1382074c1c7851505ba18fc32c86530cea19c498581af0d3627a4b49859501ae0dc410c8a15105a2374aa141eb837201cc0c08793142607c44b081eb05b313c40dc8a23030250240d8872523d25224341995309f61444329899513d2284416c969301b20ddc10c830883e3060403987930372284c2788a2302ae06c421281d903ca056413c948882af06040398793036213c40dc81572812)))) (q (q (ReplayFast.packedGroup 6 0x1b2c95c4487890e1bac38d81c3002213ac2f5820c89d71bac38d81c3040913664ed801089ab02ac251c3cb079a123602b8408890f1bac38d80110156635424393a32571121e1e58d530c2a5fba235c58509d50e7e36195f5123e1cd21cec6e933310e6e0b4926e8733109498e40b19392274c4e18979016252521bcc3d1079e0bd4180874086df09b4199c01f28250c3640d8a7485cb20843e48180846f0c1c11b42cb859629742aa89a485970b2c4cd84fd13310b2e2808507148908e61db84f083af02ac2e781b883870f441e7884e82671eb40398a7281c30a2490c91428023075c5148239141a28bc18682e514621e64188818106660b2c3ce8a3300220e74439890710c900465198a0d14620c443cc8011002606c40e181bd1302265c1c780e110ca243c8fd854102650cce5068a2905ca28c43cc81810622004400987c50666070c0e2898112c60d6c1a989ef107e280490288a4866728d41b78a2914621e640c08311184a0f441e7839f06660da63778740866721bc4908873120e28c451384fd0d1a1be2172ca0d06660b9451a4333984a0da2186ca2f184a08e40eb830d06660da63d1880703710cce0eb8239145e0c345068a2914621e6418881810f3a28cc165833310ca243c8fd837906d22f4c4cb436983ae28a411c8a0d145e0c34518879903021e7451982cb06660c444328379121a232c48288d30d6e0f04008801306d2260426c87370a7e1c4438994db08890da607080ab03aa031c1b443798156004400981b1038606f44c08997018e03841b4d6051f2e26c2199ca3114661adc506831114521e6421184170022004c51284ef09aa576c4818905121a476c46988cb066606c40e181bd1302265cb74838f01c204ce500813303490cce5128a2901560f3c1e6853d09f6126c51396e5200207544cb42cb94622834514879903021e7451986b70156108c20b83cf0022004c1e68963038a1b2448688cb0596289427784d52d6e14f4800898109f6073c24d899709fe289a165ca29146228343cc81810f3a28cc35b89630d92243c8fd81c5062202ac1e883cf2a5e4ec41cd899713ba0da493b8a010596478436c8208861b30945068a29146a1e440c082e514621f14188833312c60c340e28378866728a451a8791030202ac21183d1079e004420e8013079a0ccc51284871996260428d8a27038613f434889970e820754666433386220dbc3c880110026576ca95890313020d4c1998a0086f31b5451a8a2907960f3c24f8485144e029c27e96cc861b258c5188a3514522894b6e849f1206289c8ed84fd30690b963c881810f5e28cc172892b23f62494469870f0022004c8ab8a25061a54dc0d881c3037a07144c0899712c60cac070923c861b0c3418789b112c617bcb5142e5a91e0b9427d84fd132e128c513423984720de45178c25343e1b4c23543798472075c5148a35145e1edc0c0878d2da228c215cc0ab053a1bc211cca3300e608e43d58a2e847328cc039878503ae02ac2118011083a28d438782b91362127c28d8a2706f228b41cc8a310f8265ac35b82a90dea240c4908695047227744cb81db28ae018c0484379893e28cc039837907331eec5174379946a28a451384fd14661c3c039878514621f0418a89af10ca2774481837931390ae65198a3500e6075c5148227145e1eec289849f14621adc0398785144e13f415c8927120e1bd4b079839040627ba15cc70f00e61e14055869504721d9c4ee89970c7e0b2a0ebc1d7145d08e61bd85072d8d075e0eb89b10a26188c51882390f0a1efc3da87a9141a28cc51a83110e1e123434a839913b908e60eb89b10c4628c428986e5184a06040398a330bbe08e45159839141a1ae4188878f146a4544a9c9a1f132e277436b953306da08644f78a270572037442b46238f725b52246c0730f0a1adccfa892687330dbc38780730f0a02ac1e783cd291e1da427d863f09360b2c5138507132d08e63da83d1079a487405582a703e61544d0b875b0d0d075e055823914620e64311848d14661ed40c0871903ae283238cc78f051628d4a9c89dc891b08e45188a2b0b921ae43708227079e0f3403987850f7e1ea4b708a0d146a240c145870f11b224844ee948f135e13ec2fc8a2d0936154c9a68a27091a35343ee46238bbe28cc03987bf1f2e28321ccc23914620c541cc85df146601cc35b87850f7e1ea45068a3506de2f222efc0ab184a105c3da86d30302687c51a878f141a0aa40f983590aeb01e40474399847228c45158575073213b45194399862a01cc3c287bf0f525b845068a35121e0dbc8fd83988aeb08e45188a2b0aea28cc03987850d26271a2bac2391462289451585c90f6a06042ba8a0d0f1e28d4a9c95f713b915d63da80ab184a0f441e782a903e633948b685508473089c3dc91a28157254439182390156250211cc7db0e3102ae4a883cb079a101c204803f0be217042ef89531286212c49986bb015615d41458238815702ac4a88c25343e1b5ca9c875f07960f3420385d70be21704ca785df0e5627644f289e30c4626a2425c5df10962bfc0c048518c56178c2ca45bb87a20f342dd484f85821b5c359484b81561c643da8950907f121cb0786f90d7627c241ac9d313ae27244c989cb062222aa410d9f71435177e2ef893e8e331c6461289508e33004c00889491042) (q (ReplayFast.packedGroup 6 0x18820dcd7d31ec506ae0a981aa802702ac00984d900b200420c0c44302b3222c1f64133a1a2407c896999d21ed040600d942c8027004c10440b1888a53946a44013873a004c2f1801080270e741e583cf01621b642428133014e04040c08a73002606e43c283cb079a00443e58a7109aa598c20486b712da292401f920882670e740c0801303721f0c080c5e7002102c61e88181002606e41ce80110bce1f0c1e780b10db60562058c181002606e41ce80110bce1f2c3e184d52cc602c41e883cf23c21ad43c283cb079a102401f86fa81630604009835e80e700c42854013830202c408086d9002601cc1064101830202c40098423082e0f2c1e7847f090a05fc27a40738846105c1aa84f50e59004e0c080ab07960f340088409080e00fc02c80130b8202ac0f982a90f7e0cd42eb85e317b601cc2788a6d14ca67744df8215046e27ea009c0b10f7a29c40c080b1002202ac26a83cb079a101c2e0813309e21e142048059007e075c35b86f51206243449087d90202004c0c080b1002202ac26a83cb079a102401f8059080e170409981d709e21e1435b86f51206248448687d9020207cc731852708c21b7411c85610156105c1ea807910fe023c44d81b708863a7211cc42508464ffc1bc401387960f3c00980cd090a1b64105410189e21e1405581f307960d5427484810a96029c27d810105b60c5c18596c7163d040637b89fd12be5b1c170810083af060453940b187260604055823907060e742e082f103ae0ae405887ad0b9e01cc18c8cf914ee47f44fd40b183ae0bc41ce85c103024fe490b849f01620b345208a3f0d6e1bd448288d32dd20d2450142cd85e20604211841709de0b341b49217093e3cf44c480ad12d902c61ce82f103ae0ae40c08423082e13bc9fc92170b82060421284170c7201e40588eab2206098c82742cd884a004c166921713ea034a166c0112bfe02aa0ebc239030202ac212882f0f4e01cc5208325070602ac16681d722ee079cade836909190bc61ce8239030202ac3d582a900e6176c03985c10302109420b801114ee17c42f1863b0d0e196417844a38436199224fc49f1482263426b8a5a893f675cc3e8982891b25c44c68a5b015a4baa243d8d501550e76bc7801087333d2ca028eb91cce3a8cabe8e3c847308e405581f30572023c212841733dd08061008f4285e326fc52089eb13aa1aecafc4239802202ac25182f1030208e2178c18108460bc41b4839d09e21f0429e8c25084a0e6495c8729069208121cec1810846105c277841d2526352c6a38c7b292e33221ccc0ab030213c420b82f10f820aa41cc83550ae90e660c082f107960f3427887c1329e1b7a178c18109e20f2c1e682f10dfe101a178c18109e2276c3dd80ab00b20e64cf082f104150e66374842508460b043688379a5720d24394436980264a2a186c3d1079a178490d8d5c85eb401c07b8f4285470164151825685e30f441e585e70b290b96161871f09d506065cd81808597171c2e485c514d50846369853e838336e470999af1b9906061b4848701561094165818105ca20bc1bc84170aea02aa0c0c18105960de41b480110156108c00987b3061a0b0c17a82f116d25e5466081c719320a140488057042212344c481870382256a186c39909d506061658369090e060418696d111810b2e1ce8487002202ac20e83cd184a0b2c36585ed0f5e13ac38286810d160bac15086a885970de41b484870156105c16581810eb20aa42ba42cb984a0f441e782cb0e8112364c38967037e284a165c42306d2107494982fb06021bbc1bc84871a9606b4165439d80220e7429e89aa873b1234c7e839c891b0da4243830d0ea206021bcc01101560f2c1e6999f06f108a6114965486f30da400883cb079e004c1bc968b0daa135424686e9090a03340e1873f282d12361bc83692d16136400886d508c2121c24f848d03021cfc95c8c4b2bd63492246c48d0eb1127e1e583cf161a1212246d68b09aa1b541e583cf002612141ab80cc86f3004405583cb079a12341b4848706f2004421183cb083a004c1e684092c9225f424f851b324628dc4c3896709fa02b409c8f2f34023c8a1bcc4ed0f6e0da400880ab0a02015c0fc853d184a108c1e883cf083a004c1bc874105f64a4c0d7813d0a0f0d44102450181560f2c1e6840b0cfe0232276c369090e0044283850109d9141e055842300265e5409e81390e3e076c27582e489db00442438369036202ac04684ed09fb59245c744ed8156015c02c803f12b225dc1898987131e25f424f8983130a13f406d959f23e223321b4c513312a144c0098b9b0022135427680cf06ae121c1b485552a12060420b80790dae0b04293872b0156108c1e883cb079e0d443a887530e8204f437786ed0a0e15842ca85df03ba140441a90fd19c9177e08a940517bd155636b853f0a83082429ec54101550da628980131736004426a84ed019e0d5c20b80790dae121c4bf8961141e02b41b4818127da14f22a0c5f131a914fe1e883cb10a114f6a8483cb079a101c7978e370be261321b4c4d509da0d5c16083d1079e1ec450e853d06d2284229ec96101b625fc3c280ab141e1aec0569203241206c401f808a8a2700441e583cd081202ac00880590409141e05583cb079a101c20480590be9140605583cb079a022420444eb8dd2) (ReplayFast.packedGroup 6 0x3f2c7ec85411fae3f642898fca8a8300c4a8c8fd53366505477697cd1f9114fe26a99751fd9013600892a72bce0a04026453d8c264d82289c1b9078a142ebff95ba89ab13347f684d50a0b12b40dc4501a7ca225a27ec467078622e443e885f09c64d6c2fe94ae89e35f5cae344ef828222da26fc46709bd13362668fee89db468444b44eba2c25c02273c60f006212b412792a70412099c2b091670fea458443e889707b20f54221800309ae4df226cc01123ae5f5c13f95c727222a1a26ac3c500621114a94889904ce604c42f412da71604b2266d323202512361198dc488ef1174b214425b39e51da15fc40d2c1108ce2128fed091a08cc15f92f92a2e00aca8c82851cd633549cd80138b8a004a15fc44511361f8c44b91612a2e1b947338ccf002e4cbca664233884a4be47f68425091a08cc2178079057e1334142802b08ee546466a84d50ac2004eac8922d06ee545c2cf802b2a32111444d87e3113e1f54372801304e608c441d80472b9e172a26ac48d046600fca584477aa2e1b942228897078a408423b817d02c6403cbff8f62899b00ac80f951920490afe24682bf046511de222889722c2333c77b916708ee5292246c2332a3e109223bc019026f545c10c9655285a0c4c09b4423899a065a119c4251fda00ac21184d5084608cc23b8425091a02a4734962d1ccd12361198477084a0a147f6861509b1108e21182331cbe32d465c85c108ee1114c4794cc884708cc21285c1101108ce2128fed0056108c11984d50036401cb1690048467139c21282851fda1704a4697d51ec612347778019012e00ac1e284452a2e5954a168899042a0c4c00682330aae1f3c418448d884a092424644e79fda1094211802b09ce09ac26ac4d51fc9139e2228897110e556c8b0802b078a09242468fe11fce4be47f485ff2ffe54a4a52977710b609c406e81970952133640f88af091d123600d9888884700442128615050a3fb401584cd091a523426c8eef24de5f540a08f63012e328c7f198ff1fd262f421144d9aea2352422294c72a2e59542a986c5113608543f194ff06264962266c4250c2a3fb401584af099a531c26ad51925f23fa2266d00f082e3f92257c24926cd105e00d8416884b3f3c25784251cc112be00b83d0884b5744212449f895e223a246c01b00325234777447faea235243628754884b109423f8fcf200e111444c87e9266a398223fcfed084a11fc01f8c7c890f0f1422285ff294111fe23f802b12b911fe23f83c5088a225c243801b00323f9c7f48eef32f25ffc25295511ec5121e23f83c52caa11141138899112e21f4104856107b23f9c7f497ff037111fe1358fe0884b3f3c212847f002e398223fc3d11cc111de00b801b1cbd109601f841c884754647f24417888a5e8c20b441d812246da20bc4452caa5d446a49517112e226c36284670aa6221c3f1856f2ab6496446b80db062660ba1f6c4452ea23524a8b889711361b142a988870fc615bcaad925911a2036c39c43d1812a53321e5d7750796579a1e7c73d27990f362fe92fc857f00fcb7542bd857a0afc3e643cb843a174c8f643c18a4e18546a9867d0e9e15ec2c699e708624bd427794e90c710e763a78f6686f3064c0a6943286d3116422d93e933c50cd636c92dc864b12b4944431582fa0c3625e830b8022026c09c9483271e06b2178cf991e5e43749fe8e9c85cb1e2c3c78b1685c313a4273836685b75374ce542cba60230e215cd5bf04e5088e008822300290aa60088b6b33161dfa0acc159088908e65e591ed16c108462669584838712dc23b4149828a4f0cc9740ab8156051491d40aba4ae3d8a009d22d33a6547406e8377261d004600880ab05ca526a008c0ab0022144c00985ed2d69004e28980ab0022004c2128417079605242f386330b7e42220a4d6b50157004c0a481c30ea202aa0e1c0ab00260524cf08679073902ae05580110a7a0ae410440ab815600440e185bb14d1070e0e180ab002208242e88a688387004c0a483d107960f3411c8c331aba08441548d05040a16fc2db87150eda070a154c0ab14d108de1db87ca8423004c1e5830d214102ae11b82cb05b602ac008801302921e14212841707960f3415489d313aa084431c82030d6e178c4d3840b042a0c54b6f803f23fd0b6e00882e10a7a081211bc013079608dc84442a98156165c00882a90a7a273211bc01107960f3411b994f05c108e62438010846f08dc11c82db05c302ac4e842db802605243a9842307a20f2c1e083cf083a30943da87411a0a33d49498cff0ce6340468382cd8a52129ca5f4239847216fa055c0110156084416582cd0a8215b2166c3cb00264222165c0ab0ae6083211cc541002108de2cb80110bc20b2c29e874a8423004c0a48425082e0f2c30a863b0c6e354c33786790e92612c68240ab8022004c0a48425082e08dc11c82370156089c008801302920f2c1e782110e7a5fa4c5785851a0a590a11cc7250c7108de0558227057208142b982370026052421289f50e1502ae11c80ab0573004429e85e3186502ae00880ab137617acc6a4239847200440098149084a105c1e582b90c7226ec2f58d031a0a1d2215cc01100261c940a442398022004c0a482390e4a0aa60098149084a105cb5642398b82004405583cb1866016420742378c261c320ebc5ff0a0a))) (q (ReplayFast.packedGroup 6 0x620c7b445018a6e111c44b9161294a06148b382672cd617fc44f88c52f9e226406584ab094a221c43e8031331e65fcce6957d0e260604ab685a10e6e093c28084d518c61cb2231c463301d140612794f50a02322c3964737aafa1cf4a7a8d9518121cda396c4630e591cf66068dab0e6f118c124872db01e08220c5c6f1211655f4930889722c2062c01899cd1dd21c962699166831700c4ce698b101f700c407d8de91f0e4984a6c998f1136061484e87e3098650a4a7a8f1c81f714dc018957d24c20604cd4998f1132225c37281850316063443e9161110e459cab6821901f636ec6d394f71c391bc60e3910521061bc4127803126461114a948899112e099c0659161094a64bca5281850e4a1354394c6db041200846964725a9ea620c7b746f180621bc46f097f3088a54a478a889704ce458412d992f083666c47bf46f180624c8c38984452a5237546138899112e099c124887d01964584443820904b61294c97956d0ac216249678db309160f54361c0a326d1140604297f0826706e409986c30de23b242808eb88de306e43788ecf1d7665fca8f8e7a8de306e475585018a024982361c1330372071c37895730d863ae47658e8732fe667473c83ed26323622378cc591d763a24018957d331e66bc71f8ec307da395c6c5809b2ee25f5c98a80148d8704cc0dc8eab2e4200c404586c332fe663c16f8d7b07da39ba361c0311d163634cc783ec826706e4099842f0d861b243789137006266bccbf8fc120ce46b404280791c42058c93097c51ead1bc69378591277e050423094cf0e5618241b946c9a54a547c63e46c38266440488192a5236e4f6404841338d921cb4378813303721b0ccce87248de306e439486f10e6e667484d4737878a55f4930889722c2221c01899af3202663c8b384f91f7a06147a9864128c253d2396c6c903721cb4394999d22391cb6cce911e8d9306e4364872d0e6e1b0c89b90a1038255f4cbf99af1eae419ca568fc08d8706e493787390d86553439e997f20651cf6aa6926f2afa65fccd78f0902c63dca361c1b91bca55f43614739a14655f4cd78f5902c63f0a39bc1b90e521bc40e0908924c2225c8b08737010a01d420d93468e6f55f429b997f335266bc7ba997d1e15070629b8de7335255f40c281c129ee3692396c6c90e5a44948938e112a9a4c8c82e472da2061ca6b9087288db74c8c78346c989f606e401f802b0e5a49841f6889b0fc650a436d87290d911cb6880803f22061ca68db84af01211c961f690988e47006cb2a821508fd1c6e18082fb034a4a5a306c42b0e35171e72c92a31c8105f621e84b7252610cc2e3860d02fa4b14a7e471b896e173a38cc4330c1e171a1f6c01b07d91c563db87bf09e91c4e99185ff088a227c46297cf00361f5c09b470da39253b420646ff8bce017237dc30105f60694c1d46f98a7614c489a46f7a8ce3dca37ac08502d201c236dd9af3202061436d46f1806214dc853957d3352663ccd78f5b030a44c4a7b8fc48d5310f42df86a88db73c6c7c294f721350fa637286e707d11b5ebe98dac8da710f4acd9292826f00c422288972a52458409b94a481f70f1400d94f12c4a0af407d81048453006c11446cbaa9a3a02364cf1929c649247c146c39b4666bc9248db68d771824b5746b58ac21ad235bc4612fa11ad621a97ac8d231a4489046a9887a56648c384288d2b03dca784691830a061ca7b8fb68cbb008c9ed4423887a16fa0dcc1b91fd908ce338865c837308cc0dc92f908451a36213925f288a149232ec7452a4d108e80299d120110f4629a95f081bb17fc01883c5088a142ca9497771132225c13880cb22c2221c25494a507d6037421141b99f9e06e41e880950ca34adca5d45f98dda1ba42fc4629830a099c9b6401180222d92311c0110c51188600896388beb004496d45ef80224e3a2f6c01127210b8e00882e28bd70044aca40ef802203ba2f3c01131e917860088fdc8bbf0044cda404f8022013a071c01101c5176e008970c8baf00448bf429f80220a7a028c01100a1174e00895cc8ba30044a2d45cf80224aaa2e5c011284d171e00895208b8b00445e645bf802251ea2ddc011281916de008918a8a830044328448980221222214c01108510056008801487a33f3c0dc823320120f448024233846615046e285958b1661aa1e8d51900020f42064c011080a162c127974b07c6082c064831d31e915d63b8854a8a8315040dc857500f63f7a2a0c1b90aea15040548fe68a8315047ef4555a03a40522a0c1b90aea1504123984c8a83007c11985550ce2180c9e88dc727ba364c2a098628aeb15d40dc457b8c4e56d22bacfdf003e15ce1e88fce8adf0284b21456da7ca1f9a2aac2331b9e67440db448d802263fa0dcc1b91cc10b760388247255a0d3c10241b9891a06e416e44cda46e4f6a246c48d099a3fb40188513aa52099c26ad4a928cd13367f69975091a133426a8512899b13347e841b983720214246454191d267246e441b9aba206e229fc26d2a51139e02c82088373024429f8fcb1fa200c428984e71f9206e4256860f335a51ac7768141012e4df2273c1b90a823f5c7e884e7254e3f54133995e8a8300447e88cb3038e10d4cd9926f0c066634776816920b23d8c29a865d1fa610f421484bf0982610c7e4939d27ea1acccb197788a27) (q (ReplayFast.packedGroup 6 0x498444c88b900ce04cc2e0853728d20602135c0b900ce0f9c02281b90266498444b9161110e66bc8b396730d9101169af801381720f9c13587a30b821dfc3a5879d1ed2111444b8887002606e40189901331e59cca9499d309f206147b88f7704ce122c2cb843d0d1a6502009c44511361f8c44b8887191646b40418dab0056006402280132c3d1d2e3bf80b90e965e047b4474b8e9609aa3bfc7a30172111444b91610efe1e9c27181c718fa5a64309842f00f248948b38267254e096c12c8cb10c220ce41a799bf262a081400a87af81425faa3d5d2b71b751e9e222889722c2489436491668eff111444c826b078a1dfa3d1c26b0172019c1f381330f461e747b647a38f3a138c018853f2a521b2613386c88f3b0f14ada877f9026611ca654695803214dc34a474b806218249bf4749810646b2394c4e318f909ae07d826b1e09138e217817500f109ae07d80310a7e09ac271469189da58fa280ceff282a3c2205cc5010172019c1f3813303721a44010962d2f0e1d9a348c0fb03823b82280c06707ce02e409981b924c255f4bd186910a010b7604282dc8d23498444b888722c214dc2e080fb07ce00c4cc799af2ce613547718d91087a0214a5c80750282106c243450187ce02e40dc957d335e1a4205cc7490171041697c8f4e81731d2c05c81051ede4c8c0189529256e3eda082c3d301f61b6c010962d020a18fc38985010e52093c39c41058db600841e980fb020a1da69d38d48820b0084b16809700620f1408246db806203ec36d895d1e9d041622295292ea2352444c889704d215948fb800d22c2221ccd4882927b655b445a81048e975f3413586910e93021c03a841b0fbd1a4607d8ed7264600c4271d529256e3ba2135c031078a1114a948691113102e613580b932165a5470940b98362105c07d990b01725f3477340b9895a1d2401093c508ce025c0a5887b11024574401918d02ea34f405c962b09c51d2607d96951b491a461e694ca8a275f346c844cd88162ab215fc031099903eea4680fa82fb150c0be404daf965fc416a841b2c96096c12f804d28410606bef8461057d03ee1f3803101f6144c0c0996d037248b4a8c8690830303ec1f3818102de058c0dc874903823dba3a4c3e7030205bc0dc851301f600c491287688d23663c3484181830203ec289872da8d60e26018902f2a52489413392a7212907060c3922c81f7060428980fb0062546491699d32a3a05640c2848b0b2e551ccd6826700620f9c0e081b9038e663ccd786c92f82058c04d929b23820444ae5909d1a02107c2138303071219aa364d2a71f0d03ee2898749335a0f9ccb681b9006266bca8c92f901f5144e03383e7026605bc289806707ce04cc0b781810e5a1b24cba8445112e45848c1946b21451b260b7946b20650606018874b07ce1b24a8c818103721da6cc7922d0d2365d4348476780625464cba9128830307040c0475982f65fc416a805501a91d2e0c083e7038206e4930889722c2459c13394a92f951b260c0806707ce04cc0e0c16f0de1060603383e70d9204cc3a481810382609cb1680010b3f546497c8e148383060403383e70d9204cccd994c71c2506063a4828500ce0f9c3648133037266cc29b92611132225c43e8887038215a4b1683d5000254640c083eb0b3e498444b9161320254a4cc7966b031a2334139883d1161070603383e7026607040dc47498d92062a0e0d2612f460f4c0e08031331e386a3a0d4c70e73375499199751c291b2601886c88e6f1304214472d8062019c1f385c102661b260b786c88def06c406e46f1810601c2364d52904ce1b0ea5480788453418411490948b43111444b916126ee1c4c8174513810e01c226ad92f1dd104cecba8132890f091c44b88a122c2209c8b3826705560e4c0e680f3269200cc01a8209040a47b4cee866a88c7183caaf418b81225fc2099c1b9038e04cc0c58463090e3acc29b8447112e45848b38267006265fcce68e732a3e1352243c1c708c63ae475e80312a5209b4a8f8e7488c7121c2318eb289ab5f6472a44638a2614dc223889722c2459c133966b0bfe227c46297cf1132032c255888710fa00c4cc799cd09aa5f640188e49186a060498c956d0b42118a289c537088e225c8b0916704ce00c4cbf99cd2fb2391a26ac4d50a2635f4abe8d748a271c4cbf98e3089ab14dc2238031339a135444b9161294a061444c80cb094a62ca26ace490e2635da243c0311d72313475e8e8326461c4c22295291cea361444c889704ce21f40659161110e4c64252992f2ada614c2b085890af2394424583d50d861aca0c5c1b90316121c21780312202673426a997f0a2664c437b4513885e66b4c988db72fe63b9226ac42f32623f0a243c0310a0214dcce6851332fe111c44c8897019645842529167294a099c0c284870d921354819957d1e111b26a7a98511ee5121e29b8447112e4584a5281850bfe227c46297cf1132032c252889b0fc600c4ce6848729ea1b246f294291e311b26abe87131b45121e6db8f831956121a289c5370062428c39c8fc32afa66a4cc78f59030a4a7489745018062424489393230e2641742898e10831706e436480310de214dcce6818b32fe111c44c8897019645842529167294a099c0c285010e5a1cdc26a873dafa63da239bd7d31b5a5fcc76c472da9ea) (ReplayFast.packedGroup 6 0x5c849918f088ecf6744134450184d21e7428093f70adb5c840438767003a15b40344767a6123c62280c269010e1d9c1e996070f3a4c8c280476784d21e7436487ab2e421d9c84847ab8d921e74b908f188f3b021ca8c844500024c02364d309010d09a61348d530d92445c97c82688eff540433346c9848e646cc2887ab2ec21dfc97c808707ce1e746838f1d0d92053c0dc47abae421dfc97c808707ce1e8c84a8d0702a61b240dc47a7a12a055478e47a3848e198a3bfc08725f24c24845468da51a2c6a134d97504d25e0488b44eb89d61f9a134c7a30d1a1dfc82a85c104d11e8e844877fae421a363bf868d0f3a004c82a4663b09a021a009c087261200c400f83e72bd6111423099d32a3a056444c88970916099c2cb887d22c2618ca5281850f4606e4915868b0cc6004cbec8b1a8cc74c3494f86628f47021c222889722c252940c288990fd20504018998f24ce4c14c428f528f3b1f44043468d8d1a1dfebc390888ecf021c2b6955c8d1b0f9c34681b9010e5e1c3b3997522525474cca93dd04ce3f14c4f80128ecf021c82f999527ba3dd4785874b821a4bca134c087003e09a2346c08732ea1a34bc390a68d1b007cb8894350d1a44a2043c00d088a225c8b08087325e00c432295288e8317c4206473f88625d5239cc6033185123ea41848e8e270b54307825f2d32096cb2583392b8e17b498a880101c61bde07780f08dcf184cbba996f002919161338567afb2393a27fc7330ace187a26ec6e30dce54c2250c6710112091cbb34087806254a413392a7010d09ae29484dc8303225ca884087801a021c75940dd81de1282043c26b07ce06e439c86f701ba111444b8887010e0224018952909f2099c32282b304924c6412c82af2912178c57840878302111444b888722c21704006951f010e00acaad848b2a52529438984ff04ce061439f8e8481bb09ac06e46f784d60f9c0dc800d078a1bdc0c09323006211142689529112e099c8b08887294a55b40c28503091639dc39fc54324be096a37bc00d0e7e4c8c37b8e748e7f0034018853f1cf50d0e0af834302751ce600699d11d5d12be23893be84d712bc1354737a7ee5342364c3e70112091cbd383b92e2e0aaa257c6c9095e1b6e2c29752895f1b2425786da8e5b642438bc3512ad51b6e36486db005600342f886150a7e39d420b8e6e8db716149969721001a4c8c6bd46c987ce06e400686c92f4a1b6a364c00d07ce1b24044824731921c5c20382092dfe55ca38bd3f70d934c8c36446f1a3ae55ac55494208db70034ce88d888d930034ce88e788c0f181c39b45f1a78e161430482090be264d20f8c08903e111ee139847b032d1a5633796108d1b59147db4641ad523aaa06ec00d1d62037475546298a8e10ac0b084bd2a0613d4238873f0b4e1aca27fc3c52a2e111444b9161110e459ca52955b0c8213fc281966c8b4755446d245a184a610140449a0283e305cc0f891d48aaf554c7d544b3898662ca247c5ef0359121e25e846488ff45848f24269888a225c8b0888722ce13e4134847e87df591458d43898bfe098c018918304da49143fa87fb2cbe558c3f492430196211c223806d302a1c5c148828f0f121afc942426b801a3aca114c0012495070600b9968830300347584133887a00c48b0888700fe529413381850cca0fbc98641058a5e493207dc03122c2221c03f8629294903d600b939b088a533444b82872b15021e6c1800daba20032009d3231eb50036006839b010e04140098766810f021c006806707ce04cc0ae86f0810f0414006801301f60f9c0e08229010e06e41c4826b086a00c407a9519331e060470a40f581ea531ca3f801901ee42543e9818081eb00c4cc780f50303175c0c0426b9c26531c8494229801a08a4937815d083908a61c481c1020a004c3a09092838304146a9800d002603ec03383e702660574043926f20be358c7a68e13003251ac84993232b4244a41ec80790d8615841068419050209fc104831b2e29041603383e7001a07040438133088a225c443801301f659cc11497f7020908a603383e7001a07040438133088a225c443967322c206e4c5c85c1002608a4a5c8085028246b403a908f212a105420c841b2b02149c243422980ce0f9c00681c1010e04cc2228897110e59cc0dc801301f64be407a97f31c29021e043826a8383004c03383e7038208a409997f70db508a6006815d0de2070400986db2fee0f4c39c85a132ea08a21c4d6cf0019070603383e7038204cc009800d2d9e0e220e0c1c1001a0574009872c838300340ae86f1002607046f085a132ea42520e0c1c1001909ae0ae807080275f4c0094217894e14a496b963e83830574a354181a11e531c7074137807a1192022c28518f900360098fa707ce003402240f59b3e546c7a7400d89c6003205cd51b026d003600980b907ce3dfc0068045838206e2006d695002602e46f0804526be02e407d80131e2a378400c802b1efe025c1e2902f088a329444c88971136545c00688870fc6556c02180f50aae085c1e297e3105222c446f85a30bfe032cbd084b3091d011605c801321265bbc05c8013205e03ec78a9943198e4242009c06707ce004c1358045037204cca34818124c2225c443916101f61a3434a951d2ce61eaa346cd912a364be426a4181802609ac02283e70372)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf1422280b9112e14fc8b08dd922ce52942688267024a623205cc087003e11146a496e3112e1b148b0888722ce529427c837704321d5447a99690571004e0439787015202e400685c130b2004c6ec40b9852a02e484180f5010e04840548ce920be339cc2c8a892f5d03d607a80868243021c30a812907d502e614a8087017245cc3f198a68173127c1f68285010e0a54090815502b2005c6348c6501721e9a24fd2f907db0a540ac808701ea40b20acc087002e00c41e2930902b2127c44382bd07d20fb4c2c8a88852b00c4006808709ae378414a859f036d0a560439309003e00346ea99691c26475c13391670fea21f4c31829489af00346ef80872612127c8b094a5030a0034cca8db107ce5c44c2281b8893f021c43d889725fe588a20bc00d1bbd0fb60439711082d0fae0158087003e0f142228d492dc6545ca6388972f221b1437287230aa6221c1f6849f07d50a56006808707de367a134d6451b610566ace84d7249d0486983808681571614bba400d89d60484055824730f200c405583e7052a056409080ab050a3be4043826900f600340d8814f12365ac463593190c2650ac2bc8589232105660558121010e09a403d824707ce05640dc84d504ce61e48b387f50fd25d0c789415981560484a8f8158824313ac01880ab07ce048414ac1b909e61352090c121052a02ac04383e733a2547413384d50372053c0a292f90f711356123856c87135ca4b4c97d900224ce214ac4eb052a0f9c0dc84d50243021c0908f41003a50d47d5412181565a64309972926320e241428ef9010e0484bec857b04ce4f3c933457b99063b949b093150146005226ac0ab010e1114ce8951d2c0e225c133916125f25f6426a4389871213aec2880aa87130a541c4808704d202ac03d800d07ce06e40a787670f550e261f3815903720a560558089048e5c5cc434159810e09a4055807b245a581c3db81871db102ae055824f2bce13aa055c29520a600c4134808702b2547413399d30916674491698590712050427580ab021a0a541f382d525e603542bd84790cc60534953983c8af706147b49955206a0534986902e87130a5482984eb015604340b882d501aa09a430a951d0712099c10683dd254e1a1459a40ab852a13ac043800d07ce06e42bd8445112e458439294a5317264bc0a981850156529c33140ab828202ac94e905a8e4b0a541f381b9001a13ac222808f010e22740c281870cc64a8cc1287248cc73dccce886628e4b026c0b2929b0a962a42331cce1191a1c4c7bb457b80620a542bd9033245a0e24331998f030a061c0a0800f20624a6c7b4457b80620a542758269010e0f9c00f98592612663ca1a857b20c63dcc25b95508cc70a54134808730b2337467084eb0712054c0a2902f25de3da21c4c29504d2021cc2c8cdd19c213ac3ce871320690b8616a817101990a5627598b109d6198c0a087bd021a0a541348445112e021ca8e8267245a0e245868263006205041e287b104b60494bc6429589d609a4043922d030a111444f884707121ef433181410e4a098cbd787bb021a021c134826307ce0b54aee80cd080e52f4113829507260b840fc47bb82822c343dd47bd84d2021c131844509d6198c44f884707ce06e491681b530560a523ddccff0e264252392c08704d2098c27583e72e3606e40868663028205343928b0d00620e243d8c2d52bce5dd4979861301aa089c2bf884326d6099c9538cb08e4b0f9c043826904c65c6c0dc8141161a053408697af07124bcc64887131f0d13ae275808707ce1c9458d814f0f6206e23dbd7172fb11c96782808704d2098c27587b7163653243f391610e491ede3db84448f735f6477447b7810e09a4131956304ce0e249538f448f670074cb444eb8f66165427547b38cc611140438899112e1fa48b0806922ce00741338f0904b667443078f0c81f7109c07d466384d210fc04344eb8cc613ac81647b1a52248b2275c66309d609a4043800d07ce0e2413187ab1e262c6ca6487e722c24a44a5247ab83725ac40a784631e39198e01884eb04d2021c00f985932d2198c7848b1b0f4713ccbec4737b2d2167600e8f1289d7021c984902d04d2021c1c49309211609a4043826309d601b221fc2632db509a639b82692a3e1672134c43f04d267448884737810e10fc2ce86c9815242222cec43f20aa4c8c13445018d92165439b843f010e0f9c280859d224a05340a98fc10e9606e22cec737087e09a431f868507ce1674c648b0f17a20164af34501887e09a43ce85008e6f10fc13480870e6e674489281551ead1cde043879d2c0e3d5a364c43f21121b24331c24f0cc51b2621f826933a214069919066887f1404c28843e8af741740a9814d03721d2c7b94501887e09a431f91d72ad6508caf3443f84d214042bd86c927ee10fa2b6c089310d10fe1f3863f2e42091c043856d029e2c6c0dc84bd01125e9c0079937087e16da364c3e704d215ecb9085010f461cdc3b3456d8f3a15b22bdc57b282a164428082690c7e5c622bdc0870d920fbcb90850104d215ec3b3d9d11e3115ee31f80870af61d3c3448dcb010d1b26b9082690d921e7484345018ece4fdc1f382690ece5c841238501010e1eac0a7815503720224bd380230f46546484847ab84d21d9cb90808733a206dc78c47678a02021c1f782690ece) (ReplayFast.packedGroup 6 0xa14158913d107e20bcaf3485190a223a6316977490a30b544708365083210b440499210876180c31a88510b1e0884b78809d23c12386318977490a310ec301959905aa5e5c1b388d305aa0d9c1b2837d2f2e10ec42883ad034e20f2404c2d50876026c0b298b329065bc420797952f265a1c40493311715237e2aa8fff1e764d748404477887600dc43798f7002a11dc9f44295802a0a549f448dd887600dc4378063265603bcbf548db8b1e648430186a88aeb1f2c2ba87c291b310ec01b886f31ee1eea46bc40f019a0b1c8dc820481830304102483190620ad2469c20511a357cc19084a28c47027406984550c4523363c38bec891300dc21d865309120ff23c7cadb16221e3c58a48cb96262c443ca8ada8eab2a7c3aa48c190aa469a45ec43b0c0619bcacc92bb0a9617b43b8884090130b1c40448bba65622cec888014914b22cc5d48ba7114922ce14488a50f1e2e52458cb3316560a2c59748afa5f202323aad923023a443a10cc2190ea90b9657082e515be2b72455c43b10de30940fa88930692130435948a7806e10ec329919707f922965cb82891755224e21d8493097e0ff4329852489831304c08479d8876194c3ce488f95da1e1c578488b95322d04548487f8a9207ea439cbb317622fbc3c58bae90df1bbcbd4486984ae086c8eb473f8a9a024c39f8ad9051a2ada433d89115c1219656c8ac105122ada35ecb1d16e22e145c086bd2411218e3e5876d27992166181840f058d128e38384a304ad215e21d88550ef2210242ac38f0716199a251d14f09450ad675490ef1e76506c84041d1839e074415a4853a8364552158c43b05612146142913d107e033420782c7021d213e3b885450f91212e0f48bc090872fb45f4878f1759210621d866107e2149241fc00f013235b410282d1060662a499942b18562206c123808a907b0c0ca1d96a707ee551c207483b881e0fda418c831280a427c84b99d51e3d20d676681b7214920c67638e8d1d7e511c6c7482f848a50ec00a482d905a14bc2949097280a3afa416c82d1d6e5014847482d8a6a3d54763941b213d206e338827d103520a673294051fc5208604d998301a5206ea5b838305590ac6338827d296e0e0c1584809aeda50ec99545559dfa1552043c087208d1fce01295970fe601fa021c04321d1201e6eb8dab1b2a56e46df47df9e3242647c192c91fc91f763ab86b28fb7103c1fa47d7afa63de23ead03d1e0256e47b547d3804a663a3e7d0590a6a413a3e6d27b0a522bda3dfc53730311ef63c285488f774ba49f447b9a5ea16da3dbd2f531f111fe0128017035614a49ee84432c16225c23f96568f57488c22147a7a70615223cec51907f91d9e29b8e608e7f024c2a68aae8e4b4584448995101011c8e206854916b51c7601281aa8d8b064c29494de8cc74374cd08f988bc30944829459f8862180c3ad856c8b37001ca1945899a2e66bc64a43ed88ce0fb4a0d457ba07666bc7b54579a6b622f426f456d803e3274ba8455382aa13aa29cc14d1ed913f6c118302820b007c08290c089f314bc85c44f3ac7e42e2083c2d502e2041cac744eb8a56129cab244e58bde0c0a26bd3150142005224fc3b70a9111f63378751340d056e086974702b64dbc0cd86a087db5b24272412d806204b21f3d15f25f50afe15f91a100064f020acc1592ba20f9a0acc3ed02b111ae230873e82af063c0ab43ed87ce180c3ad98c30b220fb431387f527c5114683d95a31211107669298da882f068447e43ed801a41da0e4c3950a7207221f5d91329e63d8a096c18702590fa6c85841c87cf5e0400690db001a0f9c0ac90770c0600348eb955f04ce459c3fa87e92aae3e621f3c00d07ce41dc9378141086a003495382670cb6459c2f087f5094a13f4cd98f2e87cf10d4a93926f0c0648021f0d1f304090bce5ba828d177665145de42e7813a026c26442bda3d255aa15cc79f2a490a5622e80a484e7119c71b4159801a3a72094c2e705e6095cc5740b985ee47b490640879e0640aca488fcc80873cd4a488ff880573a9434a8ea8801b00ac00640138c1264d2006c013001a0f9c021982101721112021d975010e05646098285002600341e28043088a226444b80b9248645844439167294a0fa4ab684f904ce0ddc245951f04b6614c2fe84270c22217c228812933a230b4ce0936b27d504a610c8e15185e09cc71184ab1082166c27f8696817365d40ac8013001a02e46d399d12a3e368a021c159002600341f3804333a2547cc664043810e0a54221812932ea0564609800d1c2a010c7134295825265d404381591826004c00683e7112e221c27c8597052a389cce8951f1c410a569e38591277e10b4206847508fa092433d871c825304a42224159b2ea00c400681590a7e374a0acc00d1c15010e009800d07ce14d40214129912e45848b3826711321fa40068087025255748eb8e128253225c8b0916704ce00348eb8da482435bd470d40f5a4d20a14722859129a212bc124867b318e4e62021c42d277e16441f0847508fa30847068e0b0c1611ac3594013802600aeadb8445010e4a6400b802b078a225c44d9161110e0af43f19167294a0fa49478043050e084c06c8377265e0c4c416951b288102e6043801d1132225c3f4916100d2459c2698b1a8027105cbc38013010e02a49848031001a)) (q (ReplayFast.packedGroup 6 0x12fc99444eb85824e0c97c802b31fa197c31184eb077e0bec1c0851b11f913ae01582c131fa236c3118591087613ac20796868cbf197c01582c10bae63f437d86a78c06155232fd90b0b1e16442b082c127064be4015860331fa188c38288db0c56023427582ff0dd6095c40495e7056a31742b68d0889d7164428d841709d5188e30182ef0aab4ca428dc4bf1711128e190977285830b0497c98fd00564a5421684190946601427595f30411145ebb481a489474be416098fd00564a5420c99210876180c31a87570e8a1acc249851d10aa145c25182088a2f0b04c0244eb887650ec272851d0f3a146a272c49910b111768f991af040d0b9e16784e4858300acc7e80df252a1ddcb218493087610b48eb865f0fb5037e94a84190876146c249812e810f0d34ab5402b80564e0c2a4808681a3006c010801f1ae9021e22e83e901a1010e06f82c1010e08bc021907c81bf112444c881301be0b9c6688003003600846c88da12896364a173c2e709d6365c6d695b91bc513ae11787de85cf3f941178dc081bf201ccd58fc91dfe3da4adc903081a31174068802b270610ec30198fd01be18ec3a28357156a155410340df88ba63f4068843b0c06037c315835711a5037e015938301a2163cb38859108ba63f4353843b0c06023406f81a709d64fa4b3782e70a2e045416a82050aab0c8410d451791162a142aa90f485cf59bcb38863f1522047408a83490e4e0b9c46b411d960e2b3408e866881bf1174046802b270603442c796710b221584c7e86a70876180c1d283af09d60aa410d95e711f2222c06f811c89d70344264c34b2ad51176068802b2706648421d8603050a19c411993b32d760ecc89e9599156a163c1ac83570f761acc333926f053a188c60140d181a200ac3d340d180564be435386030a2e4be401593830d4e13ac21d86030ac2164441888290e8a18ac264996708ba11542da83e920b223e416a88d701a205c48dc873f10a31554c6c8ffe90534be41f4802b25f21a9c2758831270616442b0808d11f20b541b3835f028205c439391e9034e132422c8a9f105243d48918ec72e22427a418c02b27d11a9e301955e89d74be4015860309d6145e31b863b184a1d149f484c90d4e116422a93bf081e145a404d2e33122649c3cc8b188a2f4cac106803904120b3caf9926c89d74be401593830876180c275862b27d2145ccb3452b8a6614ac7fa45178c560fa48cc808d0f1e549432f95f311ea145c58044eb8b224be427599b305aa0d9c0b88093101113ae2c892f909d6642c0468809881e1c1e5778ae50f2e2b5a275c091236e060c08a8a9915221e5c54543298a764074297900c84fb09f459d40eb9c9a3a7cac48e34805700ac3a882bd01d50b066ee8df91bee13ac6cd427d967a1e6459940eb80561d442a480ea8353210c3498b3a81d700ac317875101d6648c58040eb81d610d404640eb8c0600ac317843b0cce0884acc86310e8a1d5c2169921050a5e6c13e913d28760c0c35984971075037e06f80eb1636455479840df8d2614d429796a523f230f2015c32928320b04c7282c10cde15241608603087630943388329059e086c33791f3035210b421a82f320b200ac46f873e80570b04338866f065247cc301843b184a0b3c10d862d035210b421a86150056023406f469395a6396c58d8eea85e72dd44398b550a2e0bcc1468bb10f262efa06fc0df03fd00ae0a0815f011a219c418802b088a22643f486931c3e4d1475f85291d8d1a4e5578ab7160a1a4c5814329858218b4338820706520c844344329858218b4103866f06ce0d7c19791e9065220242a643298c0610ec1608c250ce218b4103866f06be47a410d8367035210d419488e8843757cc3838257229e086c335480982be0504160866f235e089c31681a9086a185429381e905ca00ac224889910262024000800310a23ee47a891231c2e666c75f402b80563e9479d8e01333643d2194c2c10ce218b421a8367040e057c1944851a75a36f4b288e5a90131fa440980691d7e396c69e8e428a2f2024295853520910ca6046851685830ca4a0c82c09013416c2979046858318d41948203059e0b042b0843b0c0656640d4842d086a1064404885112061dce3b687732c8650ec00a80a108b613f2481c603083210d421681a90c6a158419482cf0406202442891e923e60d8c0a08549120523d655888f51571240e2b0883132462fc2428c43b2b320884333885131be47cc8e39059056a155439f485190a223eeb5a87c290a30b048f991c710a205045698363056a0e141818199122a5a946de94471f7d202631a832904060b3c160843b0c06566421682ad081e202247cc831122a2b4cb528e5b28363baa194c6350ac210ec30181a9085a10d497c98fd040a2344af984a306ce0d7c1948327028221448f487cb16ee23a43e581e9081e120454e8ad7158a2bb453f8b6315c521463e1885091eb0a1c56148eb961614c4bfc48e9aabe060a470cb11162a1e1c5894851a38e20c241fcbed17d61e2c5d64809887609f4c54943b01de0fda0d4c8e911c210b4207843b0c0621440b8883f025206a446895e6835310d44288171083210b4404883f01260b1c16a843b06be579c38395f324b606a4475800f013a6582475c43b0c0600542a587cb23d219841f98754907f10ec3019599086a) (q (ReplayFast.packedGroup 6 0x15240f2803706aa03bc2f783f700b207da0ecc05f0d2a15240ec421385ae1d5c36f41d9b24200ac21d803710de017c10997750d2a648c0ec4213af7a057c10682d725d20a7c19d819b02750766015969500be1a540ec8693221e441c7d8869121c9076606f80d700be1a5401581e50426016402d81fd03fe0d6c0ec4213806e22ea0f2c05f0419076631a88a710e5047631a865310e5037e02f869508b9035e104805f8056017c0f280d70056163c02f93830876180c31f854d01be59c411981d9048e092c39d83bf06fa0e0c908866b0c56047411e824b006e46dc2ef82a307ed076602f938301ae08cc2c780df2ce21534c90802b11b24f2421d86030c7e07641d1837d07060e04908862b042666cc08ec08f0239084e119854d052a5aac109423390a20ca42958ef51fed08860ab8fe3030e3e02109cb51169e1e1c5a641d98056017c9c180df01ae0764b4c83be83b3017c9c1802b315e648c2c780df01ae1534c9088d9087600dc43793c90c0619c4aa683ad04665aec0d38ab506b2088441e81151675037e02f802b03b2037c10941d980be00ac06f843b0056017c06b93833242163c46c9199053a206c17c854d006e549c24482f3058207641af42c18876206c02f93830056549c2449199315e035c2a6803710de4f24c908603070a0cf41c3866b2c860da414a99b3011e1d5214ed699315e10ec01b886f0c060a743a2862b2eca590c11083030563028448b429da70615349e496bb2a4e081424482d505e60a5626c900b220e4234abe8f4681af00ac02f80d703cb63f421d803710de1a9a06fc74508ed035e02f93830b1e00ac06b870501be152414a938303a612249c1992304060a54315863f03ca0d940f3811c852b180c043863883a7506410240df80be4e0c2a480df00be00ac31581d30427080c1af81e5a7d21c9c23b41d38c56017c9c1802b3246163c06b8705091221cc0e941d985aa0a520e9d38327d21294b4a93c9040a0b547a38eb5220e55fc8464183887600dc43782c722be018a06fc05f0c0618e43a284770055035e8cc810880bf163c21d802b006e21bc30184190c5a18c494080d701be017c95d85510ee208840c187090aea484447b88bd11b9060e06b802b01be10643168631006e4a0402f85510ee2180c17682e9059e0ec42ba832b11ba145c420405f8b1e10ec01b886f3242180c23e91990212060c90880bd03e6077c02f805d10820054bf587770add060e21d803710de060c101801506be0d9c0f281d303d2017c42088570f5e47820c1c43b006e21bc0c1806100ba215c0ec915f10821444c114183887600dc43781e903de07741b18063108200548f088570a22028427e410984960b3c1d781130659037e01580d70c6218b42c7843b0c06037c1cc87090212484497c9273077d042601b92810c6218b421a84190b1e10ec43793c93242060c109829d040600541af8109013a0264b21833d2fd50a7621d803700ba0a74af38118853b1264b004213886a023a0c1c43b006e21bc12382ad056262a424c985503c504261b3835f0902514c0c18aab2c26478206fc0372502106421d886f08fa105c06f91990eee590c24998230a3a457c173819f2fd60c0c1d7832c81af042406b849f0a95035e2c7839900561c24301843b0c5a04249088037250218c443784a101ae0efc3b987c081af00ac12395e7073212842f3802b27920e642408109076a648c12384a10b1e1c24301843b0c5a484401b9281086a21bc0ac934900c60a7433294b7058216d41f891e90606035c26c82131d6a423488397112015084e5f08be916ce2f945d08b990dc21bcc226849105760dc4109944289b33fcc79790db20ee525c86e44a18b1e0e6401587090c0610ec3168109242200dc940863110de4f241db9923017a02b400a97eb014204ba056d5e7015902f608580bd2c96457a056c481076e01740f384a117c22c8c59d80ad1e8d12862408be115f62fac59184db341d04d65f488cd17d504260158037250218c4316858f087621bc1cc8709021215243b987c2821300ac01b92810c6210d421d886f09420424101801506be0d9c09a84d903050426250858f073200ac384862d0c621f2c01b9281086a10ec437860325f215542f382d50212592c1af830323d25b122aac02b006e023c02e44a18b1e0e6401587090c5a18c43e5992317e200dc21d8603094241641f98015197e0fdc1fe805900b623040fe43f3975a2e0c1468b6687335a6401542c18ac20e64843402bb242180c01592f90582188c1f982c125f210b420782c70cbd13ae1a784c089cb180cacc863508bf1d5cbf243f3b00a0b062c8840f0c0600ac16098fd08765a1c2aa42c18b220b04015843b0c0618b431898fd2b320fcc90884e508be13aa272c2c1075e0ec42a843f38876180c316959931fa18c420c8591058200ac1f9845f09ca13aea1d883a89cb21543bc852488bf10ec30195990b22144424984e50cce590c1c284c087e7180caaf82cf25f20bac31883f308be18b42ba925b06ce10d4af3818288bf0fcc2a882c087e718c4167836706be18b420c858f0b220b0401599210876180c0af81d302e2103c24083f30a4a4cac8f0800f08bd0fce21d8511322219841f9801485834be401599210c060b0427586238c6e18ec61287570e8a601431186b305fe197e12b82088c47) (ReplayFast.packedGroup 6 0xe0c17d83878a3610a21c1c3190c5a19c42c7857d0056010c0ac861507d20bcc3bb83970b890c66a93843525f21daa0f3c061047207bc17595868087010c33786352b62180c5ff9599005602e4188876d2c86079c19e831883b342bc74b90c521960764838433d8496135cbf5406180c22df498a431983ce010c337860317fe566431a802b2b620c443b69643017208141679315002a0284181827f23ad0b06160940520d241b483799d51e1d0b0674a8e8f1d261a4472541e780864be4015866f0c0664d420595b1086a1daa021c0432ba2079a15cd0370faa3f2a0f3c0430862056401592f90c0618ec2c8833d03ce0b04301863b2a4e51542c8802b080e0ae2160c4310c0618ec04781f30b1e16442be8431005605640bc84f525ea3114677859f1a1d079e301802b25f2010c218863b0b22079c20382bd0c06056401584310c76164418c833d0b1e15f4a938b75114a196c21492f505633114677856d1a1d079e3018431233218ea021c0430056056430181e7236e49bc1b980830ac2164416084c905610da681b857b1f950b0611990b520ea433c7f88cd10002663a158c1e7008646dc04182330c060dcc2c882c1005646642038bc517461e545e141e783ce0ac415e83688433170c10c436986d2506410643719d2638cc0a58e4a86d3056401586030c7610b41b8845d05c90ac615e815900564be402181e70c0618ec216808f06e20da40f9820900b208348f9992305610dc685a90c91d3641d48678529094e55fcbba8f2c86d3079c22e8549324621ca0f3c2bd02b200ac0f385910c060c448cc833d080e07da0f3c2bd03cd0d6e6af958686af40dc738903b20525c447e541e78056164420381e6867b42d474d856d20e90c6681b8e710ada40a214ed0b521923a6c83a97111fe1079e97c808f0056010c8cc858f0b2215840ac83190406015414e81e703e6648cac682b106590a761b3817103d20a74196431982b200ac2b0859125f2023c14f8043040a0cf40f68319074a561a19ec02b233205642b085912bce0cb42a4829c865b432474d907528363cb218dce97218a41c4a0d8f268623180c20a862d17b9010e30180432ba263042c7857d0056010ca68840b08624be40ac861505e61bac97a85410ed50bce04682e723e659c415440438056010c176d78108150b5e74a852f1d1d047685785352189010e15e811d05ae180c021837300564be40ac82e783ee42d474d8df321aa5a3c82c421b8636086a16bc04308b90aa65778ac515e22b5c387878b073d047697c860300860dcc0464043a5f204748db926f0086079c0484043823a0b0421a952724de05040ac802b25f215842c882a32332102c2c7857d053a1bac32b854105524ba4af999230e4666ccc858042858358d42a6429d8dfa0ac45d89660823b056401585610b220a8c8cc840b053a18b4457811d057307dcb37854083ef223c577411d915e4664015859108164be430a82b923d204740d881f6857322bc0ac802b0ac21644151919905c90ac65e38bc50f0e2f0a151d0b5219237cc83a9447219d0a7e6228cef1a1e345c0ec8d18853b00ac97c82958b22102c3b541f78a9a08cc57241e59d2e06dc83841d9803e4942015c02b03b263f421d85ab28ee19b4301920d2b3216140f281e30ee208fc96941e58cda10ec30185ab241a51dcacc858526766484a9282b90f361e84c208863049a08fc24b9a1483b300ac02fc66d2c3100ae02f98f70055037e0f381f309e900ae21d805f006e21bc01584313242180c3a19329097612e4b21863a81af14bc75697af2109017e015848d0056180c02f8c2527a1017e0158431322e00ac02f80df0876180c9e880d705de2b3cad540d78c06035cc6140df8c2a354c0158431322e037a0dfc74f2e99037e97c805f0056648430198c30eb657442c780930f6e10ec37486eb10de0b940118cdb1ace663c69f405f80be037a08ec08d15962b5c577960d15d9037e39c802a81af163cc9087b680bf00acb13858f0b22648421d840f2d0e1ee2015d9210876180c015803710de017c34a97bd03b2035c2a880df0946082412383bf07060e0490881f72ede224c3ee40df8d2a1544bde843b006e21bcc9080df0ef207dc08e86b309265a2208ec2d70eae0d7c1c3976e81bf1a542a8820904965ef4554843b006e21bcc9083030932078c06f87570e8a0ac435940dfaef6661c31a40d783b2017c34a80d704121cec8eb40d780be1a540ec82330a9a00acbde843b006e21bc01f992102b2037c06b824703ca2b645818311052a016c540829d07fa2be408e80db0eae1d14359844b092222b445a884d101e54ecacf8ac7037e0d6c548429d997e252214ac05f0d2a0764119854d0056035c57281e5848e00dc02c805526560a5422c81e5053a18bc9f4429d806e180c31b843528790a56bde843b006e21bcc90845f03cb180c1b9808e823b18d408e865510ca41620ecc02b00be5ef45548695087600dc43793c93242180cbba81d9090211740848213052a457c18181e5033e12649d483f704120284151820d09ca0d5c1aa88aa852b10ec3bc81a103ee1acc249852283ef180c3a2833d09810796bde8aa9087600dc43799210c06457c181819f09324ea41fb82090142083402c86b303ea1d1427541d98056017cbde8aa90d2a10ec01b886f01ae07641d2915f2fd6)))) (q (q (ReplayFast.packedGroup 6 0x591c2058dc30f0202f491c8203238e0d9c0af88f8817b1e041d980bd238e2d8441a40bd87665d9c3c097b90e0a0c7c1b3814103a207a45e0882d322a3a84a02907a810f642c31a859117fe021cb43886f006e103a056c28323ad021ebd98bff0b6e18d42c7857d0b222ffc0158087052e59c41d783a52876648c2a48245017a02b48a280152e165faa14bc0870c6a163c2be859117fe00ac38199230a922fc482c8245006e0fcc8a2983100290916046840f15c9021e31a858f0afa16445ff802b0766591c6e18781010e0ab4381840f2a92471c08acb612229021e12291451ada03bcd0a405f86e2045458d8f24805700ac043805e84f7107ccb3412d828e04b211cc5c10471079635581e484af1be4813424da332117211fc785065108ee27d923484471bbc19a41e38872078a10cc4bf2899084e14b868283ef10ac46741e7858a20020f2c6a325bd010e02193f283b70f74c9e41d9b21a67020d4c6d9338d00ae02185f100865c840154159849e561c98a915f011e4592084d0c323423e3a02fc05f0085013e2f781ae8057010c9d792f9011a182c2c2866d0c2a354c301961931861a54a8293b92b32139402781092eea010c01584090cda679430a81591aa612040d4823f0ef21e3c86041a981425142084d41722f60934103404f808619b42c2815900561a5430198c3275e4be4046804f02120af43c7411586e2053458d8eda821342d468e8d1b21923a6c83a8df308fe433a027c0430cda58642c28695277204242ee804e821319b43018424809f010c33685852c321c5c1034043809e18546a987510085013e30a8d530086021c02740f180c245dc1ad40b985de0bfc12b404f8c2a354c02180b9009e0832070c01b2cad02e630184b4813b10d431b404f8c2a354c02186030afa163c31586310d52013c08486151aa6010c078862b25f21d6c2a6823301c201648db811c809f056401586151aa6010c07893d7021216442b0875b0e8a0a7c0bb809d009e461417080b8813b18546a985610b220a7cb2191dd013a02e605c811482ef0cf4b214109805618540ac8d5300864be408486310c561d6c2a68233023a64c4cd983f3057104760478b00821300ac2c88407021104561608371122a2c6c00f8cd11e410426015861502b2354c021862b07c203c42c8875b2d2a042417b82392196435483890c5023a3a5c253957f2bce3c9a084c159005618546a980430c5603c4b4a83e102121d143ad85910ac254940ec829f04722d8457581e72b0e0f2c11181e1017247740d440f1805618540ac8d53008618ac97c85910ac203c48f195f32a4a5d3c1f482a3011a1e3a078c5910056102c30a8d53008618ac97c80f101222baa078c02b0c2a05646a9804325f20f842c8862b0ac20af4205876b236e49bcb1a81770dfa0a8c4258791174903862a68233178102e619682d7017241a442990ac817314d429790c2808700ac3018043087a038430180b90c7602e40f2827b008502e6216802b080e00ac021843d017208ec31a821908ba056421a8431085a180c078808f053a128c10483bf247e67ac1be8381041a0f2c1aa99f1257e0452078c23b03ca00ac02180b90c6a2aa420c845d02b210c42168209049603c486081f70dd61de48af974081e310f430181db03e64a5cbb784170ca61ddc078855f04261aca11dc42d03ca02e4021802b06221bac3bc87772c860cf4102833d0bd6101c1ad41e58c060794154863a843319c431a41e5855210d4015840d017246cc021843d02b2185431f81e50ed602345768ae705ce1ae432c8653157e086457441e5a78e19c40f2823b17950aa697c802b008615f42c8858f08160bcc154876a8477180c468829704764fc431a40b9808610f4015860301720386337877117ba18d205cc603017218ec070802b085a101a070c603017218ec9e3831902b200ac30180b906e60ac433880e1008610c418d808f05da0a7218dc431278e180c1b991d70b7a0a042af8bfb2eea184c18d8cef1a2e31149ee8c70863703c43594213aeea1204109431981720822176c5510e0d0ac631a80b98056164420380e1008602e4316827b84f6175c21e802b02b2180c8db848d0852020c28d8d0f0b1232f213dc591008610f401581590c0610a4158851a8173163c2be80e1008610f401586032b322f7405c87772c860aa419e827a8553180c21a86a884f70aa4021843d0056180c05c959901c209ec047806084f700ac2c88159055a09ec8cc823903c90aa6021843d0c0656640158bdd0eee590c05c80e101e24f5c15440f1849608f4bf599a7262a457c24a80a101e10aa60ac802b01c2010c21e86032b322f743bb96430a3602e42c885612a4e0814030843123e60aa417582d104720c6a154d3152b0e00540f781d508b6147210dc1b91fd5038601582ed0c060e0c18c867105e60dcc0468ae71566010c015848d15de2b5c33893c7087a0564301861504360aa4070865903622afc1448356843747cc10d8aed0cb21e5455f828920b1038656b8ac505520c1432c8abf06d60382179c671008610f4301862d05e646dc9378429012207a40e7983b0a350bce316858f0afa19c4015804302b218541794383a78e00ac0ac860307060dcc31a8671011a133456b8ae7040e2acc8f9828d15da172481f42f385e60e5c2a04383808610f430183190c5a) (q (ReplayFast.packedGroup 6 0x381218cd10b06460c62179c845044e0bca191c2510806093c8868ead05e709b413188e30ac217dc2cb974911da23cc3f487fd245d0a3e82882f32ba20a3a18fd499034e5aac552431985c24372179d0dd06224374147831905e50c6e13697488633152c3e6824f321e0fcc19195e70bcd0c4604882fb8a961f3458042f383720bbe00690c3335e5f4c7c8428f851e4142176c09315710a3e147910a85d3588412882e783b65bda147d0dd051e023c17382bd1d5a098cbd78fe33146378a173c00d20de5f2474a428fa1ba0a3c00698e121710b8600690b8851f437408ec54b0f9a047210ac2630bfe09b447188452302454c8c1949d051e192410a934d005a0dec9db42d78ea610ac1db84652456151c25d84b90f964d84105d6b5233a082a01ec03d0b9d0b060468ab88553098c55c42a38ffa3d7a14fc01f04c6244cb0d42998c1e097a0e8c42d2e5a076ccd241c9a38e07cc47040ad8f0a2fac05681c90f0e46cc5f440ad8f0a2fb4c14920b015907263c2883f015b02b45f8414b82960744720414b96363af40a58e58813b5d3c04e82991d420a8c7fb81c920920e5401590f320f61e14119854d21ce0a7c5d681532aea1d8c59d87ed06b20d541a5882505522fac5ce8ba12db2073214cd74f054607243c2854d053214ec08e42b980365d4215ac01f05950726ba7809d05461e14119854d03920a6415a907b21ce0ae49248f3302a205a459d42b9aa9a37e4bcc8f9d057266cc79942b9828e137ca2c93d2856b0e6ccd9954d086a0ae416082b5028e054477142c19f66538470742b587860ad4bd884ad100a3b8a15cd08f1f020cdc2568a55056b138444c8c38839359140e442a982a655d48c783ec85330a8c04e900283930a8c04e81c90f0a1534119829920f6439c750979902a6007c1548785005660a459d83590c6a04d436698ed2ce10aa601582b902a62eb43c588be85330a641548eb7335e394a154c01f0596054ccfc4299a11e0796cd78f8083931e141198e651fee40347f18f63003e0ad204ed74f01390626245859707f5027604e818905461e142a6829900560b040e487610a660aa45f641c98a6600ac876904d094e0b5c753815303ca55fcaba872b1e721fb441297db03923e8c0c297b331650b5e253802b33663ce40a886b50af10b062998785205641fc1ca8761053d0a6615187850a9a0624299809d00560ae43b090ed20fe0b0475399b305310b063b0853302a62cec25399a12afe3e8c0b28f3885731e1414f8bed0726482cb658bf12a1a0ab2158d7d302ad0a6601590ed292e3ce20f2c01f274906261518ff3013b0a8c3c2802b05620ae41518785053202740f28395057210d4142852f05461e14015854d14aa2eb4cd98bdb05825bd444c88b92fa664945a581891f6e4eac77442c18a5e425478e84a72a22054490f41e585821d8415182b90a5e1e14015854f03c90b1644f8897118a224428441e5886a1e140f242c185460ae40158fe90a5e1e1414c802b2026129c21a99b324de13bc77d42b9ae9e0274142852f05461e142a6811c8533153c14c42b18ec2153c297878505610276ba7809c853310c48a5409d85720a8c3c2802b0a9a02720f2c72117d90276297878503ca02743b082b0813b14bc04e90611cfa3f640c782d6813b14bc52a809d0a5e0b04aa682c505310b062978447112e458452a8ebd335e5ddc0c780811cb217f4b9e409d9cd6404caa68dcf00365ddcba885fd0ac202720f2c52f038e1e14160876117da1e043bd96cb071e1a6c5a581e504410b5ecd9839b1e1a55a47bb42c58886225c8b097088533363470a84353366369c0a88298858314bc74590951fd240d40c7954d1bd24cdc3fc882522d266cc78e42b9ae9e0ae215ec40332ed0ae629782a30f0a00ac2a682b90ec22fb4c14920b17e202b429780672f3e047215cc2a300560ae4297802b2e46226445c887d0612588c2b084610c6a1cac15e945d2e225dd47a742bda026154cbdd8efb2f063d8a15ccfe9212a58fc0c7815311390ad60a695f085630a7c5f68393241618f45f842a98f025b2cb9242a38f0a18546a98012853f2fb4c148bac8533129c45b4087abbe231cab84013b216021c01580132ad6475c1c299c50a0d0a5e00684f8848b210c12287990f222fda122c84317721e345da420782be20da09dc15f0275004e009872d010d03ae00b801f1bb9013e0758ea08027021c3ad8013048a021c1d996472ad618248eb9645096a0d4c02782072eea0a643498a94809f55ac1a9964523ae09dc30483b30ac223e4027952d10fd0916015808724160ecc8eb8609096a09146b8878e848b182425a91e3040907467a7814d1dd1021eb0c8086822b10c421384bb0972590c31940f1a3ae02f636099c4815b1e043bd82e90d361c12043cbff2f66021c07885b705fe0bec01580bd015903c6043990b0c6a163c2c8802b048a10c49e8817918ea1c84a009703080e04541d283b303a20cf407841158c6a1644203802b2cb60d9c8e38203022909160158245052e084c8eb429d81320b8214bc1d3048b642c04380bd03a218d40158245040608f41af8295a842475a122d6313216021c05e81d10c6a16442b0802b0c2a1e0412291c72bce0cb428082b4848b642c05e81d10c6a163cb4c870483a30a5431a40bd8c6a00acb2d990b0b1e16442b097b90766) (ReplayFast.packedGroup 6 0x9ae029811d014a04220cdc0170e390426029828f01a6042422388991172066c1ff808d2206253cbbb85c107a6162c58483e30ae2118446a826b123a1c4435f87348337042402980d3051e0234158811d088e225c448819a85633aec709968f2249066e0cd83b715b606c425382b102e22a5405382d515920c14164884d10e247bca9a850c85633ac4b208da52d1e3d5a0cdd1391da25a3c714410980a6034c14785292205034e06995d101a60dd41478053033610bc3a481b90a961f3403c81412dea226445c8897001a29542179931056204221bec699074d0dd606995d101a6066c1b8c42f2dee0374b9686d9122e01e4061848286a7003485b43358a5242da15cc0052eed0ac615897768337034c0cd8c7c856351ac5c181410571066e27180d380a60ac419480d30336014c047811d06a60d5a158c2630336023c55c419b851e014c06982b103360ca60068e90862f64ec19a42d7b3fe3aca0cdc2b10b2a0b5c22388992496007413187e900da0504921803f07a6066c189810d268611e46d4856101aa126c31296b50e562dfc5c28b1d170221b418b846e86270034791419b85ae003485b8263088e22643f4806d0282492c002801d03360004253814d297e2c3408687b083370034792805f033655e216bc00d0a4e14a46888d13216e498c3d98f2285634e0405240d380a60a3c06982b11b060b361608447112e4584b848e60858314c473042b181a60bb2125d42f2545080e2988dc48207005c92540d381a63ad402980d303823832069c0d300a60a3c00681030b1663841ff83e3011a0c8c4a782a903eb3aac1668eb2825314a470141039d2200340e08dec81a702bc029828f0206149c0fa8eab0ed6080caf38171025202e40694203811a253c2538527088e22640468ab910be186c2fe82172abe2e3a069d7750dce0b541ee800f01a507d622388990fd2098c94c8e03088e22643f4826300da586c0029299029a55e46d8819b8bfa557a081c053051e066c0818eaa8337111444c87e904c64a6470181038a52023458040dd806e60ca06dc54702f20edc11b922b2d4607fa066c4152ded014e02990e0818b05540a68f370e963e82029c2b109c6014a057d2f1076e151c93f82d680a7014c19582c0812732fc06680d280b7098c16040538562024c05282b10e920ac4049805321ca349469082d680a7024c158819b01ba02bc02d8209041a014c36e801508ae0314241405b87ca106cbde8aa921ca349412d825f0412083402c805b04960edc1a785ed03e902be1ee80af065600fc0d88b8116fe2d4c06d83291639036e18980db02060dd44078b71121e5ad4b6e8b84815f00fc02d85e904060cac05742378a8e1d4c11b428b96a62dbc1458b728657098c74e419b86e23a72057cb7f163a2dc405786bc8277066c19d813a8573186cb8342b186560a3cae8842f0a960ae4158993106e7069c5a542ed84c60bb2195c08f05523a72194c05715710b862a5808f05722c02049c0930b2a0a3c27195d11bea152c21782b92f963fcc08b92c11645024e2ca828f01260ffc2c583e3064663841708d811d4e3a7c2ff84a7011a253ca5a937685c30b846fa42f18fce45843f788c5108e0c7a170d3350fce45843f788c5108e0ffc18f93870dde1ac45479713267903368e680cc81273a741478595012637d417890ab08564cd43f3915d0fde239c1e290e50a8e0b842ff95832f421cacbae8f9885c33484934858b26860b82178c5951bea4cd43f390ab0b160a3c86d97752dfa17f48ae955f05e108ee2a38179076e1d4cc3b81ff0f960cac08d40938b2a0a3c0498ff3065260842a5823b16010ca674e8df529aa42aa119c23316010c7e68f8d23042a438a170d0e51a4a0bc431490e2857f053415f42b984763fca147d051051e437419482e1057244b484d831f1c350ae61708329051e43741b9837d0ad20ae4caf826704da4a9c70e42e1a2160b84271832921ba02341548d872b22099c13692a71d890dc61318b7a86530b84b4a837105c243741c091331d86426c00f844511320ca4ba887e9223e1584aae97751ea50e061b890dd051e0d66884835918a2313c742995f2fee09b471d87131d890dc686e82e1051e003485c80a5880200dc48b98f7197e4cac44183f70dda105421092e707be15642c9973f23364eec22b86b33292098417e8347021a0292170c2e122150c7e00d8a9685c30a3c86e82e106e20c7c048980a86fb378cac8826704da4a9c84e4373a132389470c4371a02e3f8c1aad95f04ce09b4953901a863f0d5417090dd06e20c7cae887cc863f57442a582fb063e15a45e08cd100b20084af38f3e863f423c0f2d7d303c90b8686e8355051e0b84048831f05f50d6e01b88b285c30b84217972d2dee100401b81c71a960d6a1b8c28f22110daebe98fba86b7245c65f845707f64cac8cd99c286ab442c1aa828f1d5a44241acd70521090d5686e828f06aa3ab4884968f1c090d5686e800d06aa42e41abc401011e047421582e712310d56006808f023a42e41a9c03708024e54a32834bac2a4caa19ad1cd07c50a3e147905086533b0c18cc01f30ea3522147c319051e43741948334867b4cfca944335866a381419bc02512b90cd6702990522190cb6000853e8653020c15e82e086470ffc2d5843b2b262f5218cd10b21ba0c647568263183a))) (q (ReplayFast.packedGroup 6 0xce188808f02da0b2402d98f1097a093c1ba8b8b06025b5c9cb800f00665212180cb8b290606b41808ffa86eb093c25e91c1239e003c04f939730060462188ce9d0cc63fca164c1a702ae2a92041d0e5009e65c4147804f0106023474e854704c6007c03587e70fd245846fa95df263605847cc4083a1ca020c027811d04c6093c16442db8b6612e420a8464859348ac230932507b5047698b8e9c8107013c98b805b9d3a5c1486f404f80a6013c02d908880e35eac9bb405b809e440c027828f00b601c404182c92c7d020e038828f00b6013c2a58529023a401c0c78bc105f666bca4b80b100ae3eb435b8f4280ef0b6c2234071851e016c027805300e214a4b1f889910fa382400d86c529be5894afd8fad030a0804079936e80e35a54147805b009e014c2228899112e21f49e28eb11e861e0c0ad8fac80b74384027c05300ee420c03b805b00a6013c1478071001a020c0dc828db35e1f5a041d63f112e129c294828d0c1e10ec392818f06e901c6147805b00ee014c02780712c7e225c8b08529010600244a78a55139e07cc50c828900fd020eb1f889722c2129c42d85fd04b6099cc34807f004a1b5a038c083129e01c2187c00d20d50a36cff8fe9335e03aebe98f8680ef016c147804f01d60c3c1888383049e08141ca990f01c601dcbe981a702ae2d145a1828d168d0e560068fef2dea063c44b91613396020495b90c6870b19a40984383870658b4caf800104ce09b4cc792a720250e0e80796f5031e225c8b099cb01024adc893430f81d6016c02796951c4a380a075c0eb00b60a3c1e1804f061e0244038d77700e22ae40a083818c36085a187c05b051e03ac187963f112e129c1e19161001a216ccff85fd04b6099c03f8023004a00546f68e0b197e0cf621d9816861f06c4147963f113221f429480533016103c9e28bc103e607bc0ee8ba516422d2418780d901fe1f6443a8bd281d7016c147804f00a65a5419e80eb080658fc44c88131172225c1c093ab07050e061e184a7070103ae01b85290786152cbbb8b830c32186c5f3821717d60504b6180790ab203ac9664383a2c2129ccff949f0fc2105421d99312f963ba21c0d63f112e216c2fe8375afa6096c7b1835784ce61a219ec1b92c7e225c8b084a70786216c0c785fd25fa020219ad9a3331d016e029907700b6436a075c4153061016e14784a700b637d415180eb04ce4a9c87142a387860a8c9bb40eb804a006c07541f5a54e099c075c07f0fe6535c3fa405b80a641dc86d805b009e0a3cb4a98f7078603ac081c52d031e5f4c0d3854b169503ae25381031ebe5f4c3fe81572939016e86d805b215501ce3fa808080b70a3c027805300b6129c1e1803101d61abc081852d031e01cca1b848b0fea1fe445c885f11864eac2fe850d0cd204b4be9969904b6069c76e8fa31936551cae341039ffa330c38992a72fa63bc413395891ec5016eb4a804f80a60a3c027805b066a07d4178800d20da376c2948102866b016c0278053051e07d417082f1801a39fa170c263001a41b4294963f2e36590444c81b91e1e1fa408682d52aee0b5e036814d1ef107d602d828f009e0ca400f800d066a492a02dc05b1d3903ae151918280b7436c02d804f051e03ac85582630062500c7f940eb80a6016c14782630be6013c1e187f101d607d425382630be61fb48c680d305ae17f4131825b04ce0cca16bc2630be61f9c790878302b63e2a0fac053009e02342048aea81d7129c44a405b80a641da027c1f51d56016c0fa80eb009e0a3cb1f889704f7129c16b963f113221f401b843b10de4f1462487131c6d07d6075805b009e0a3c1319705003e17cc92587ef0fce14a442388c522c207d48828d411a8a08520fac251220103ae027828f00a603ac741963f112e129c29499ff1d1610ec30787250326557c72440eb80b6013c14780532106098c29484a72c7e59049258899000a1fa4a5f806d029a04740578f1d0e963e1a057d2b72ac5016e0278053086e0a3c02d808d2f9202bc6c29929320a009475c833d1d7902be08e963f112e22441e197770bfa14a40d8980b03ea2c04253843b0b564ca4330827b0ebe1eb43cf87a50a1a2b6c589952f1621016e0278053051e02344a7805b1d0635f429484a72c7e5ddc01294bf112e17f4745916100fe099c99e980a809f02bc029804f04a241dc74e826305e217ca027c0af00a60a3c83b82e101d63a8c7548c470ad2245c027817105aa0edc40681e6809f0f0c74f84a71c6a4d6c43d99ff10b63a9c2fe955f254e099c02740eb806e436c13185f30fce03ac086878306ae16ec7cf435784c615a41ed82f588c260da075c4a704c617cc3f6918d0fce0f0c3c1885b0bfa034caaf8edc81a70554a0d84670c2d02be05780531d3a03acb0d87ef0fce211c46291611bea0c7c99f92bc815f014c207876a80a702bc06980530213003485e40af815e0424ae88370818700dc061801482130424c7080af0212034c029828f313609ac0488449236a226c3f18e0922220bd4976410980a602bc2718310815f042405798d3021202bc0698d5300a602941ab830588565bdc238840125ce1b64a62843b2d0e4b1a057c0af00a6034c147826b088e0b2644b9161200e5c24704426b8a62401a057c10931c2034c08480af22310426084938104d50ac629485312021) (q (ReplayFast.packedGroup 6 0x10c42a3975d05f502c623080b085f73acc727826d2d821112139c11b1d5a014c08d828f00563aac759826d0a7e61a40008e4f1a92056c139428f9d3a046e029811b051e06fe21881bf21190a3e02986151aa6004c11dc5470739046e08d905900a640b482793dd2f6a3c1208dc0530236421411d90ff27ba3cfa11dd7b5221d046e08d805304760a3c15ccf1333aa420a147c02b2106422c136986902b63df211dc11b00a606be015816b803e5d442b080f08237014c87293fb21b65ed483b93dd1e5d040e62d801281e303c410440db9ac201b2029c05300664152029c0530236036c019828f020641147e7818f02d60244a4c91b5034e045c12b8a7c82d7063c0d7842f00ee5bdca35816b09d20dca081c0db00a6046c63e810301b600cc029811b06e200340dc97d30af5040e06d805300660a3c7e68103208d08debe98372823700cc816828f0066014c06d90451f9e06bc08d818f046e537c6e94237878606bc19a97d3046e09447b69057096252fa11bc18f1ee65bd4cc784b11132001ca5f87ab10260e1206dc05309c600cc06d9045205a38946e9411b80ee411206dd69500a700cc73980db051e014c019811b1f9e1f4c6e9411b8066014c06d8237227a023c03b811b05f508de0478077057a40b410bd85920a506be2988fce81db054c298971b2be2085c30d82b881b700cc739830d01da00cc89e9059062e08dc91586cf0ea60edc2a387c70e1605e404681af01b608ec0fd98772ebe131c7b2870108e6544c9da943b25b2478218bc30d01da014c1478033209e44f41ca8dd3002e339401283791eda026c8c29734861b014c019807681db0a3c029803320b203b47394305801a39c2076d13d060a0c342a383b70ea61f1c38582db046e48ac03b86cf02f203b491885b32d6a0d9a076c10d03f20e3c18b926b01da16ca18bd6b50e1255dc92a430da45608dc36783b70ea61c2c0bc854708566814bae96a318fd0ba69ca8037080209441748415062e0fda182c305061a413c1cac52907075904782430d821a05c403b99492702024e01b840105aa08f404983f726560fec20a93bb25cd0c16182902d209e129c294957f1e090c1603b902d021a6164182805b20b90c16c2c83c3094e14a4a5f804e85db05c40ff42db882a107c23242579f9e374c07b8f04823710acb7b83052e5a023c0ed40bf8dda0fea03bc00d2071014e0199044809f178482b403380a600cc844804f2ba20a3c029803300ee02fc08d82ed1cbe1f4c6be411b80ee00cc0278053051e023408d81af1bd63a347c4970f266906be0bc85470ea60edc0fd98770f8e0e3c0d7411b811a046c6f58e8d266a1f9c8b094872519046e25e81790332151c1db823701b607fc380978b0235020e42388c522c2085203bc04f2ba202fc1478033009e014c0418375011e0b6c0b6830d1cbe01dc12b8e8a861b098c1c1416d82da0c32041c033009e014c0418e8104c605e45968b1b1e260b54b41908c810702fc019804f00a61d2c1ca844711321fa404183971d1a30fc1db81ea872f098ca644083897a020c78f43958a4e00341ca4183afd6060a1cad90302f2557cab0833f285641ac210861129fa5d74ccb800f10de45b21c1c447112e458444c87e92496532400094371ddd0dd62988fde85b7069c1108aa484af095c946405584a241aa025c1fb03f22d5c025915f00aa497205fc05320ee00ce05f82db0066013c147837501220e0cbea91b502ae0e5413594de872b37346dc95b91b490e0e16d8375006602fc027828f070637346c599a11b7212f4cd08db9031e5bd444e814f0b450e0e012998f200d0dd60279971009e00cc05f82db223202342a3817924560edc23081fb030a02c216dc28f009e00cc05f8d5305b657446a9826b088e22643f490071aae3ac403b9267222e1c4c7a142dba62e003416d8d7321b23b44222801f11325d443f4887d0ac2618caaa980515523d7448b8b1b0d1a00442f680a32d790b6e98b83191d61095eae2942a820b14c403b40bf809e574405f410182ae01f205fc28f006602fc08097c900a6023c160980b088e2bac44b840922c239840c780772e12020499f8d8c820300cc05f800d011e0a3c08081051cda3a6c298818f00ee2a9476995c5122d04161319705003e01ac92587ef0fce14c442388c522c206e466b8cd9204608541288256820300cc05f808f051e013c3a98b1305520b04223889722c20ca416083c3122e2ae465f861d0c362bf4ba8966d0002140c03e40bf8066041404680bf0552363cc82802512ba3b4a05fc033020a0234006804f0a8e05e49158753076e4bc411d870b03fe07ec3e380f3017e0e3c08097351bd90416019804f00a60a3c16d8eb5007e00341319705020a4454188cd3308060bcc88d42db8a8e48ac3a982370d9e0dd4c33922b08c20e0c1ca91d1090a0b6c1884395801a392c0c980b0870748ac23082632b390dfec3590ba86eb5584bae43118786111444c88971026458416497f72c5a38ac180c00127b50b268b08e550962064ca0789172b0a099c9508eca806700cc8704083aac21192019c08300660244027828f05923ffc70097090fea1fa440993351d5246d479d92712faa3e92164c28f010600cc04882c9009e020ca15833f2fb21d4c0b6928d013e0d8c1bf81ac80670a3c02780832ba200ca02dc24f321d) (ReplayFast.packedGroup 6 0xbb206dc185067e036c04040fb824e2e4206dc26704c100fe59f81e917d5000eb4a80fb0206000c01f97811d6a00ac07e84390ba2416488d84450a7e226400087e901b6425caa999131f11036eba885610de100fe07d8103000600ac09f80db007e01da09fc03f01f6000c0818077087239cc2e8844511321fa443e813f274e588c77f955d205d04fe8e1844511321fa4816904f2aae3db206dc42d01b65cb201fc0032f0200fa06dc43903a24a0c139973f02360434ca4403f820603ec001802b007e5ed47408eb3088a226443e80db01d30cb46a440db88c2534ca31403f8206000c07d86151aa600fc074802b01b503a601b843910de151413c40db81b6151422288990fd2422c29f800100d205043a883b706ce5ad43e540db803e5d442b09610807f03ec0068e9101f6000c01f802b001a111414788990a7e1fa40008069028204fcb22805e807f000cb9081032386043407d85450056101c2228899112e1fa48b0803f230209b40118b9300c6084cce2838d2a7d00fe00690731f2a08ecaab90c6800700fc82a803f000603ec0818e7320b201dc21c80570802070cad68439006e10041fb849910de338406d891680af01dc01b843910de3384816985920a6245c20185b300b65974c8885af09862a4a01fc00301f6040c01f80571aa6042488c8439080200dc1fb8499038621bcad6801501b75fac07494bc80af03ec01f80030206036c19480571d69036e07d803f0006040c06d80fd0872100401b83f72aa60d6a06dc0db00af00dc21c840100ae0b0a06dc263001a067c791403f81f600fc06d8eb12112446418c910281b7000c07d80db1d6a098cbe4819f1e3d036e08180fb007e000c06d8e811d5612dc19484392b5a05de1948037087221bc71b8c492fee3abc20185b307f212642d7825522be643a06dc0fb00065f2439b403f800600fc84499571d6100fe00180fb01b63ad4006835f211a003401f9705062205da06dc00301f6036c740821daf9a38da06dc3b70206151407d80db0e6d067e00e94cc81b7036c21c82630be61fbc3f38847118a45840bb84030b660944b2e8499092616bc2d4819f056e2ff410a8d5a833f49fcc73417784c65c1426584811e82119c5bf40db801a41ac058c00d2e0a3c8ca0d856106fd000e081800320b204342a28171076e07e40d0819f24fe3384bf595e6800703ec0818171161a02c4b9c80db001a000c8648d65006e1b9a001d11902e22c3408680fd006e10e42009283329221bc1fb821d093205dc75a8263044e05c458691c3021a211400181f90a4e492c223800111321fa49b987b082ef0ebc1d28302800706140018fb081fb003486040db81b60034086854502e20edc0fc81a1033e49fcb9c8b0d01fa42da06dc10d0a8a05c41db81f90342067c93f8b0d01b603f408440db821a15140b883b703f206840cf818524fe2c348e180db01fb00dc21c8401329249ac1fb85192a7d036e0068e91001a098c1c240b181f6040c27d80b101b605dc1b9912b0a8603f20bbc0fb020602c406d911901b600340b88b0d238604344a7835f006e10e40bb886f1cb6142c14540db8a8a036a1b9c00d02e22c341af8037087221bc75a82632f9252ec136871321510d7e74d97c920e902c6058911901f602c4006810d218205dc75a428b8e263b4a0bbd08d2e0a016c88a40b181f6040c14580b130ce440a058c35f0a8a0edc086817103f2061405898670a8a49fc08681f903422c340cf843924d605dc7418eb9109e156ccaf40b1801a3a4c73f80b124550d7e1b983b702e2619c2a2927f021a07e40d08b0d033e10e4935835e86e70034c3390b68517040c07d828b1d62132c086854502e20edc0fc81a124fe2c348e18109087205dc3e4884f0a3209041b9428b8996040c086854502e20edc0fc81a124fe2c3407d828b065200dc21c81770f961f24427874d0a3256341fe83512d420962145c4cb020604342a28171076e07e40d0927f161a098c1c78037087205dc3e4884f0a320fdc1fe80592d420a2a1c7c26301f60434081854502e20edc0fc8185001a470c1c2cf8d00070534b1b80030b3503f608680a7036200fc54180fd16010d7e841970522010b0e45983f681f75a5407d4279880616cc13c965c82ef10e408681f9033e49acb5a80d50d9e563207dd0e5020603ec3a88545076e1f1c3ba876f0f96679c3a896192d6a0d7c161863502ee08121b9c03707ee0ff402c96a1116109e624c84930b5216bc1d583cf04f103ee07d904480af0edc2a29727033a0dccc30805701d103ee07d8e9c81b70edc06d40fba1ca438407d837121c50dce0ce815f03f50dc6471932710890c5e3f391610fde231442390b31a16343410a40fb81f6040c1db93590ea6436a07dc1030ee2151407d8251076e213c9ac953f0e561d345ab994921c20bb686f90770ad20a7a07dd0e10a8a1b4c03690aa81b70434176406d84c647d40368b1b029a32643898edc80db1dc42a280db00da06143f380fb11fd0c3684090b506663aa2081c05327ae040a17dc00d1d310a3e00690be84e7531421694150a8e1d3ca0380df03c22444ca4411b885a5bdcb96858d01ba120a081c1032f02014a081c11b1ce6046c0818e80822b55ec71b410382360a3c029802b0c2a354c08182730862151c3a799e705f63b1429f80011a92045492342fb8e9e))))) (q (q (q (ReplayFast.packedGroup 6 0x441205dc0b1007e00340558251216d02c601f8003016205ac34240b1815600ac8809705220502ae055803f043a040cb9081030006007c05581b1049e02c4128805b057a1a1c07981e103aa07b42408785027e0554a0d846701762c945988b29060e1b1c8a091eb17a504fe7a18c7918ee04cc7a240b1807e02ac0588108826b31bc6368f2b1e5204ce131808300d5040e01f81af00061a1401f80ab02065c14cab4103a222098c32840d3a2c65272067c10d006e036c20185d92cba220c21c96a7197e462406740ab8006034c05580d5af6a0312069c171021a000c069868505aa093cc67958c81a7000c0b8810d184a0b5406a98bf0e2500feb4a90771d3a000c01f8785018a5c8406940db821a643a069c003007e1e14062868704a2034c87590ad04c64adc19940d3a1c200fc131801f0e620eec03587ed231a1044069986d22b10316345802b0d1100fe01f907681071fbc04187e6807f3a7401f824f01b6098caf388a32e4243ac06282090ac24e4a06fc3172161036e001803f01b6037c33c90e481bf17cc3f391610fde2314423831f21c1036e33990e4807f3a74001803f0d0a036c451972f01be0fbc79840dfa7ba0534b228edc81b700fc00186892f6a1a1201fc02b007e228cace80d784c6438201fc02b0006309401f82631a721c4a01fc10d05ea5672001c003007e00ac3c291d72ad65c8405e9489040a09340e98351238d00fe00180d7007e1e14200814b0225017e29a852f223d00fe02f803f0211017e870803f81ae1d2406b80030f0a00fc21598d324d2682402f8ce101b61004a62972d2dee15fc238810302f205dc27a80df03924784ae4410388565bdcb968401006e4e549a981db047a4cac37791cd3092457a06dc0db00be01da06dd04500bf036c001805f0e56035c01f878531a66824215817924a6040c09988e11196184c8dd40db8006017c39580d7007e1e14c699a09085604fa02fc0d7007e10ac06d805f298a5cb4b7b95ef03b5017e06d805f05520ca206dc05f0006035c01f813501b505de3a3916d04461bb44414135b1a6044a06dc179001a1e14c699a090856036c3a381352e7611c49348d111a264d84967820925aa509209ac00d052e111c44c8e912486098c312856109ce246206dc1790f0a2fd4929817701b60e4c09a994680bf3a7402f82a882ef1e1429387990f1a13d45db966f17f104fe0bc9253020604cc0f981c9026b47a4ae441338f0a13d45f8966f0269040e39587850a4e1e4c3cb878909ea2ed4b378bf680bf035c01f81791a423a74692805f04c6077494686132b8204fa06dc10317d5017e0bc8d211d3a3494131926301fa04fa01fc00301b6017c001878501ae00fc5898133006e1004957819e8267036c03b8132807f036c001803f00bf1cc4827403f8266036c001878501ae017c089800d0f0a1f3c01f4133a08a036e06b80030f0a04cc02f80db0e62003485b8113880200dc052891731ee554c21c886f07ee1b9cc8840db82ee000c3c280d70226036a0cfc401006e067cb7b83e3082a164c00a83f70eba32fcc88871f2c2d067e36a811f0eb9044e089819e81b704cc00680030f0a035c06d803e80bf10140a5403f82262fac01f854903d207ccaa9836705aa017a0cfc40117b105de00180d70f0a044c58941338006035c3c281130266000a0a5c24f0b165fec2fd413382661cc486d413386562e1a089c61302261a643ae41139a86184c3ae869f0d3a2a6a06dc53506a5035eb4a80d720aa035c81680d71ce6036c0018785042e093caf3807700b659dc08981e103de07540f68f05308a62dc58d827c81af035c84480d701b63ac46a98003003e04cc22395f1113221f400f8d572efa618c7a1820101fa2c6a099c01f0a6a440c6ab84452ea222642b087e92eea03f4c32955481f7571c95340d781f6035c740412784da0b1206bc0fb01b6035c187825108060bcc84540d784c6036c0018785024e00dc06b843910de245caa98651049a2ae409984471706558c0f4854304ce09b4596814b04b20ce40f34133970a149c3cc879316722dcc1528b8681af036c13180fb00060d6406b9a0d088e000444b956322c2099c13693db254e5f647c3412784c6101c5bd40fb81b6000c093832902660944201803707861e148b2805b021a07bc0ea8eb3033e09b42ff843902ee59742cb974910ba23cc25287fd0a4204eca4e9489071a03ec727419f8f0a3acc756826d0ec214bccc441338006036c0938445113221f4099819f02f2150c757856932be0f54133846129fa096a0cfceab088a226492187311d5e15a4caf83cd0c3d04ce06d8003024e111444b916106520f0c1ac827b1d5604ccb16800100fa4f6c0c2928d1c9d04ce62b8c551d8214bc07e84471132225c40982c8824f5f2406d410383e62eda06dd0452d2a036c87040fd82f212f4c22833f040e557c0f5861103be06ca06dce9d0006098c07e872b0e62049c099907919e233cc78894c90fde1f9c42388c522c2085483f916102f21e1430780db1ef62c6c22881030a8641a4ade8afb04a25c0a099c73121b605e41318133027f3cbc58d8b2c8267098c2f987e722c21fbc462884708c60c7a093c12720ed040e8b08102824f098c0b885f30fce45843f788c5108e2c346928713063d036e06d928c8207529409995a281fb41dc14f856130d6) (q (ReplayFast.packedGroup 6 0x5e1478940299d02377c02480291ddd01260148025088a226444b87e922c264cc03e92911db100a6adb955c804f03dc29b84451132226c45080490fc6209c05a9429008e45a40e68469000e00a4013823106da45c4059409385aa5e0c0b280930d421ab4974833b0eae0d9205dc7592bcd01366a1804c814b025c01084ad028e15e49ad88110376474a049c2d5104101be062854d046501b62408163330501763398052802355ac1a3801123ba5fac1044003807e1654001404b801a59047804003800603140a58093009601b401f87490652046c001803f0e9201b4025809300de03141948c2500ba1a12037c03f014a01ba049c171021a000c06283b7007e3094049854503f201bc01b8439329221bccd3409382e2043401f806f01266522037c06d007e1d24194804b8006035c01f811300060314025806f007e044c00180c500da00ac0068c250c1e096c13386590176151468980da8177003485e835304c6558c279406f80ee01b6037803f0e9201b40898e8e80df01b4001803f00de40dc05d806f007e000c062806d206e309421d92830ca6030c0369037014a00fa037c003007e01bcbc0868480df000c062804b00da000c037803e8187030c02e406f80563094307825b08c6097c32d8655065e4a0c68790b1215a3e2c3898263095a01bc790406d807e1d240368e9c81bf10ac1eb40db8c1e096cb4c827f0bda03ec077851e80db4114001806d01af1a14bc0803e80db000c062803f00da10ac09b40d58856121a036c003018a035406b846300da00ac8788f3321ce3e74131979900de0cbc14c40d78056118c06b80da81ab000c0628c2501aa037c036c02b21b64384692806c81bf34bc38940d58006031406a87b51f51036e86d82bf1f31035627d80d502e2000c062810d076e07e414e95a881ab00fc0b88003021a3094263809b2e8e0444a05918508ea0044692841d05c65992066c401006e4a0c44191890199030e01b8401021a018c21d886f26560b1c2a299a709322aac1d596f7018607e2067c4390b7d02ee9e48684815717642f29283082a5cb202ec401006e4cac21d8499038656b40ac405781060e5a02ad7eb00b900fe06a9695007e39cc02b80cf0176000c0558057019e5d8c3ad803f01760154001867920b20a5cb2940cf807e39cc01f80bb00ae015400186790f9e007c03b95f10282033c1c1904e80af015c02a80bb007e037c03b4057807e39cc02a83c3017600fc001807704a21a1c82b90550bfe093c06d904f00ae5ddc82840df8006094409f40bb817600fcb4a8e72817702ec06ac03f205902ee01f90450176000c06297b50056040c00f803f0ed102ee06a803f0176411206ac03f20a502eec2c905480ab411401fc03f262e035406f800d02b6093c00180551cfe0af402d8403021607bc08e4055800600fc0ad972101aa037c02a80bb0d0d04760f081350b9a082205dd7212112098c006824f041202ec2b08ceb03ae41ca02ac0df01aa003402a815a81bf41dc06ac0d5007e000c612811d02b605e40b58251057a016c201810b03de07b409a86ed0baa17342d780df22bd05ae98b832882b700fc00180c50297052c0258684829700ac081411d807e035408e404b984a4a9cb4c86590095037e0a586870862037a0a5c75305b648ac3e285b30eea473209ac0372cba220c8c488f0820710c43a78547184a5d8cb1e84652b924ef425d84b92ef61f14374964281ab035401f800302b6040cb9086872e42093c006801f02f2579c104875324560edc05d8363026a1584230833f0295056e307802b01aa003401f931700063094953969904be196402580c504a2093c10291a3021212d41a4826316ea0d7a025c27f050205e42a38753076e1f141b386e90da217b40254159806e10ec437818281bf1d6cc6b40d581aa00fc00180df02065c8409fc0bb0d0d040e61281030189037e06a8037007e000c612802b04a210ec062886f0a8e4a9c91583b70ea61c4c2b1820b24ed0356001803f01aa5c8409f8687049e309406f82630412081469c856105aa48ac07e8f3708c2052e58d939281bf04fc01f80d52e4217cc06f836f21c504fe01f80d5262e000c09f860f2e42093c612826304b608241028d39050209fc2f182cf02b104fe001803f01aa19cc307824f262e4a9c12f82670cb208148d1830d06920d445ba40d58006309406280d502071a14218860923ae010c36082830b1e15f417f92f508c9035661280d50c1e00ac2a3826304b634e4140827f02f25a641db915f0bda07e206ac02b0be61f9c8b092a704ce459c8579705216102ee2a3840302f20b6c91583b70ea616ccb2e84532b920d9c2ea85a90dba47843e240b1a63e5cc4b9140ab88061d6c0bc97530bca16042e680db110659748e8988a807f5a54055803f210501aeb1f84a733fe225a01fc0ab1d0202c4055803f000601ac05d830f01aa00dc21c886f184a18248eb80bd041218b41c340d58572421205dc06b2e420354001406b807e02c4055800321121a1405d859d04c601ac3f787e7108e23148b08cf719f6085484540bb821a016c131800d20e633ac67682e120de020c8e182d6816302ac0159089007e1cdc00180ab0056422401f800d02b602c401b843b10de309438940b19f1a053421f40ab81563aac05d9721016102ee05d80ab003e35146a091030266) (ReplayFast.packedGroup 6 0x458400b802500fe05ac477965682e31d6c9f08479311621ba0b5c02517e6582a0add64502b60594946942b2fb20e2c073c0e70359059688f87d32021056e1d991031aae07aa0acc157266d04e69a08fad1e86666c88540db84d6442a013c0271ba6009c03b80db004e40b2037c68500a61e140374103997e1274262813881b7009c06d8c7d004e138c06dc0db1ce6005ca8a8fce81b706c40ac81710c7e036c73980170c7e06c4012815b0206414c2d58f6d029a50cc1e8818526ea41620adc017005618fc7b8815b029a0f440b240db82ea005c294802506f2322c06d964102d63dca0bac6c51c8d05c60ac808d2f0239cc82a9057004a005c0d884cb02ea149c29a87cf1eda337c67183b7326605343f387eb28664584bff87e3030a06440b8807e82eb005c29c95f082e324f40fe95a7256505ae5bc8ed682cb017482c415b8206418a0acc0250f45052e02987bd160100a68eb859118c20822013c0270052010201cd161007101060068dec8053009c0208028826b00ac704404180824be4705411d9b4a675470d41138056382a020c04126f65b3c6e280edb35e36c201cc18f007202ca020d13d1b060104076811d021a03fc2658bd7022657c42238001112e458403f82670872036412d84270e35047607f84472c82225c8b08d6f1b265454bec8001270903fe29b8dc481db01042659553021a03b46ce8e091b622e3caae85ff095a1f9c8b098eb01fe4d42089c113088e590400288971b225ffc6d240ed98420362020c041026a0472020c14b0f7e5d14b2280411b925e146d04041ac8201040768d92823b5ec408e85291b4236d4aae810d0fce386c8b0915d31d634f407fc0ff00fd0476bd8810d2c8204746d0414baa3e3814253814b021a04720a5c15f07660cfcbec835d04ee09d409ec33f02be557cc2282cf0842109c2ae976d027a04fe00783fc826f14a47024135af62043408e811f9856036208ec5292c7e044c44b80050f0656146dc4113888e22643f499131b61030e3a8867d11f60d9a05ac187064901066e697851b4900e63218080804f00a405a913d0226010401396cf28d605049bd80250072538c930889b0fc650a406140398bfe3d8cac8844504ce047444b4027885e4decb6799ad28d6050401383ff30b64534b0485870aee1184012863f0996401c08f837d090651f411184552216205421c842907ea0fdc2fe85972e7e173401c9729034a0c0c29283ad0ebe0ab4133807f28ea193a013d9ad26f65b3c0869007335e3f046568caf004e3b9a08dc475289d0436304859123ae64d414d820881df04343f34041808203ba07cc5510d022c02077c0ef004a3984a719261112e4584322807e81df005c22295911132099c3f497d907d50366b9486e72bce003c41740418082547c06c8615076618fc0129529088a099c44b916100fa06142b393db0a160014b2b942d044e03cc156868104b20814756834f2cf5036600b85ff0c2a0ecc0d8863f004a03bc07c84452b225944a168899113e225c133826f04e2089c11880f30fd223148b082ad32664d14aae97cf00fa1a040a0818501b207e40cb85450f6a207cbdc8c81105503e62ff80f9029a64cc3f3916126a24af407fc32f104503e60778557221103be01280170bfe18541d981b10c7e14a41bc97772c7e5904af88899113e225c0a09243118a4584be792bd00fa099c1378271030a0654077878501f213fcb28942d044e08c4079988103f21ea43da80ff2fb25ee462f40ff878e0f24ad3886114421d9434b40f9a57a099cbec8faa81df13ec26586810a9203ba020c04101f25e0475840f9802e06c401280f9088a3074b2b942d1132225c13282310fd2458441c955d00fa202c06c80fe81f3444421680f9112e04368b093e681f3544435d91148083044cc2d8eb130b60ecc0d88017004a04d408d813f026e149c6a88d5522323eb433f84ad029a64cca1987e70fd606140c8916122ba1f8c95e826704de0434c508171044e3d0c0208d3d01f20cbc5ac825d14325e3209bc017026d04fe00b8535026f0904af84135804a005cb1f8379112e458495e82672fb23eb208ed56726a1046ec2d95532215044e089811b023a547c2ff81b924c2227c46297cf29c604d40dc800d2d9e66b47c98c93004e3b6a09ac0250372498444b916100fe099ca71800d2fb2392a08ec00d26f63a4208dc0172a2a044c0dc84451132225c3f4924322c264ccaae800d0bfe4af4133811b2fb23b6a08dd7b90e56615c30f4113822610349e3810882274f6408440f781ee3c8a06bc02b021102d601480b501ae4be46ac8eb30362547c88980db8206036c29484a709b904360d881f901e60104ad38b328207005c01284452b22226444b942d2cae1fa48b0822b326601f41bb80d908f503be2948a552eed028e1a180a326c2130c09d8c872e4d035e05a92f901ae402206dc017004a1114b28942d1132225c3f491612aba479206bd4e3004a3acc00b97850336054ca1981851f5e3d14259910c816b4dec05a94e3313102d6b678f63016a030ecd68ede816b03dc00c85372bf500a66ef8029016a05d4a0e841b22f902d67ef80292fa6538c7be402782a2009a059c4a732f500a6014913d001a579cb948227018602d461f80b31cfd030e60a80b31bb502d600b9656816724044174049a6a21f9a014ce810052))) (q (ReplayFast.packedGroup 6 0x5dd4a839734824301ec09041779aee35e46c68d871b1612c429894be82eb360c70295fd1b6105ce0b180790832123ca7a4039aafa05cc6d08039112d05ce3df844282e30f0c285851282d736142368e1282c302a46c1415b823e374a08bc7710ce6198207bc409022e03dc53f40b1849220ccc438eb504ce02c20acc02b1d6504f6802957d1e81047e712802681cf58fc885407da4d210ec215811e804f01f46e9807d205a01f40738027085e664c03c40e7866e039a08fc60f0b9e184c25c92f526c24d9207cc42b17aa0ffc37783df25aa0c8a073c0f9004e01f404680e7001a047c014905481cf49a4006861501ce1a140298e730f0a185434280250e0654a4222826711321fa49a281412d3e1e3c470834d04b103e603e8027001a023407c811f027a5344820413d998a415208fd8e10be2410207cc42b001a185473980e70d0a03e4990819115d60f740ba81b881f3005c25b842b087210a4222942d0bfa226444b80f30fd2490c8b09345266e05040c280f92e6e095a073d8e1207103661ff83232e65009e03e8027209d01f606c807d1bbd036603e804101b2009c03e95d11c05036697c913d00fa009c70180d9027a022c6c181591c0a047c0738db082b330840bb413f8406381209ed13d01b2360cc70813f02b235a40b080fd07665f6419f82ff027905667028db1023f12c40c992331b3903666c1811f02b203640ad94311b9a36e470d8445028a13b20adc159087212dc38d820e823f0364b9c817326c656ec8b08e09315a05c4615865d181d036606c808b1b06047c0acc1670495047e0ac8615268211e40d38445023e055c101889d30e62a94550814104ce1a043da8c7504b5056621c84b72a8217f42228899248605fc07c40d9a6861584222889924860364bdc8daf186104a60948e0e80fb01f4013815902b60d4c217946d237e06e40b58313001a51c47c6415980fa009c0ac815baba2420a0acc15b02b206540b597d5004a663c2228897113645843f1946f1a6e3b8a0cad3132faa3d8c222889722c2577c801416b885e53e20acc15b02b2530c223889722c25c2487f415baba24dec800815b088a226c3f18d371e79056e217811b3362111444b9161004a54a4a378267194e07620acd37b200101f697c807c813b10ac95a40878e9e19f4ba6407d80fa009c740809d0116021c0c880171fc21114b2b8899112e089c3f49161268a4af40a0826723ae096c15782ab0836109c38a8680810f022c74080171fbe620c4198f13010e423204ec09d004e01f48418e8102b2624c8eb4159888a225c8b080172cae089c95e8267076659a415685470d01036ebe18208813b44f4013807d2116420c06d867b02b202740df4159801a331483540dba1063a04006988321123c4c8358cfd0492184cb9480db01fa4214ccd8f7c81b7009400b84b70a8610e4aa98b1b268a50cc3f481850c964aa413398a10ef9021e0a782ca80fb009c89e807d06a6547c006842b081a24641ef84711a2614f203ec027010e05ac06d913d00fa33140c8813f0116334c0bb413fa4d203d425b842b08724b442a1929303ee05dc09f973b039e55240ac407d82d6036c012810d088a064444b901122c24af403e826702b50646c0d844483070ecc13b81a106721dd41c84177a4d2638425b842b08724b440bb813f896e10ac21c81f70bea124c09f821882ef4514aa4820505560d2412c417582f25cea0b5c0db02d6022c0128615002e547cb2b9529044e099c913416b804a1114a94889704ce458403e815b830a056621c825b04b2109c94b81d90926497c29285452911036e06d913d1d563acc25b8025087217fc22295291132225c133924322c201f40c2929703b207dc12c84932916543a07ac43907fe5a1c1ff842b087207dc1ef40db9d5610e42e88eb0810f009c89e808706a60ca406d800d21720564a8f816a81b70d4c06d800d01ea433206dc00d06a6036c0128329001a005c1a984472be2225c8b0807d030a03d4c10868d1e51036e29790bd02b64302043c027010e036a07cc42b08f24d0cb0e84f6810f021c07c817702ea1114c0d900282ef05d40ac40e7afb24a34a15827701cd056601284452a52225c13391612fb205620bad8e102d70ecc30a81750d0205aa0bac5472cd1021e07c8ead059a05d475983b318963ad4297808703d6393a0bac3bd0a8e0094222889722c201f40c295df02ea07e4079942d000a00642e384d1094a471471b417582c2393a09ec13d06b905ae01280172cae54a4477966881f33aac00b861502ea648c2a484472be2225c0a0916102d6022c07c83ff15c905ae1d9816a82eb3aac01283b5002e1114a949651285a226444b8267044e03cc3f49161055a0aac9a2807d011605040c281f90f6a05d4c3895df2f723d220bad7b92fb25a9205fc6ef017d05969de969f0ea20d8a0adc5270e9e19f41e093cb33ce53a4b5c413989ee622c43792f481b7056c0868eb10272022c0b281752682036c0bb417581b6005caf88177028205d4340854f160105d63a983b505aa0d9a09cd103027205d20bbc0172be2111c58d889722c205da0bac3b302ea149c0bc84451132225c3f49161268a2c6c0bb8479268648ac8cc969f0d0209147e395df226505d600b95f1088e2c6c44b916102ea05de77395df1ea505d60bc83b308f248ac3408447112e) (q (ReplayFast.packedGroup 6 0x4c74080290026009c06893350fce458484580e1a56e4af2068d3350fce45849bb4029801a03440148dec81a300a408480d1278e00a43a040d18026009c014800d00560306c829072811716ac54786730226014a014c0291c125e040098dde808308bc020404786ea4212014c013004e0a140148729008d01d621c80cf307614749688493337d017e03c999100e9011e00990890052004c013828507d1010600c8848805301040148eb08083004c013802900825a3c88840298082004c0138285005600a40098027050a0234012802b00be3a2c743918104da08bc3fd87f7323a212442387e30a4e00640ac8293008e475c05e80151c620e4c0e280f3018207fc72f405f8026009c01580252d1e14fc85140418026009c02090891d62638404580d12206005c02f84472be2225c0a69161257a099cbec80d91f89017e142805f0a5200cc89886732265034604580252302458444b80e72205022e04583ff08725a1c6a991170c1e169c5ea825f09260d0454d408b9aa603d400b802523021fd43f4910329e6644c80395531f5901062f88e810db600ac8458017004a46043fa87e921065914c898f7c8027004cae8811d02b64be406840139c4a380c00980411c4a3714cd797d31b61004e7128e03001a38946f680e10082047c0ae8445112e458400983d3254e01e413384192a5202040cc8023030a040c045411f9c4a004c70292a706ae36c2009c0411c4a004c70e811f2fa636ea08fd63f112e458444c881307865ddc2fe84a7032661a49ed8267000e4ac40984117a84a579a089c43d022d0386068800d1c4a03840898dec81c303847128b8d1c0d044e06885ab088a226443e80d1022600044ae41139c4a0f646108561254e0834104828104fe078c1d0404181c2044c71281610081047607081139c4a111444c87e92c9a360a070c0d11c4a04d2068ce250026382a007c00f197e022e995833d081d00e621985ce8027004cae8808a8027022cbe9801304da00e40c883c3088a14fc26897fd1132225c00386e510264584017949d0576308c60681252759004e04595d101165f4c00980390116056c0c88445112e45840688dc71b66061ca1c80810002099cb1697510d8609647088561069e2f8a068c039088a226444b815b03220f0cbff8171099e620c6db403980720644704408b832200e404580d11b163014600802f84da657c00683c3088a14fc26897fd113e000401788c52ea235248a9856b0aca1694227937081a3022c0c880d1003e038413185ff2c36492c3f787e7108e23148b097cf04da020ca4e8291037a3042070c01f0072022c0c880d11b9a54541368e13018636e4069d75b30e5030eaf6818701a5022e006819101a200e40ad80c31be235fc0dc9859011637bc419988301c103b625e81670136520cb7898ef24f25f7418140d180260344c828d83099606c400f80ed04c617fcb0d924b07761fbc3f388c522c2454c464949c81db00e470440d1802664146c180d1002664141e1801f2fea09b407680391c26554c08e40d1802600e4c8283c3023e0344089803932d2352470984671b49047e0098039320a0f0cbfa81139b1636142858d7681db586c92587ef0fce239c42388c522c2084409b8c23042903866cc8df3029e0ad201cc03901c2010201cc1130072574408f403981c2380c0ca811f00720a14048962902d203840768174832b642c08f403981c20654009811f336605d401c8e02832b0384009811f336605d407f8443113221f40ca80210736367cc9f8d90832b0384009811f01fe10d421c860702b618546a9802b07a60f642b0985d0aa2065433d840f15ca0a9c1044195887218d431b95050eae181428a929328e503fe07f8e0282eb03846e2411f832a047c0708dc5198a59140ba419581c2360c08f801f01c23714a8a8e02823f047c089c0e10225047e070811f2ec606546c380c3088a225c8b0826d0a7e503c0008d7708d635220cac7d1023f047c0708d8282b3182401d829504bd047e22288990fd2007cba8856101c25dd40ca826881c3038408f828503220fa40ac4191b20a047a0bbce3708ce3aaa0b5c02b217d038608f80e100365332070c44501c2225c1439896826f1b8c372864c824344149ee8f448187004c0ad811f004e0f0c09b8161018604846bc8d8b1b0e0cd46c491931af2361c0c7853102ee111c44b916109a60202090c0c31b8a01ec09088990fd2499caf68db1097a168a0b0c027023e056c0098137011605840c88d8482c3152c3e683d3036e2b942e0840e826f056c08f8027026e33140b04137823e004c01381371ade05aa0c8cd832612054c6e2416b9c0636c40b5814717ae35e20b5d3091b0504de0688e031b8a54546c14013823e004c0204129826e04a2009c15b26be056c08f8027227a05ac0cd81610026030e3ad84451132189c6c140139b06057c0c883b302ca06dc2e083d3081e030c70f8549088a2b9444c887d0612004c12682a7178617245ad4191a386380c9ee8d9c82d7009c08f815b032205aa0cdc02b02c106460b081790eb65d8c6d884451132225c43e862722c232141808d8682d7056c97c815b023e009c0c8816b078602a46d88d8d0a16362a0c8c15b023e009c89e81911b6203442229751113215843f4985d032a36146ba963b1b1d0656c8998711b3d06466e197f5180e) (ReplayFast.packedGroup 6 0x4f6cc8986810a8a3a52019c447112e458444c924300260224c7d9179080a094c011980100fe099c15980332d1a158415585f9077100ce0068e9b2c823cb2014c02900320034019904321ae66bc7ca97d32e3a3a62019c00d003242f40148019006614dc2238899248610bc2ff8013007600f42b0968d0c3e64c4399872f0bfe14dc2238897016664fc44f88c52f9e4584006857b19263e4c18d99ff22a652742cc84a9031a223449396c6807b46b4273914c80774a940094033836200a40478537001a0064019868500765c6c13183692e8a012a01dc537129e52fc25484ab088e64fc2ff889f118a5f3c44b91611132490c0068e711882392c74b831b293a13fc2cc818d0d2e0cfc435833115a100ce0d880c9002500a60149469002500a600c8537088e225c8b0800d002666bc01496412a2a000403f8267048e5f64af38eda805366bc00681b1038e004c62283891c95006603e803b003201bc01980292252018c82f9011223e023cce5804522c2014c44b8c38806701f40198067007601bc00c808f00c500ce01e807d007601bc00c80290026100480c8e691fae40941588045088e049c019403d807a01f69e48012807b00ec014803d1d9e66bcbe98fc4807b006401d80290a6e01bc22388991172018c0098401007a023c1339609008a118402997df058a5f4c7de403d803200ec014853700de004c2008063088e023c44c9609008a22e423080532fbe1e142a68b99007a107c03e814102a2023418581a733762d2a046c26d1e1501f6a2f8b3b02d23ef201ec4012c12453401b928307ee5cfc01e4019807600a403e910300fa00ec0149007011a054c03e8013007601bc0e380190026100401b843907ee1264941808f272a4d4cc9d9265309e0f8c0638a94811b023403ec013080200dc21c83f7092600ec0e380bf00f9023601d8013038e00640148eb080df00ec037407d885a181ca40407185d6179a01dc013080200dc05f800322f263ec0449357255e4d4c17c82f7019a4eec8a2996307c500a6014803b0c2a01bc4758447113222e49218063011e011402980710f0a418482d8fd10a9a1d840c78b4b2baa2fb2038c615008a014c00984012c121184038941f20c9018e031801280e318540098401229a01142b0968d00a501be009806b80d6100401b943d00bf091c01b820501c60c7402f406b880202148a681db2c1100a60358013038e0064014406b8026100401b843907ee126494181c70032091ca1e82090ab2162c2dc820505d6017e2ed8118807718540098285007601ac142805f007618540098401229a01142b080530f0a08fc2a684471132490c639872b254a02b202fc03b050a1854009805f00d7023c031c2e900dd017e01d82850c2a004c200960908c201140298785047e153402f91212026063c11b405f8e62544444c946b11726592022c013080258248a680370d0a02ac2e68063239a220a01ed1cd00c500ee00981c700320a14014c08f0026100421c803707ee12649ca993b24ca174c1f140278ece3aaa00cc401006e10e41fb8493250602fc217914d2c12156436c85bf0d65004e01380130032377a013c00d003237b401d8013004e0a140148615087602bc0358045085601c403e805f007a014a038c09d008b01ac0578045003204a4038808d1c0501c60098027005210fc022406b815e00ec21d80710c1a01aa057c4470026009c014804504c602bc01d409d813a00ee022803b0026009c1b88028811b00640a6815526a901f600c852f1c09011600c80451b0501c600c813e80d7006407f403b9c160066009802701ce00640358013004e56441368267254e3a2a00cc013004e00a40e0801900d60ca200cc013004e01c4b4780b900d6004c0138071088a225c8b0803b004a564454b9377266e099c00c8185011a10ec307987b2b5601f2046cec527b6171a01dc013004e00a405c806b050a023401d86150122052c19b868481730cdc009802700d60a1404680290c2a00ec3428071045e2ac46308ac3017257cc21c80c106c20a2412d985315b6106c3088321337e45142499a148183004c013802900d60a14046861500761a1455c40919d5614a4756407181ea00ec0358eae807b00f4062406b804a257402280c080bf2f5435880f8807703d402f800d1d2200ec02f806b01b2034202ec05d1d3501ae02f80f50652017c06898e10026009c07a802900e202440358eaa8123017c07a8eb280e3017c01d80f51d59017e19b80450076017c0388013004a663c219982d1fbd01c601d804500be004c0138029211601ac841405f8026009cc82909c8077024402f80d101ea638416c803b10f249f40118eab1d6a544444b9161256e01fa01dc05f01a2024416c84190b1663841ff843901ea004c01380291d663aac62485ff004a1a3c038826d2cbe165c29385370a6a1d7c1fc83f51cc23ad4555803b2b5a6014bb6405f81ee10cc0098027050a017a07bc091002652cc07b85ab0c1e4a9c0898267004a01fc8b090830302423207bc091296603060098027004a14fc845409181ea003474880910026009c00680c1008b138c0224091812212dc21e80f70ffe034207bc719012303d41948013001a41ac2718013004e0034142821b01220114836802529b2673407b818529ee3de2022c013008a009a07ac013004e039e0e0802881a3)))) (q (q (ReplayFast.packedGroup 6 0x23ac7e4902f088e226444b881322c21f8439e404b804e004c01b8005010a4d7c3e6854b128e52e49a48141156e03cc22188a1104e012c02683812eed013600281e51fc5012e847943f1fc1009e002902d0c02004a00cc04d002601440258019004e013c01b843904a2100c1fc8597335e498444f88c506365f4c7d7404f801a01ba013c027009a004c001808f057a0ca200cc051009600640268013009e0d4c01b843904a2100c1fc8597220a17fca3c97d31f4d013e00c8eaa809701440138019009a012c827808d00ee004c1e185c1009e5a5cbe98f6c811b009c7394051804e0064026804b0026000c0dc80370872094420183f90b2e02fc028808d078640242ff826d0a0a2172046c013004e031a028c01300064002025c09d0026000c046806b0096014406280370872094420183f90b2e0014cd78447113e231418d80ea80a3001400981b9006e10e4128840307f23fa4223859700a1012e0098003011e0af40254051ae620c6a026c0270182032406680510026000c068813d1a9e0132068d261113221f42b483d508c2004ccd7995f04ce02ecbec8ad480a3006401380c10192033402899af2e8a393a066c019004e0304827910132be099c13692a72209032605f801300064014caf826704da4a9c80440c780063982062c00d000a0a32060c019004e02bc04e80b9008902fe00980031f9d02e600299af2fa63df2038c00300e102be002801300063f7a052c4670149009e0558026815b001493a40ab85ba004a04ec005210502360029286804f01140468019013a3aac01380130652110c44c887d278a016471b409d8032004c12380452bce0142046c00d002602344548e90811b0114009801900a2325c01b832880a305dc75785692b420f5201cc247076644ecc528050803312dc00c843d007200640228329002609445c68eae8033574400c407d800a422a038c0051fbd01ae002902c80a70034017c00520d500660298019002601f4017808f057900be759805300fa004c01b843910de00640e385ff008a111444f88c52f9e00bc038826d32be01aa038ce792fee01c4717402f9cba30ec017407d80a6001417d800d1ce239fc6208c43005d01c6222889722c2226443e806b0ad258b4caf83d5000209b4230943901da391a035ce7918a600ba029d5d1002600640e38329006e10e4437805300b6100c2d9965d092612642d785a922da5a6408c830302fe0b541d1836680a7004c02282470032579c22280531d5e225cbfb962d22c20004caf943904ce5f64715406385f20bf40f193bb0411016612381230409014e73397f71c5900660028013007e006401b843910de014cc248037050a3be404482472f124fbcc3f40538026001401f8019006e10e443782851df2150c0448053080659742d783e70752068455d40538026001401f8019006e10e443781f1050a3be42a18089048e2074bc49349076605e4c43976703f61a04b17922b03522aa2025c00505e101160028e808087629469d83e6800b004c02284010086000c01b8005038e012c047932b287a03949a98327017e03ea025c43b250616c401b8401265610bc8a696090446037421191cd2cb22372022c04501ae0012022c013000a010c001804500ce023c025803708024cac9ca80e526a60c9c05f81c701f5012e022804b001a014c031971d216d014e022804b001a010c00290390c1e647c85c80590452663a022c06b00a600140358013006e100405f932b0086000c022406b80960034194806b00df66bcbe98f8c80d70034ae890b680c7003402190388097004c02180030372012c029c013006e1004002932b085e5f2cc98835a8097004c0218003037200dc20080bf000a4cac022c1c7011e50f49a980e5064e03ea021d2f900090066006804a800b006400690bf000a004cc698043000610ac20094652dee5cb40ed80452e7e023cbea835b1105010e006804300320014009805331a6091c02290d280a7010c00c800d002600142e08247217e011621594652e5a65242bf80448087004c04496d3051e0066006801900a6004ca0a80050b22182402140598a6242e2029c10d0031011620080452dda039417585b90199011644180712775006600c8045217a0014ae88019008a014c81c88e504c63a42029c019008a001400998d30d0a000c0e385612686111444c87e900a6001400995e108e22464c69842b0412184c02c91a50552345462299be80a7004c00181b91ce2499c78040458026000c002842b2dee5cb40ed803baba2023a00cc03b008a06e400c8013048e0224002817907661354bb386810a8e4f7c06f80d52d7d012e00993171d21011600c803b002651a400982471d22579c0099319048e63ecc6496990c265ca4c688c71262a4d8400a80a1044a0c0a01dc013000a10acb7b972d03b6022403540198026634c002c019000a0d4a019d3f7000500b60af8234800b5e040024029801a004caa68e90800b006414780190212006401481b90026000c04491ad001a006401481b90026000c04498fb000a14a429a82471a2642e486083bd2276060c33b4005803200a40dc801300060224223889f112e231401980050026091c8b085ff09aa5dac1338681262201fc0408785001200b4c75837b2eee065c2558928800b111c44b916111321fa400684ad2ffe63ac002894f128e) (q (ReplayFast.packedGroup 6 0x3400f84452ea2352444c889f112e158423087e9108e4584aaa8027005e09b4a4e81b5300e0a4a017c0052eea4e9a013c7e92aaa0504c5d80188047008c00080290362023c009802f00760ca2006c001005206c40138067011e0034017c013003218546a9802b23ae02f4360820505060bf417f80350bb60152006c001005206c40138067011e0034009802f007700dc00080290362004c00c802b23ae5a6405e86fe804f0114011c01924de0004015956b23ae0d3c05e82048003004c00c9721000200a400980192a9a008c013804b007e4e7c01d404b8362006430a8d53000a004c0a98abd048633fc049403f8052001493090828077226444b87e922c2472c0344027804600a401380051a0a003483880190c2a354c009956b23ae09dc48b832f04ce0044b4d8f82804f008c0148019001a06c4002801323ae099c01d8037198a009cc39945d031e08842dd8f1680770014677803a8047008c000c445112e458400c801323ae4c64133856100fe0004ba8403b800a101c00c84310026091c30a8d5323ae4c64043827704ea466403082a1047100a6014803f003e00ec2b98013048e00a4c26803f800a3f7c01dc02900ce00640028013007e022412397210076132c0258051261259145c7404b807600640028013007e022412380532e420144056844311321fa4aae8f1280770014009803f048e6134002805b0076420c2228897009645840028013007e022400c802b2e42091c029824d086213541d981790eb6059413395c905ca61cca0793891a1206147c480592605016e00c8013000a35ac01f403b800a01748414029802600a401d800300b6023c05780130006132c7e780e908c202ec779405b8026018c01dc0130032553402d8019236e00a401d8e61003246dc0099721048e132c02980510c820454223403b803246dc0224029802600a4001806b2002004c001803a80d7004c0148063800600648db8e6080530064009954d0052016e0448e608053004c01480192a9a3aac730805d00b500a6014801880b700648db8013006e016c9a4978902163ad4756852f2e46225c448957123ae09dc13a9645186d0176bb1801880b7004c00c8247245101668ee820880a719f4a73404d805601f2023c00d02d60062011c00500261b2c00cc0470032008c00f804d2ea235242b09775040101360118047003e111444c87e910fa5554c318053008e006498297d904ce034a023c04d008e004c00c82850006003403790bc809b014c02695d10032008c02c820100b63d34cd7981c80b755640114059800a004cae89775237a02ea029c013008e0a140018019200d011e00c804720a9013e0c39432808f008c0548053009e004c123804700320164cd7805b2bce1bd4773405babce38fa02cd5e71e99014e00980190c023ac2027c047004655f400c80131d62180488140478046011c05480470032004c02680852c9e401a026c0191d61011e00c801300063f5a011c019000a422200cc01900465f24011804d008e014c0098037087621bc1428003038e1c4c009404d8032008c0028736808f0064011801300ce0a14001808f00a60af434282a88047006403380130046011c001808f057a085c0358047803201ec0098023008e016c4548247040a016402e4047809a111400c863f008e06c4009824700463be40028899112e1fa48b09267122e036c03186a50c22013c12d8099013e099c78b81570101018e0098247006e10e44378063009f004c123800501b6184412d941104ee5a64181404da5f201f2023c023000a3f7c0098037000a022440e934919fa00e2013c1b1000a011a011c077003201ec02940198026009c127804d00060064011804f011a01c40c796f5112e45840408267040a09641a786c280e302340388012811b004c03781b880e30bbc037c05b049e0814091805d863a179a027d5d100450136055802380260134001800d011e0064013804f057a0c140dc96f5331e063c08288a100463a64413939703960172027c00d00260af474a404d804e013c0268071002601bc1944071831e14c40098253088e663c44b802322c2020413398a1088e225c448889f118a17fc0098329080653ac32381890a1d01be1288eb2809f398400c8ead0026009c04482532ece19d475985ff0161010e1d982530112010a013c0710032009c02780ab00de0cd4b7a889722c2063c04082672ba20244082808d254e449a048d05d011b604c0594071804e013c05580c880df02ac038808d2ba201ba046c0ab00e215a4009962d2fee11140008899112e21f48b083d52872118405d97d31dc501c600980031fa60d5480b406fa23a66bc1b5404f8026009c00c804f050a000c756806f1cce063cb7a8105112e3b2c8b092b7010101be0098285000658b422297f70002225c037916100e200dc2dd810080e30cd40dc404f8026009c00c804f000639dc72e83351cf1013e02780191d5a0b04220889910fa3abc0098247004e56cc01095e700df0cd4716404f8026091c0448051004e00647578569009e02440bb97e080a300146fd8012809f01340138013048e15a4af3804f0882226443e97e6809f004c12395e7000a14bc75a922b0ac60822026c0191d59009e01380452ba2001402680b921050136009828500e1012e0029084804f0064002801300a60114013804b0006) (ReplayFast.packedGroup 6 0x16c0158001004a00748c095a50fea01c43f483ef2aa90086015802f00660004010979d11121fa40114021804209b489e802d04ce000400e97d904b6096458d85fd0836109c19780870052666c024938d00c600640c2854300e900ce9cf8020805b00849cf802100360004012801d005a00cc049805308da52ac037403384da004c364846d00b500b600d807b00ba0244ad280348043000401592bd0fea1fa4010802380e20004aae8025003a5694034913d163600cc0168022806701f403b402d87660234bec802d308a09d416785ec8057006c02840218056000495e87f50fd2557400c8001004244f402d807d016100ae0158001005e01040284021803a4af42d687f50fd221f4c6295548003009c01080010066016a010c001003a00ec31f802100e2016c0138039009601f42ff8285227a18fc053803f0032013404e8043005223b41e280cb2996129c043806b00c5013603e8285227a1682021c07d050a44f431f80a7005e0274014995b04ce135201fc3bd01120a1489e842b02f2151c9ef922b01be11943a981fb340a5a8c25d95130f8900e631f8785076601f4142913d00721a04b23403b80e200ec0284001804e000400140379816460a000c24700fa11b4038808907a60b7c000803f080e022401b934908620a1489e9319040a163c2be86210eb605e409c403f850a44f4044916b00c20ee4155875b1a69000600c8155000201945468208800300641e980a700020b7c00e8407278a00dc440934910060202010c0030042013201ec151007d006e00d803b807a001497c80130076000c01393350fce4584070403ba5f2004c01e800504c6183c01d800d0086009c01293350fce4584a1b8063087a647c00c92e100961dc4036802f256e4652036c04b00fe01f430786150076022c339877f0051010e006803d25f2023c03f807d0076010c01480370dce0252021c03d000a4be40098263029202e201ec03b09c600ec953828125f201fc03e8c7d007a15fcbe999ad0c262a6cb4c80ab0166179c98a80a10ded00fe0a3803e8077016c007c00f003700ac038400f801e006c03e807f007611b40018013004e64a4056802e8077003c00f800d25f2004cb0d87ef0fce211c8b0803b2e0a00ba01dc60f04c600ec12885ab004e5c24031811300964adcbac400f80da0294142803b003601f403f8005000605bc0139929005e16acbe98087001e05f4021816f254e09fc14095c7021e0b44169958c801f00ec0018027004a006c031800f045a4f6a036c0a5050a006c002818b00fe01f401d801b122e4a9c04c84f0807700ec02d801b25f2000c0578026807700a401d800d00b6001400f9435010e5d1400d403b81460034014803100b60f0c00d803b010e523400c80bb025900ee00d805b00fe01f40b1809b29ee027c2618185034600ec036802681470034014803100b6006c03180a3000a007ca1a81ab010e05b400c40a380360034031818f291a006491a817b2fa6028c0a38086817745d404240b3a5ca17bc0d2403b804a08b4a52401b8056016c01d801b004a07d2052d2f9002500ee013805b0076007c05292f9000601c40098029001a098ca1a8333010e099c307963280774be40598055014a000c00680290c1e4a9c12f8267065e459c3fa881310fa02ec23193c5007502ee04b81432bc502de25681870825029605292f9004e016c1288071005e5c1400940a5a5f2009c1288003016e01c4017805500b600342b480a50173118c04340b7803202ceae880048163164425792692ce902be00d9863110a1f94c55406b833a0a1489e806a815b041cb3f80fa81575a6407d40a3834e152c593409f8866172c18a4095880200dc1a5939480db026c0b1806d02222084be893150bb5017e123805f32910216a6587f528710206079809e80ef640c07e404385f2078a01cc089049e5a64021972900724de2024c14d0092644a035c4c301465c9a033c11b0872033cae192d126d5008e040808500d604cc03340218046008404a813300ed02760448037013a100420a841926ae04ec161405d80ba11b403d4011922e55ac1a28010813f02dc48b409d85ce5cb2000c001114502560008c168127000487d4091800243e2046c0011a55021e0008f98810b000469440818002349a03fc0011a4101f60008d2480f7000487b4077800237f2038c00121c101be000904c80d700048234067800243aa031c00121b90176000907c80b7000483b405980023bc202ac0011e5d014e000907e80a30004871404d800237fa025c00121c9011e0008d1e808b0004691403f80023b7201dc0011f3500d6000904a805f000486f4029800242aa013c0011be9008e0008dd08043000460c40198002436a009c001208900360008ff2800b3a74000c029000a003400080190056008a002c01300420a14001800d000200640158005012a5ebc7f44021801a000400c802b004200a4011d711220a008c0144021804200640158001002600a401380031fb1009e0098037000200640158023004e0064006800100560482013cc972011008e00c87d1001900860008046801b006401199b3004e00a400c802b0002111444c887d001a15841ec80211e890036142800c80530064000804c804f000400c802b0026008caa690568047006401580011d65003600c802b01e1000600080290046))) (q (ReplayFast.packedGroup 5 0x21a005c3c300b5002602a8007801a00ac0058007010e0024007809b02e64a6c0c293370fea1fdc43e87e300f210bc04d80252586016a007c0032972009a005d9b300e100260b18087336600ac0388007800e0024005800680075f4c00899b300e20044cd68087002600ac25685ff04da003c0068003002d001e25685ff010a3d7c00388192fd9004600d800d0022642c038401b8056004c02a97d3010e025c0c397ed22b65272008c0130022000cbe98087005612b42718017804e0a8c02d401180220056be980868023004c01585ff04da004402c800f801e0024005c00b2891004601585ff001a02dc00498f2801f061ca65807280030054043800f004e009400080550036004400b8019198a5d8c006801d0e1a016a00bc015010e003c0138017003603bcc89401d828a007200dc00f003e004c03e913d0036004401084b70152016c21580673041007e015800f000209b403882631a623674038802b11c615840109343005609b41318d31050a003c6ef801f2c990086015800f00220004038801900aa17fc010800d269e35bc04340218056003c01380170bfe000402a80112386021cc8980490fce0cbc8b088232579007e015800f1836307c0418dd2803b007c027400f80020154c28800e802b0004ba28054801f000400e83d3001e008402a80510006004c00680c3010e026c00a402180560074009807104da007c01086e5008e04ca010d64d2ade5d2200ec02b0026000c0008055008a011c02d800d2f0201c4471826301061584b4e9343003100568eb86c1002a087c1414011804e004400d806300fe01f402d97450c26570400e40118036018c0089745003b005c00c9603010d0046031800100aa00ac0088017004a5694142863f00425e2c00e4021804a0a141e1863f2a4617f408b401d993e32847d68877025e03c2008c011030a064c00d92a3010d006e00080548023000402a93370fea004400699a12f16021a008c01308da5efc0384001803a006c023804500a2016c000807100ae02a40094001800200340108019016a021c93387e722c201f403f939f257a459c013801100510086000800d003a016c93387e7110e053c00d805108621824010802900624d2c01b802f2742004a010ccc500c66684b228086803b5e0400e8071003600040068047008a0144933808300590076038801b000200340238045005e014493380830fce1fac00988870fc634dcb39802700be00a2000c02300560084000801d003255743f3916126ee00b6a8f8012803b008c01580210002009400e802d0026569403885832ea500b6011951f0041008e01085c100b6008c0db80128047) (q (ReplayFast.packedGroup 1 0x12001c001000a000c9af800d00125f4c003803d001600542568097030e04ac40b87f9266e009a005d7d30012000c015954d28d201c42ff800b016e) (ReplayFast.packedGroup 0 0xc00c95d10002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39457 : (runProg 6 (evenMask 217) (s39457,get4 s39457 0) p39457).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 58] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1375 := (m.upC 26 0 [18, 58] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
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
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [43] [24, 58] 0 1 (by decide))
  have Z5927 := (m.poolC false [43] [24, 58] 1 0 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h7 h8 h36 h38 h39 h44 h56 h66 h71 h82 h85 h94 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u86 := (R u94 (R u85 (R u82 Z1126 82) 85) 94)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s39457 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3415,(R (R Z7468 u44 44) u108 108),(R u1 Z3 1)⟩,⟨(R (R Z852 u18 18) u21 21),(R Z4476 u36 36),(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨Z1848,Z5953,Z1848,Z1848⟩,⟨(R u37 Z2714 37),(R Z6862 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R (R (R u7 (R Z324 u5 5) 7) u8 8) u39 39),Z3637,(R Z7747 u104 104),(R (R (R u7 (R Z324 u5 5) 7) u8 8) u39 39)⟩,⟨(R u85 Z1189 85),(R Z4744 u8 8),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R Z2165 u108 108),Z6213,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R Z2906 u104 104),(R (R Z6994 u44 44) u108 108),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R Z589 u44 44),Z3854,(R (R Z7819 u44 44) u108 108),(R Z589 u44 44)⟩,⟨(R u91 Z1392 91),(R (R Z4885 u8 8) u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2392,Z6552,Z2392,Z2392⟩,⟨Z3096,Z7229,Z3096,Z3096⟩⟩,⟨⟨(R u94 Z717 94),(R Z4152 u36 36),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u91 Z1585 91),(R (R Z5484 u56 56) u86 86),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2578,(R Z6723 u104 104),Z2578,Z2578⟩,⟨Z3262,Z7357,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3465,Z7484,(R u1 Z44 1)⟩,⟨(R u91 Z980 91),Z4551,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1896 101),(R (R Z6004 u44 44) u108 108),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6878,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z447 65),Z3696,Z7763,(R u65 Z447 65)⟩,⟨Z1237,(R Z4777 u8 8),Z1237,Z1237⟩,⟨(R Z2221 u108 108),(R (R Z6268 u44 44) u108 108),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2934 121),(R Z7011 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z618,Z3880,Z7835,Z618⟩,⟨(R u91 Z1425 91),(R (R Z5017 u36 36) u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2432,(R (R (R Z6602 u44 44) u104 104) u108 108),Z2432,Z2432⟩,⟨(R u121 Z3142 121),(R Z7257 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z760,Z4244,Z760,Z760⟩,⟨(R Z1632 u30 30),(R Z5689 u56 56),(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨Z2606,Z6759,Z2606,Z2606⟩,⟨Z3294,(R Z7374 u104 104),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3543,Z7657,(R Z162 u8 8)⟩,⟨Z1021,Z4616,Z1021,Z1021⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u39 39) u56 56),Z6065,(R (R (R (R Z2032 u36 36) u38 38) u39 39) u56 56),(R (R (R (R Z2032 u36 36) u38 38) u39 39) u56 56)⟩,⟨Z2819,Z6915,Z2819,Z2819⟩⟩,⟨⟨Z491,Z3750,(R (R Z7781 u44 44) u108 108),Z491⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4819 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2316 101),(R Z6318 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2952 57),Z7027,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z671,(R (R Z4012 u8 8) u36 36),Z671,Z671⟩,⟨(R u94 (R u85 Z1482 85) 94),Z5191,(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨Z2464,(R (R Z6629 u44 44) u108 108),Z2464,Z2464⟩,⟨(R u94 Z3188 94),(R (R Z7274 u44 44) u108 108),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨Z790,Z4312,Z790,Z790⟩,⟨Z1659,(R (R Z5770 u36 36) u56 56),Z1659,Z1659⟩,⟨Z2647,Z6783,Z2647,Z2647⟩,⟨Z3311,Z7392,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3579,Z7676,(R Z190 u66 66)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R Z4680 u56 56),(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨Z2117,Z6176,Z2117,Z2117⟩,⟨Z2853,(R (R Z6939 u44 44) u108 108),Z2853,Z2853⟩⟩,⟨⟨(R u91 Z544 91),Z3799,(R (R (R Z7800 u44 44) u104 104) u108 108),(R u91 Z544 91)⟩,⟨(R u27 Z1372 27),(R Z4858 u8 8),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2353 u38 38),(R (R Z6466 u44 44) u108 108),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7182,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z701,Z4080,Z701,Z701⟩,⟨(R u94 Z1549 94),(R (R Z5378 u36 36) u56 56),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2541,Z6654,Z2541,Z2541⟩,⟨Z3219,(R Z7299 u104 104),Z3219,Z3219⟩⟩,⟨⟨Z814,Z4396,Z814,Z814⟩,⟨(R Z1761 u66 66),(R Z5798 u56 56),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2684,Z6842,Z2684,Z2684⟩,⟨Z3352,Z7447,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3433,(R (R Z7472 u44 44) u108 108),(R u1 Z11 1)⟩,⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u86 86),Z4504,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u86 86),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u86 86)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5961,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z6866 u44 44) u108 108),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z396,Z3644,(R (R Z7751 u44 44) u108 108),Z396⟩,⟨Z1203,(R (R Z4753 u8 8) u86 86),Z1203,Z1203⟩,⟨(R Z2169 u108 108),Z6232,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R Z2910 u104 104),Z6998,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z593,Z3861,(R (R Z7823 u44 44) u108 108),Z593⟩,⟨(R u27 Z1397 27),(R (R Z4890 u8 8) u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2403 u39 39),Z6568,(R Z2403 u39 39),(R Z2403 u39 39)⟩,⟨(R Z3102 u108 108),Z7234,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z728,(R Z4176 u56 56),Z728,Z728⟩,⟨(R u91 Z1592 91),(R (R Z5505 u56 56) u86 86),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u82 Z2582 82),Z6727,(R u82 Z2582 82),(R u82 Z2582 82)⟩,⟨Z3267,Z7361,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3479,Z7643,(R u1 Z91 1)⟩,⟨Z995,(R Z4564 u36 36),Z995,Z995⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6009,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2784,Z6882,Z2784,Z2784⟩⟩,⟨⟨Z463,Z3715,Z7768,Z463⟩,⟨Z1247,(R Z4782 u8 8),Z1247,Z1247⟩,⟨(R u37 Z2281 37),Z6276,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2939 121),(R Z7015 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z639 u5 5),Z3885,Z7840,(R Z639 u5 5)⟩,⟨(R u91 Z1429 91),Z5079,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2437,(R Z6607 u104 104),Z2437,Z2437⟩,⟨Z3155,Z7262,Z3155,Z3155⟩⟩,⟨⟨Z773,Z4260,Z773,Z773⟩,⟨Z1640,(R Z5715 u36 36),Z1640,Z1640⟩,⟨Z2623,Z6764,Z2623,Z2623⟩,⟨Z3298,(R (R Z7378 u44 44) u108 108),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3551,(R Z7662 u104 104),(R (R Z167 u8 8) u36 36)⟩,⟨(R u82 Z1028 82),(R Z4636 u56 56),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z6074 u44 44) u108 108),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R (R Z2829 u39 39) u56 56),Z6922,(R (R Z2829 u39 39) u56 56),(R (R Z2829 u39 39) u56 56)⟩⟩,⟨⟨Z501,Z3758,Z7786,Z501⟩,⟨(R (R Z1328 u18 18) u30 30),(R (R Z4834 u8 8) u56 56),(R (R Z1328 u18 18) u30 30),(R (R Z1328 u18 18) u30 30)⟩,⟨Z2325,(R (R Z6324 u44 44) u108 108),Z2325,Z2325⟩,⟨(R u57 Z2956 57),Z7031,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z676,(R Z4024 u8 8),Z676,Z676⟩,⟨(R u94 Z1527 94),(R (R Z5273 u36 36) u56 56),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z6633 u44 44) u108 108),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3195,Z7278,Z3195,Z3195⟩⟩,⟨⟨(R Z801 u8 8),(R Z4336 u86 86),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5774 u36 36),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2662,Z6788,Z2662,Z2662⟩,⟨Z3315,Z7424,Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3595,(R Z7733 u104 104),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u7 Z1154 7),(R Z4696 u56 56),(R u7 Z1154 7),(R u7 Z1154 7)⟩,⟨Z2136,Z6195,Z2136,Z2136⟩,⟨Z2857,Z6943,Z2857,Z2857⟩⟩,⟨⟨(R u91 Z554 91),Z3817,(R Z7804 u104 104),(R u91 Z554 91)⟩,⟨(R u91 Z1379 91),(R (R Z4863 u8 8) u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2368,Z6471,Z2368,Z2368⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7186,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u94 Z705 94),Z4100,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u27 Z1554 27),Z5401,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2553,Z6689,Z2553,Z2553⟩,⟨Z3233,Z7333,Z3233,Z3233⟩⟩,⟨⟨Z818,Z4412,Z818,Z818⟩,⟨(R (R Z1786 u36 36) u39 39),(R Z5847 u56 56),(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨Z2688,Z6846,Z2688,Z2688⟩,⟨Z3373,Z7451,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3441,Z7476,(R u65 Z27 65)⟩,⟨(R u27 Z938 27),Z4524,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u37 Z1885 37),Z5969,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6870,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z3666,Z7755,(R (R Z404 u71 71) u104 104)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4761 u8 8),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z2194 u44 44),Z6256,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2917 57),(R (R Z7002 u44 44) u108 108),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z605,Z3866,(R (R Z7827 u44 44) u108 108),Z605⟩,⟨(R u27 Z1401 27),(R (R Z4898 u8 8) u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2414,(R (R Z6574 u44 44) u108 108),Z2414,Z2414⟩,⟨(R u57 Z3110 57),(R Z7249 u104 104),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u7 Z735 7),Z4192,(R u7 Z735 7),(R u7 Z735 7)⟩,⟨Z1603,(R Z5528 u56 56),Z1603,Z1603⟩,⟨(R u82 Z2586 82),Z6748,(R u82 Z2586 82),(R u82 Z2586 82)⟩,⟨Z3274,Z7365,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3509,Z7647,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1009,(R Z4580 u36 36),Z1009,Z1009⟩,⟨(R u101 Z1939 101),Z6024,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2796,Z6907,Z2796,Z2796⟩⟩,⟨⟨Z478,Z3721,(R Z7773 u104 104),Z478⟩,⟨(R Z1251 u86 86),(R (R Z4795 u8 8) u56 56),(R Z1251 u86 86),(R Z1251 u86 86)⟩,⟨(R u37 Z2291 37),Z6288,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2944 121),(R (R Z7019 u44 44) u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z644 u5 5),(R Z3984 u8 8),Z7846,(R Z644 u5 5)⟩,⟨(R (R Z1468 u21 21) u30 30),Z5139,(R (R Z1468 u21 21) u30 30),(R (R Z1468 u21 21) u30 30)⟩,⟨Z2444,(R Z6613 u104 104),Z2444,Z2444⟩,⟨Z3172,(R Z7266 u104 104),Z3172,Z3172⟩⟩,⟨⟨Z777,(R Z4276 u36 36),Z777,Z777⟩,⟨(R u94 Z1645 94),Z5736,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2632,(R (R Z6772 u44 44) u108 108),Z2632,Z2632⟩,⟨Z3302,(R (R Z7382 u44 44) u108 108),Z3302,Z3302⟩⟩⟩,⟨⟨⟨Z176,Z3568,(R (R Z7668 u44 44) u108 108),Z176⟩,⟨Z1032,Z4652,Z1032,Z1032⟩,⟨(R u57 Z2076 57),Z6084,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2834,Z6926,Z2834,Z2834⟩⟩,⟨⟨(R Z509 u66 66),Z3775,Z7791,(R Z509 u66 66)⟩,⟨(R u82 Z1347 82),(R (R Z4845 u8 8) u56 56),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2336,Z6335,Z2336,Z2336⟩,⟨(R u121 Z2976 121),Z7035,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z684,(R (R Z4036 u8 8) u56 56),Z684,Z684⟩,⟨(R u94 Z1533 94),Z5297,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R Z6641 u44 44) u108 108),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨(R u94 Z3199 94),Z7282,(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨Z806,(R (R Z4356 u56 56) u86 86),Z806,Z806⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z5779 u36 36) u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2676,(R Z6821 u104 104),Z2676,Z2676⟩,⟨Z3321,Z7428,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u86 86),Z3615,Z7737,(R (R (R Z294 u66 66) u69 69) u86 86)⟩,⟨(R u7 Z1168 7),(R Z4712 u56 56),(R u7 Z1168 7),(R u7 Z1168 7)⟩,⟨Z2148,Z6200,Z2148,Z2148⟩,⟨Z2889,Z6973,Z2889,Z2889⟩⟩,⟨⟨Z560,Z3824,(R Z7809 u104 104),Z560⟩,⟨(R u91 Z1383 91),(R (R Z4867 u8 8) u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2377,(R Z6537 u104 104),Z2377,Z2377⟩,⟨Z3052,(R Z7194 u104 104),Z3052,Z3052⟩⟩,⟨⟨(R u94 Z709 94),Z4116,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u27 Z1564 27),(R (R Z5439 u56 56) u86 86),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2564 u18 18),Z6695,(R Z2564 u18 18),(R Z2564 u18 18)⟩,⟨Z3245,Z7338,Z3245,Z3245⟩⟩,⟨⟨Z822,Z4436,Z822,Z822⟩,⟨Z1799,Z5851,Z1799,Z1799⟩,⟨Z2692,Z6853,Z2692,Z2692⟩,⟨Z3380,Z7460,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3449,Z7480,(R u1 Z37 1)⟩,⟨(R u27 Z954 27),(R Z4539 u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1891 101),(R Z5999 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2760,Z6874,Z2760,Z2760⟩⟩,⟨⟨(R u65 Z434 65),Z3690,Z7759,(R u65 Z434 65)⟩,⟨Z1233,(R Z4766 u8 8),Z1233,Z1233⟩,⟨Z2214,(R Z6262 u104 104),Z2214,Z2214⟩,⟨(R u121 Z2930 121),Z7007,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z614 u108 108),Z3875,(R (R Z7831 u44 44) u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1421 91),(R Z4902 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2427,Z6584,Z2427,Z2427⟩,⟨(R u57 Z3118 57),Z7253,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z751,Z4224,Z751,Z751⟩,⟨(R Z1628 u30 30),(R Z5568 u56 56),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2595,Z6755,Z2595,Z2595⟩,⟨Z3283,(R (R (R Z7370 u44 44) u104 104) u108 108),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3530,(R (R Z7653 u44 44) u108 108),(R u65 Z129 65)⟩,⟨Z1014,Z4600,Z1014,Z1014⟩,⟨(R u101 Z1995 101),Z6040,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2803 u86 86),Z6911,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨Z484,Z3743,(R (R Z7777 u44 44) u108 108),Z484⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R (R Z4809 u8 8) u56 56) u86 86),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2307 101),Z6311,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2948 57),Z7023,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4000 u8 8),Z7850,(R Z666 u69 69)⟩,⟨(R u94 (R u85 Z1475 85) 94),(R Z5161 u56 56),(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨Z2451,(R Z6620 u104 104),Z2451,Z2451⟩,⟨(R Z3182 u30 30),(R Z7270 u104 104),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨Z783,Z4296,Z783,Z783⟩,⟨Z1649,(R Z5749 u56 56),Z1649,Z1649⟩,⟨Z2642,Z6776,Z2642,Z2642⟩,⟨Z3307,Z7387,Z3307,Z3307⟩⟩⟩,⟨⟨⟨Z186,Z3574,(R (R Z7672 u44 44) u108 108),Z186⟩,⟨(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86),Z4664,(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86)⟩,⟨(R u121 Z2102 121),Z6092,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2841,Z6930,Z2841,Z2841⟩⟩,⟨⟨(R u27 Z518 27),Z3784,Z7795,(R u27 Z518 27)⟩,⟨(R u94 Z1352 94),(R Z4852 u8 8),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨Z2345,Z6347,Z2345,Z2345⟩,⟨(R u121 Z2980 121),Z7178,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z695 u30 30),Z4052,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u94 Z1542 94),Z5372,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u121 Z2516 121),(R (R Z6645 u44 44) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u94 Z3203 94),Z7288,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨Z810,Z4372,Z810,Z810⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5784 u36 36) u56 56),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2680,Z6826,Z2680,Z2680⟩,⟨Z3337,Z7432,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),Z3620,(R Z7742 u104 104),(R (R (R Z298 u66 66) u69 69) u86 86)⟩,⟨(R u85 Z1178 85),Z4728,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2161,(R (R Z6207 u44 44) u108 108),Z2161,Z2161⟩,⟨Z2896,Z6978,Z2896,Z2896⟩⟩,⟨⟨Z579,Z3835,(R Z7813 u104 104),Z579⟩,⟨(R u91 Z1388 91),(R Z4876 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2381,(R (R Z6542 u44 44) u108 108),Z2381,Z2381⟩,⟨(R Z3075 u44 44),Z7199,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u94 Z713 94),(R Z4132 u86 86),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u27 Z1571 27),(R Z5463 u86 86),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u82 Z2571 82),Z6716,(R u82 Z2571 82),(R u82 Z2571 82)⟩,⟨Z3257,Z7353,Z3257,Z3257⟩⟩,⟨⟨Z826,Z4460,Z826,Z826⟩,⟨Z1814,(R Z5871 u56 56),Z1814,Z1814⟩,⟨Z2697,(R Z6858 u104 104),Z2697,Z2697⟩,⟨Z3386,(R Z7464 u104 104),Z3386,Z3386⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3417,(R (R Z7469 u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R u82 Z924 82),Z4480,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1854,Z5954,Z1854,Z1854⟩,⟨(R u101 Z2729 101),(R (R Z6863 u44 44) u108 108),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z390,Z3639,(R (R Z7748 u44 44) u108 108),Z390⟩,⟨(R Z1199 u71 71),(R (R Z4747 u8 8) u56 56),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R Z2166 u108 108),Z6220,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2907,Z6995,Z2907,Z2907⟩⟩,⟨⟨(R Z590 u44 44),Z3858,(R (R Z7820 u44 44) u108 108),(R Z590 u44 44)⟩,⟨(R u91 Z1393 91),(R Z4886 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2395,Z6554,Z2395,Z2395⟩,⟨(R Z3099 u108 108),(R Z7230 u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z719,Z4156,Z719,Z719⟩,⟨(R u91 Z1586 91),(R (R Z5490 u56 56) u86 86),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2579,(R (R Z6724 u44 44) u108 108),Z2579,Z2579⟩,⟨Z3263,Z7358,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z88,Z3469,Z7485,Z88⟩,⟨(R u91 Z982 91),Z4552,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1898 101),Z6005,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6879,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z450 65),Z3708,Z7764,(R u65 Z450 65)⟩,⟨Z1244,(R Z4778 u8 8),Z1244,Z1244⟩,⟨Z2222,Z6269,Z2222,Z2222⟩,⟨(R u121 Z2935 121),(R Z7012 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z621,Z3881,Z7836,Z621⟩,⟨(R u91 Z1426 91),(R Z5038 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2433,(R (R (R Z6603 u44 44) u104 104) u108 108),Z2433,Z2433⟩,⟨(R u121 Z3143 121),(R (R Z7258 u44 44) u108 108),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z766,Z4248,Z766,Z766⟩,⟨(R u94 Z1634 94),(R Z5710 u36 36),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2616,Z6760,Z2616,Z2616⟩,⟨Z3295,(R Z7375 u104 104),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3545,Z7658,(R (R Z163 u8 8) u36 36)⟩,⟨Z1025,Z4620,Z1025,Z1025⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),Z6067,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39)⟩,⟨Z2821,Z6916,Z2821,Z2821⟩⟩,⟨⟨Z492,Z3754,Z7782,Z492⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4822 u8 8) u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2317 101),(R Z6320 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2953 57),Z7028,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z672,(R Z4016 u8 8),Z672,Z672⟩,⟨(R u94 Z1483 94),(R Z5204 u56 56),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2465,(R (R Z6630 u44 44) u108 108),Z2465,Z2465⟩,⟨Z3192,(R (R Z7275 u44 44) u108 108),Z3192,Z3192⟩⟩,⟨⟨Z793,(R Z4320 u86 86),Z793,Z793⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5771 u36 36),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2649,(R Z6785 u104 104),Z2649,Z2649⟩,⟨Z3312,Z7393,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3589,Z7678,(R Z191 u66 66)⟩,⟨Z1111,Z4684,Z1111,Z1111⟩,⟨Z2122,Z6185,Z2122,Z2122⟩,⟨Z2854,Z6940,Z2854,Z2854⟩⟩,⟨⟨(R u91 Z546 91),Z3810,(R (R (R Z7801 u44 44) u104 104) u108 108),(R u91 Z546 91)⟩,⟨(R u27 Z1375 27),(R (R Z4859 u8 8) u36 36),(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R Z2354 u38 38),(R (R Z6467 u44 44) u108 108),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7183,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z702,(R Z4084 u36 36),Z702,Z702⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z5379 u36 36),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨Z2544,Z6664,Z2544,Z2544⟩,⟨Z3220,(R (R Z7300 u44 44) u108 108),Z3220,Z3220⟩⟩,⟨⟨Z815,Z4400,Z815,Z815⟩,⟨(R Z1762 u66 66),(R Z5812 u56 56),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2685,Z6843,Z2685,Z2685⟩,⟨Z3353,Z7448,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3434,(R (R Z7473 u44 44) u108 108),(R u1 Z16 1)⟩,⟨(R u82 (R (R Z933 u66 66) u81 81) 82),Z4508,(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,⟨(R Z1867 u104 104),Z5962,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u101 Z2738 101),(R (R Z6867 u44 44) u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z3645,(R (R Z7752 u44 44) u108 108),(R (R Z401 u71 71) u104 104)⟩,⟨Z1206,(R Z4757 u8 8),Z1206,Z1206⟩,⟨Z2170,Z6245,Z2170,Z2170⟩,⟨(R Z2911 u104 104),Z6999,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z596,Z3862,(R (R Z7824 u44 44) u108 108),Z596⟩,⟨(R u27 Z1398 27),(R Z4891 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2404 u39 39),(R Z6569 u104 104),(R Z2404 u39 39),(R Z2404 u39 39)⟩,⟨(R Z3103 u108 108),Z7235,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u7 Z729 7),Z4180,(R u7 Z729 7),(R u7 Z729 7)⟩,⟨(R u91 Z1596 91),(R Z5506 u86 86),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u82 Z2583 82),Z6728,(R u82 Z2583 82),(R u82 Z2583 82)⟩,⟨Z3268,(R Z7362 u104 104),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3483,(R Z7644 u104 104),(R u1 Z92 1)⟩,⟨Z999,(R Z4568 u36 36),Z999,Z999⟩,⟨(R u101 Z1936 101),Z6012,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2790,Z6901,Z2790,Z2790⟩⟩,⟨⟨Z471,Z3716,(R (R (R Z7769 u44 44) u104 104) u108 108),Z471⟩,⟨(R Z1248 u86 86),(R Z4783 u8 8),(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨(R u37 Z2284 37),Z6277,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2940 121),(R (R Z7016 u44 44) u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z640 u5 5),Z3886,Z7841,(R Z640 u5 5)⟩,⟨(R u91 Z1430 91),(R Z5084 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2438,(R Z6608 u104 104),Z2438,Z2438⟩,⟨Z3158,Z7263,Z3158,Z3158⟩⟩,⟨⟨(R Z774 u71 71),Z4264,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1642,(R Z5716 u36 36),Z1642,Z1642⟩,⟨Z2626,Z6767,Z2626,Z2626⟩,⟨Z3299,(R (R Z7379 u44 44) u108 108),Z3299,Z3299⟩⟩⟩,⟨⟨⟨Z172,Z3563,(R Z7663 u104 104),Z172⟩,⟨(R u82 Z1029 82),Z4640,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z2064,(R (R Z6076 u44 44) u108 108),Z2064,Z2064⟩,⟨(R (R Z2830 u39 39) u56 56),Z6923,(R (R Z2830 u39 39) u56 56),(R (R Z2830 u39 39) u56 56)⟩⟩,⟨⟨Z504,Z3762,Z7787,Z504⟩,⟨(R (R Z1329 u18 18) u30 30),(R (R Z4839 u8 8) u36 36),(R (R Z1329 u18 18) u30 30),(R (R Z1329 u18 18) u30 30)⟩,⟨Z2329,Z6325,Z2329,Z2329⟩,⟨(R u121 Z2973 121),Z7032,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z678,(R Z4028 u8 8),Z678,Z678⟩,⟨(R u94 Z1529 94),(R Z5294 u56 56),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R Z6636 u44 44) u108 108),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3196,Z7279,Z3196,Z3196⟩⟩,⟨⟨(R Z802 u8 8),(R Z4340 u86 86),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z5775 u36 36) u56 56),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R (R Z2673 u36 36) u56 56),Z6789,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3316,Z7425,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3596,(R (R Z7734 u44 44) u108 108),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u7 Z1156 7),Z4700,(R u7 Z1156 7),(R u7 Z1156 7)⟩,⟨(R Z2138 u44 44),Z6196,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2858,Z6944,Z2858,Z2858⟩⟩,⟨⟨(R u91 Z555 91),Z3818,(R Z7805 u104 104),(R u91 Z555 91)⟩,⟨(R u91 Z1380 91),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2371,Z6533,Z2371,Z2371⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7187,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z706,Z4104,Z706,Z706⟩,⟨(R u27 Z1558 27),Z5415,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2558,Z6690,Z2558,Z2558⟩,⟨Z3234,Z7334,Z3234,Z3234⟩⟩,⟨⟨Z819,Z4416,Z819,Z819⟩,⟨(R (R Z1787 u36 36) u39 39),(R Z5848 u56 56),(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨Z2689,Z6847,Z2689,Z2689⟩,⟨Z3375,(R Z7453 u104 104),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3443,Z7477,(R u65 Z32 65)⟩,⟨(R u27 Z941 27),Z4528,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),Z5990,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6871,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R Z405 u104 104),Z3668,Z7756,(R Z405 u104 104)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4762 u8 8),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2207,Z6257,Z2207,Z2207⟩,⟨(R u57 Z2923 57),Z7003,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z608,Z3868,(R (R Z7828 u44 44) u108 108),Z608⟩,⟨(R u27 Z1402 27),(R (R Z4899 u8 8) u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2415,(R (R Z6576 u44 44) u108 108),Z2415,Z2415⟩,⟨(R u57 Z3111 57),(R (R Z7250 u44 44) u108 108),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u7 Z739 7),(R Z4196 u86 86),(R u7 Z739 7),(R u7 Z739 7)⟩,⟨Z1606,(R (R Z5547 u36 36) u56 56),Z1606,Z1606⟩,⟨(R u82 Z2587 82),Z6749,(R u82 Z2587 82),(R u82 Z2587 82)⟩,⟨Z3276,Z7366,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3510,Z7648,(R u65 Z116 65)⟩,⟨(R Z1011 u18 18),(R Z4584 u36 36),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R u101 Z1940 101),Z6036,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2800,Z6908,Z2800,Z2800⟩⟩,⟨⟨Z480,Z3722,(R Z7774 u104 104),Z480⟩,⟨Z1252,(R (R (R Z4803 u8 8) u36 36) u86 86),Z1252,Z1252⟩,⟨(R u37 Z2294 37),Z6304,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2945 121),(R (R Z7020 u44 44) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z647,(R Z3988 u8 8),Z7847,Z647⟩,⟨(R (R Z1469 u21 21) u30 30),(R Z5144 u56 56),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2445,(R Z6615 u104 104),Z2445,Z2445⟩,⟨Z3175,(R Z7267 u104 104),Z3175,Z3175⟩⟩,⟨⟨Z778,Z4284,Z778,Z778⟩,⟨(R u94 Z1646 94),Z5737,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2636,Z6773,Z2636,Z2636⟩,⟨Z3303,Z7383,Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z177,Z3569,(R (R Z7669 u44 44) u108 108),Z177⟩,⟨Z1034,Z4656,Z1034,Z1034⟩,⟨(R u121 Z2093 121),Z6085,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2837,Z6927,Z2837,Z2837⟩⟩,⟨⟨(R Z510 u66 66),Z3776,Z7792,(R Z510 u66 66)⟩,⟨(R u82 Z1348 82),(R Z4846 u8 8),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2339,Z6340,Z2339,Z2339⟩,⟨(R u121 Z2977 121),Z7036,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z686,(R Z4040 u8 8),Z686,Z686⟩,⟨(R u94 Z1536 94),(R (R Z5323 u56 56) u86 86),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u57 Z2490 57),(R (R Z6642 u44 44) u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u94 Z3200 94),Z7284,(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩,⟨⟨Z807,(R Z4360 u86 86),Z807,Z807⟩,⟨Z1712,(R Z5780 u36 36),Z1712,Z1712⟩,⟨Z2677,(R (R Z6822 u44 44) u108 108),Z2677,Z2677⟩,⟨Z3322,Z7429,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3616,Z7739,(R (R Z295 u66 66) u69 69)⟩,⟨(R Z1170 u21 21),(R Z4716 u56 56),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2150,(R Z6201 u104 104),Z2150,Z2150⟩,⟨Z2890,(R (R Z6975 u44 44) u108 108),Z2890,Z2890⟩⟩,⟨⟨Z565,Z3825,(R Z7810 u104 104),Z565⟩,⟨(R u91 Z1384 91),(R Z4869 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2378,(R Z6539 u104 104),Z2378,Z2378⟩,⟨Z3070,(R (R Z7195 u44 44) u108 108),Z3070,Z3070⟩⟩,⟨⟨Z710,Z4120,Z710,Z710⟩,⟨(R u27 Z1565 27),(R (R Z5460 u56 56) u86 86),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2565 u18 18),Z6708,(R Z2565 u18 18),(R Z2565 u18 18)⟩,⟨Z3246,Z7339,Z3246,Z3246⟩⟩,⟨⟨Z823,Z4448,Z823,Z823⟩,⟨Z1811,Z5852,Z1811,Z1811⟩,⟨Z2693,Z6855,Z2693,Z2693⟩,⟨Z3382,(R (R (R Z7461 u44 44) u104 104) u108 108),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3456,Z7481,(R u1 Z39 1)⟩,⟨(R u91 Z967 91),(R Z4540 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1892 101),(R (R Z6001 u44 44) u108 108),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2762,Z6875,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z437 65),Z3691,Z7760,(R u65 Z437 65)⟩,⟨Z1234,(R Z4767 u8 8),Z1234,Z1234⟩,⟨(R Z2217 u108 108),(R Z6264 u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2931 121),Z7008,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z615 u108 108),Z3876,(R (R Z7832 u44 44) u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1422 91),(R Z4903 u8 8),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2429,Z6597,Z2429,Z2429⟩,⟨(R u121 Z3132 121),Z7254,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z753,Z4228,Z753,Z753⟩,⟨(R Z1629 u30 30),(R Z5616 u36 36),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2597,(R Z6756 u104 104),Z2597,Z2597⟩,⟨Z3291,(R Z7371 u104 104),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3539,Z7654,(R u65 Z130 65)⟩,⟨(R u82 Z1016 82),Z4604,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u101 Z1996 101),Z6041,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2804 u86 86),Z6912,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨Z485,Z3745,(R (R Z7778 u44 44) u108 108),Z485⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4810 u8 8) u86 86),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2310 101),Z6312,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2949 57),Z7024,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z668 u69 69),(R Z4004 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u94 Z1476 94),(R Z5174 u56 56),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2455,(R Z6624 u104 104),Z2455,Z2455⟩,⟨(R Z3184 u30 30),(R Z7271 u104 104),(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨Z784,(R Z4300 u56 56),Z784,Z784⟩,⟨Z1651,Z5750,Z1651,Z1651⟩,⟨Z2644,Z6777,Z2644,Z2644⟩,⟨Z3308,Z7388,Z3308,Z3308⟩⟩⟩,⟨⟨⟨Z187,Z3575,Z7673,Z187⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86),Z4668,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86)⟩,⟨(R u121 Z2106 121),Z6098,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2842,Z6931,Z2842,Z2842⟩⟩,⟨⟨(R u27 Z522 27),Z3786,(R (R (R Z7797 u44 44) u104 104) u108 108),(R u27 Z522 27)⟩,⟨(R u27 Z1363 27),(R (R Z4855 u8 8) u56 56),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2348,Z6348,Z2348,Z2348⟩,⟨(R u121 Z2981 121),Z7179,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z698,Z4056,Z698,Z698⟩,⟨(R u94 Z1545 94),(R Z5375 u36 36),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u121 Z2519 121),(R (R Z6646 u44 44) u108 108),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R u94 Z3204 94),Z7290,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨Z811,Z4380,Z811,Z811⟩,⟨(R Z1737 u38 38),(R (R Z5785 u36 36) u56 56),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2681,Z6839,Z2681,Z2681⟩,⟨Z3339,Z7444,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),Z3632,(R Z7743 u104 104),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨Z1181,Z4732,Z1181,Z1181⟩,⟨Z2162,(R (R Z6208 u44 44) u108 108),Z2162,Z2162⟩,⟨Z2898,Z6979,Z2898,Z2898⟩⟩,⟨⟨Z582,Z3837,(R Z7815 u104 104),Z582⟩,⟨(R u91 Z1389 91),(R Z4877 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2382,(R (R Z6543 u44 44) u108 108),Z2382,Z2382⟩,⟨(R Z3076 u44 44),Z7200,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u94 Z714 94),Z4140,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u27 Z1572 27),(R (R (R Z5469 u36 36) u56 56) u86 86),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2573,Z6719,Z2573,Z2573⟩,⟨Z3258,(R Z7354 u104 104),Z3258,Z3258⟩⟩,⟨⟨Z827,Z4464,Z827,Z827⟩,⟨Z1815,(R (R Z5926 u44 44) u108 108),Z1815,Z1815⟩,⟨Z2699,(R Z6859 u104 104),Z2699,Z2699⟩,⟨Z3388,(R Z7465 u104 104),Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3420,(R (R Z7470 u44 44) u108 108),(R u1 Z7 1)⟩,⟨(R (R u82 (R (R Z930 u66 66) u81 81) 82) u86 86),Z4488,(R (R u82 (R (R Z930 u66 66) u81 81) 82) u86 86),(R (R u82 (R (R Z930 u66 66) u81 81) 82) u86 86)⟩,⟨Z1860,Z5955,Z1860,Z1860⟩,⟨(R u101 Z2732 101),(R (R Z6864 u44 44) u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z391,Z3641,(R (R Z7749 u44 44) u108 108),Z391⟩,⟨Z1201,(R Z4751 u8 8),Z1201,Z1201⟩,⟨(R Z2167 u108 108),Z6221,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R Z2908 u104 104),Z6996,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R Z591 u44 44),Z3859,(R (R Z7821 u44 44) u108 108),(R Z591 u44 44)⟩,⟨(R u27 Z1395 27),(R Z4887 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2398,Z6556,Z2398,Z2398⟩,⟨Z3100,(R (R Z7231 u44 44) u108 108),Z3100,Z3100⟩⟩,⟨⟨Z724,Z4160,Z724,Z724⟩,⟨(R u91 Z1590 91),(R (R Z5503 u56 56) u86 86),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u82 Z2580 82),Z6725,(R u82 Z2580 82),(R u82 Z2580 82)⟩,⟨Z3264,Z7359,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3472,Z7486,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z985 u81 81),(R Z4556 u36 36),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u101 Z1899 101),Z6006,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6880,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z455,Z3710,Z7765,Z455⟩,⟨Z1245,(R (R Z4780 u8 8) u56 56),Z1245,Z1245⟩,⟨Z2276,Z6270,Z2276,Z2276⟩,⟨(R u121 Z2936 121),(R Z7013 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z622,Z3882,Z7837,Z622⟩,⟨(R u91 Z1427 91),Z5064,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2434,(R (R (R Z6604 u44 44) u104 104) u108 108),Z2434,Z2434⟩,⟨(R u121 Z3144 121),Z7259,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z771 u71 71),Z4252,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u94 Z1635 94),(R (R Z5713 u36 36) u56 56),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2618,Z6761,Z2618,Z2618⟩,⟨Z3296,(R Z7376 u104 104),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3546,(R (R (R Z7660 u44 44) u104 104) u108 108),(R (R Z164 u8 8) u36 36)⟩,⟨(R u82 Z1026 82),Z4624,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56),Z6068,(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56),(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56)⟩,⟨Z2824,Z6917,Z2824,Z2824⟩⟩,⟨⟨Z495,Z3756,Z7783,Z495⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4828 u8 8) u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2320 101),(R (R Z6321 u44 44) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2954 57),Z7029,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z673,(R Z4020 u8 8),Z673,Z673⟩,⟨(R u85 Z1487 85),(R (R Z5218 u56 56) u86 86),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2471,(R (R Z6631 u44 44) u108 108),Z2471,Z2471⟩,⟨(R u94 Z3193 94),(R (R Z7276 u44 44) u108 108),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨Z796,(R Z4328 u86 86),Z796,Z796⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5772 u36 36),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2651,(R (R Z6786 u44 44) u108 108),Z2651,Z2651⟩,⟨Z3313,Z7395,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3591,Z7680,(R Z193 u66 66)⟩,⟨(R (R (R Z1117 u18 18) u21 21) u30 30),Z4688,(R (R (R Z1117 u18 18) u21 21) u30 30),(R (R (R Z1117 u18 18) u21 21) u30 30)⟩,⟨Z2134,Z6193,Z2134,Z2134⟩,⟨Z2855,Z6941,Z2855,Z2855⟩⟩,⟨⟨(R u91 Z548 91),Z3811,(R (R (R Z7802 u44 44) u104 104) u108 108),(R u91 Z548 91)⟩,⟨(R u27 Z1377 27),(R (R Z4861 u8 8) u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2355 u38 38),(R (R Z6468 u44 44) u108 108),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7184,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u94 Z703 94),Z4088,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u94 (R Z1551 u86 86) 94),(R Z5381 u36 36),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨Z2547,Z6672,Z2547,Z2547⟩,⟨Z3225,Z7301,Z3225,Z3225⟩⟩,⟨⟨Z816,Z4404,Z816,Z816⟩,⟨(R Z1763 u66 66),(R Z5819 u56 56),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2686,Z6844,Z2686,Z2686⟩,⟨Z3359,Z7449,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3437,Z7474,(R (R u1 Z18 1) u5 5)⟩,⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u86 86),(R Z4516 u36 36),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u86 86),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u86 86)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5965,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u101 Z2740 101),(R (R Z6868 u44 44) u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z3661,(R (R Z7753 u44 44) u108 108),(R (R Z402 u71 71) u104 104)⟩,⟨Z1212,(R (R Z4758 u8 8) u36 36),Z1212,Z1212⟩,⟨Z2181,Z6248,Z2181,Z2181⟩,⟨(R u57 Z2915 57),Z7000,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z602,Z3863,(R (R Z7825 u44 44) u108 108),Z602⟩,⟨(R u27 Z1399 27),(R Z4892 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2406 u39 39),(R Z6571 u104 104),(R Z2406 u39 39),(R Z2406 u39 39)⟩,⟨Z3105,Z7236,Z3105,Z3105⟩⟩,⟨⟨(R u7 Z732 7),Z4184,(R u7 Z732 7),(R u7 Z732 7)⟩,⟨(R u91 Z1597 91),(R Z5507 u86 86),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2584,Z6729,Z2584,Z2584⟩,⟨Z3270,(R (R Z7363 u44 44) u108 108),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3486,(R (R Z7645 u44 44) u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1006,(R Z4572 u36 36),Z1006,Z1006⟩,⟨(R u101 Z1937 101),Z6016,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2791,Z6902,Z2791,Z2791⟩⟩,⟨⟨Z472,Z3718,(R Z7770 u104 104),Z472⟩,⟨(R Z1249 u86 86),(R (R Z4789 u8 8) u36 36),(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R u37 Z2285 37),Z6281,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2942 121),(R (R Z7017 u44 44) u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z642 u5 5),(R Z3976 u8 8),Z7843,(R Z642 u5 5)⟩,⟨Z1446,(R (R Z5098 u56 56) u86 86),Z1446,Z1446⟩,⟨Z2439,(R Z6609 u104 104),Z2439,Z2439⟩,⟨Z3160,Z7264,Z3160,Z3160⟩⟩,⟨⟨(R Z775 u71 71),Z4268,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u94 Z1643 94),(R Z5734 u56 56),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2627,Z6769,Z2627,Z2627⟩,⟨Z3300,(R (R Z7380 u44 44) u108 108),Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z173,Z3564,(R Z7665 u104 104),Z173⟩,⟨(R u82 Z1030 82),Z4644,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u57 Z2067 57),Z6080,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R Z2831 u39 39) u56 56),(R Z6924 u104 104),(R (R Z2831 u39 39) u56 56),(R (R Z2831 u39 39) u56 56)⟩⟩,⟨⟨(R Z506 u66 66),Z3763,Z7788,(R Z506 u66 66)⟩,⟨(R Z1330 u30 30),(R Z4842 u8 8),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2332,Z6332,Z2332,Z2332⟩,⟨(R u121 Z2974 121),Z7033,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z680,(R Z4032 u8 8),Z680,Z680⟩,⟨(R u94 Z1530 94),Z5295,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R Z2485 u104 104),(R (R Z6637 u44 44) u108 108),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨(R u94 Z3197 94),Z7280,(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨(R Z803 u8 8),(R Z4352 u86 86),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5776 u36 36),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2674,Z6790,Z2674,Z2674⟩,⟨Z3317,(R Z7426 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3613,Z7735,(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u7 Z1158 7),Z4704,(R u7 Z1158 7),(R u7 Z1158 7)⟩,⟨(R Z2140 u44 44),Z6197,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2886,Z6945,Z2886,Z2886⟩⟩,⟨⟨(R u91 Z557 91),Z3820,(R Z7806 u104 104),(R u91 Z557 91)⟩,⟨(R u91 Z1381 91),(R (R Z4865 u8 8) u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2374,Z6535,Z2374,Z2374⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7190,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u94 Z707 94),(R Z4108 u56 56),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u27 Z1559 27),Z5417,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2562,Z6691,Z2562,Z2562⟩,⟨Z3239,(R (R Z7336 u44 44) u108 108),Z3239,Z3239⟩⟩,⟨⟨Z820,Z4428,Z820,Z820⟩,⟨(R (R Z1788 u36 36) u39 39),(R Z5849 u56 56),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨Z2690,(R (R Z6849 u44 44) u108 108),Z2690,Z2690⟩,⟨Z3376,(R (R Z7454 u44 44) u108 108),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z3445,Z7478,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨(R u27 Z945 27),Z4532,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1889 101),Z5992,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2753,Z6872,Z2753,Z2753⟩⟩,⟨⟨Z406,Z3670,Z7757,Z406⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z4764 u8 8) u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2209,Z6260,Z2209,Z2209⟩,⟨(R u57 Z2928 57),Z7004,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z612,Z3873,(R (R Z7829 u44 44) u108 108),Z612⟩,⟨(R u27 Z1403 27),(R (R Z4900 u8 8) u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2418,Z6577,Z2418,Z2418⟩,⟨(R u57 Z3112 57),Z7251,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u7 Z742 7),Z4212,(R u7 Z742 7),(R u7 Z742 7)⟩,⟨Z1626,(R Z5548 u36 36),Z1626,Z1626⟩,⟨Z2588,Z6752,Z2588,Z2588⟩,⟨Z3277,Z7368,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3512,Z7650,(R u65 Z117 65)⟩,⟨(R Z1012 u18 18),(R Z4588 u36 36),(R Z1012 u18 18),(R Z1012 u18 18)⟩,⟨(R u101 Z1941 101),Z6037,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2801 u86 86),(R Z6909 u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z481,Z3724,(R Z7775 u104 104),Z481⟩,⟨(R Z1253 u86 86),(R (R Z4804 u8 8) u86 86),(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R u37 Z2296 37),Z6309,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z2946,(R (R Z7021 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z650,(R (R Z3992 u8 8) u86 86),Z7848,Z650⟩,⟨(R Z1470 u30 30),(R (R Z5153 u36 36) u56 56),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2449,(R Z6618 u104 104),Z2449,Z2449⟩,⟨(R Z3180 u30 30),(R Z7268 u104 104),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z780,Z4288,Z780,Z780⟩,⟨(R u94 Z1647 94),(R Z5747 u56 56),(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2639,Z6774,Z2639,Z2639⟩,⟨Z3304,Z7385,Z3304,Z3304⟩⟩⟩,⟨⟨⟨Z184,Z3570,(R (R Z7670 u44 44) u108 108),Z184⟩,⟨Z1035,(R Z4659 u56 56),Z1035,Z1035⟩,⟨(R u121 Z2096 121),Z6086,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2839,Z6928,Z2839,Z2839⟩⟩,⟨⟨(R Z511 u66 66),Z3780,Z7793,(R Z511 u66 66)⟩,⟨(R u94 (R u82 Z1350 82) 94),(R Z4847 u8 8),(R u94 (R u82 Z1350 82) 94),(R u94 (R u82 Z1350 82) 94)⟩,⟨Z2341,Z6341,Z2341,Z2341⟩,⟨(R u121 Z2978 121),Z7173,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z689,(R Z4044 u8 8),Z689,Z689⟩,⟨(R u94 Z1538 94),Z5366,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u57 Z2497 57),(R (R Z6643 u44 44) u108 108),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3201,Z7286,Z3201,Z3201⟩⟩,⟨⟨Z808,(R Z4364 u86 86),Z808,Z808⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5782 u36 36),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2678,Z6823,Z2678,Z2678⟩,⟨Z3326,Z7430,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),Z3618,Z7740,(R (R (R Z296 u66 66) u69 69) u86 86)⟩,⟨(R u85 Z1175 85),(R Z4720 u56 56),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2152,(R Z6203 u104 104),Z2152,Z2152⟩,⟨Z2892,Z6976,Z2892,Z2892⟩⟩,⟨⟨Z567,Z3830,(R Z7811 u104 104),Z567⟩,⟨(R u91 Z1385 91),(R Z4870 u8 8),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2379,(R Z6540 u104 104),Z2379,Z2379⟩,⟨(R Z3073 u44 44),Z7196,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨(R u94 Z711 94),Z4124,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u27 Z1566 27),(R Z5461 u86 86),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2567 u18 18),Z6714,(R Z2567 u18 18),(R Z2567 u18 18)⟩,⟨Z3247,Z7340,Z3247,Z3247⟩⟩,⟨⟨Z824,Z4452,Z824,Z824⟩,⟨Z1812,(R Z5869 u56 56),Z1812,Z1812⟩,⟨Z2695,(R (R (R Z6856 u44 44) u104 104) u108 108),Z2695,Z2695⟩,⟨Z3384,(R Z7462 u104 104),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3458,Z7482,(R u1 Z40 1)⟩,⟨(R u91 Z971 91),Z4544,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1894 101),(R (R Z6002 u44 44) u108 108),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2771,Z6876,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z441 65),Z3692,Z7761,(R u65 Z441 65)⟩,⟨Z1235,(R (R Z4774 u8 8) u36 36),Z1235,Z1235⟩,⟨(R Z2219 u108 108),(R (R Z6265 u44 44) u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2932 121),(R (R (R Z7009 u44 44) u104 104) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z616 u108 108),Z3877,Z7833,(R Z616 u108 108)⟩,⟨(R u91 Z1423 91),(R (R Z4962 u56 56) u86 86),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2430,Z6599,Z2430,Z2430⟩,⟨(R u121 Z3136 121),Z7255,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z754,Z4232,Z754,Z754⟩,⟨(R Z1630 u30 30),(R Z5634 u56 56),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2600,(R (R Z6757 u44 44) u108 108),Z2600,Z2600⟩,⟨Z3292,(R Z7372 u104 104),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3540,Z7655,(R Z139 u71 71)⟩,⟨(R u82 Z1018 82),(R Z4608 u56 56),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u101 Z1998 101),Z6044,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2805 u86 86),Z6913,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z488,Z3746,(R (R Z7779 u44 44) u108 108),Z488⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4811 u8 8) u86 86),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2311 101),Z6316,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2950 57),Z7025,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z669 u69 69),(R Z4007 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u94 Z1477 94),(R Z5187 u56 56),(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨(R Z2458 u44 44),(R Z6625 u104 104),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3186,(R (R Z7272 u44 44) u108 108),Z3186,Z3186⟩⟩,⟨⟨Z787,Z4304,Z787,Z787⟩,⟨Z1652,Z5751,Z1652,Z1652⟩,⟨Z2645,Z6778,Z2645,Z2645⟩,⟨Z3309,Z7389,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3577,Z7674,(R Z188 u66 66)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),Z4672,(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,⟨(R u121 Z2109 121),Z6100,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2845,Z6934,Z2845,Z2845⟩⟩,⟨⟨(R u27 Z531 27),Z3789,(R (R (R Z7798 u44 44) u104 104) u108 108),(R u27 Z531 27)⟩,⟨(R u27 Z1365 27),(R Z4856 u8 8),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2350 u38 38),Z6456,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2982 121),(R Z7180 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z699,Z4060,Z699,Z699⟩,⟨(R u94 (R Z1547 u86 86) 94),(R Z5376 u36 36),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R u121 Z2525 121),(R (R Z6650 u44 44) u108 108),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3205,Z7291,Z3205,Z3205⟩⟩,⟨⟨Z812,(R Z4384 u36 36),Z812,Z812⟩,⟨Z1752,(R Z5787 u36 36),Z1752,Z1752⟩,⟨Z2682,(R Z6840 u104 104),Z2682,Z2682⟩,⟨Z3341,(R Z7445 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R (R u7 (R Z322 u5 5) 7) u8 8) u39 39),Z3633,(R Z7744 u104 104),(R (R (R u7 (R Z322 u5 5) 7) u8 8) u39 39)⟩,⟨Z1183,(R Z4734 u8 8),Z1183,Z1183⟩,⟨Z2163,Z6210,Z2163,Z2163⟩,⟨Z2900,Z6980,Z2900,Z2900⟩⟩,⟨⟨(R Z587 u44 44),Z3840,(R Z7817 u104 104),(R Z587 u44 44)⟩,⟨(R u91 Z1390 91),(R (R Z4879 u8 8) u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2388,(R (R Z6544 u44 44) u108 108),Z2388,Z2388⟩,⟨(R Z3077 u44 44),Z7201,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z715,Z4144,Z715,Z715⟩,⟨(R u91 Z1580 91),(R (R Z5472 u36 36) u86 86),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u82 Z2574 82),Z6721,(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨Z3259,(R (R Z7355 u44 44) u108 108),Z3259,Z3259⟩⟩,⟨⟨Z828,Z4468,Z828,Z828⟩,⟨Z1817,(R (R Z5927 u44 44) u108 108),Z1817,Z1817⟩,⟨Z2700,(R Z6860 u104 104),Z2700,Z2700⟩,⟨Z3390,(R Z7466 u104 104),Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3432,(R (R Z7471 u44 44) u108 108),(R u1 Z9 1)⟩,⟨(R (R u82 (R Z931 u81 81) 82) u86 86),(R Z4500 u56 56),(R (R u82 (R Z931 u81 81) 82) u86 86),(R (R u82 (R Z931 u81 81) 82) u86 86)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5956,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u101 Z2734 101),(R (R Z6865 u44 44) u108 108),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z393,Z3642,(R (R Z7750 u44 44) u108 108),Z393⟩,⟨Z1202,(R Z4752 u8 8),Z1202,Z1202⟩,⟨Z2168,Z6223,Z2168,Z2168⟩,⟨(R Z2909 u104 104),Z6997,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z592,Z3860,(R (R Z7822 u44 44) u108 108),Z592⟩,⟨(R u27 Z1396 27),(R Z4888 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2401,Z6564,Z2401,Z2401⟩,⟨(R Z3101 u108 108),Z7232,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u7 Z726 7),Z4164,(R u7 Z726 7),(R u7 Z726 7)⟩,⟨(R u91 Z1591 91),(R (R Z5504 u56 56) u86 86),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2581,Z6726,Z2581,Z2581⟩,⟨Z3265,Z7360,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3475,Z7488,(R u1 Z90 1)⟩,⟨Z989,(R Z4560 u36 36),Z989,Z989⟩,⟨(R u101 Z1901 101),Z6008,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2781,Z6881,Z2781,Z2781⟩⟩,⟨⟨Z459,Z3713,Z7766,Z459⟩,⟨Z1246,(R Z4781 u8 8),Z1246,Z1246⟩,⟨(R u37 Z2278 37),Z6272,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2937 121),(R Z7014 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z634,Z3883,Z7838,Z634⟩,⟨(R u91 Z1428 91),Z5066,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2435,(R Z6605 u104 104),Z2435,Z2435⟩,⟨(R u121 Z3150 121),Z7261,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z772 u71 71),(R Z4256 u86 86),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u94 Z1636 94),(R Z5714 u36 36),(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨Z2621,Z6762,Z2621,Z2621⟩,⟨Z3297,(R (R Z7377 u44 44) u108 108),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3550,(R Z7661 u104 104),(R (R Z166 u8 8) u36 36)⟩,⟨(R u82 Z1027 82),Z4632,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R Z6072 u104 104),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56)⟩,⟨(R (R Z2827 u39 39) u56 56),Z6920,(R (R Z2827 u39 39) u56 56),(R (R Z2827 u39 39) u56 56)⟩⟩,⟨⟨Z498,Z3757,Z7785,Z498⟩,⟨Z1307,(R Z4831 u8 8),Z1307,Z1307⟩,⟨(R u101 Z2322 101),(R (R Z6322 u44 44) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2955 57),Z7030,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z675,(R Z4023 u8 8),Z675,Z675⟩,⟨(R u85 Z1493 85),(R Z5264 u56 56),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2477,(R (R Z6632 u44 44) u108 108),Z2477,Z2477⟩,⟨(R u94 Z3194 94),(R (R Z7277 u44 44) u108 108),(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4332 u36 36) u86 86),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5773 u36 36),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2656,Z6787,Z2656,Z2656⟩,⟨Z3314,Z7396,Z3314,Z3314⟩⟩⟩,⟨⟨⟨Z247,Z3593,Z7682,Z247⟩,⟨Z1148,Z4692,Z1148,Z1148⟩,⟨Z2135,Z6194,Z2135,Z2135⟩,⟨Z2856,Z6942,Z2856,Z2856⟩⟩,⟨⟨(R u91 Z550 91),Z3816,(R Z7803 u104 104),(R u91 Z550 91)⟩,⟨(R u91 Z1378 91),(R (R Z4862 u8 8) u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2367,Z6469,Z2367,Z2367⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7185,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z704,Z4096,Z704,Z704⟩,⟨(R u94 (R Z1552 u86 86) 94),(R Z5399 u56 56),(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨Z2552,Z6688,Z2552,Z2552⟩,⟨Z3232,Z7304,Z3232,Z3232⟩⟩,⟨⟨Z817,(R Z4408 u56 56),Z817,Z817⟩,⟨Z1765,(R Z5839 u56 56),Z1765,Z1765⟩,⟨Z2687,Z6845,Z2687,Z2687⟩,⟨Z3372,Z7450,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3439,Z7475,(R u65 Z25 65)⟩,⟨Z936,Z4520,Z936,Z936⟩,⟨(R (R Z1870 u104 104) u108 108),Z5968,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6869,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),Z3663,Z7754,(R (R Z403 u71 71) u104 104)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4759 u8 8),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2193 u44 44),Z6254,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2916 57),(R Z7001 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z603,Z3864,(R (R Z7826 u44 44) u108 108),Z603⟩,⟨(R u27 Z1400 27),(R (R Z4894 u8 8) u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2407 u39 39),(R Z6572 u104 104),(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨(R u57 Z3106 57),Z7248,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u7 Z733 7),Z4188,(R u7 Z733 7),(R u7 Z733 7)⟩,⟨(R u91 Z1598 91),(R Z5508 u86 86),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u82 Z2585 82),Z6730,(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨Z3271,Z7364,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3508,Z7646,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1008,(R (R Z4576 u36 36) u56 56),Z1008,Z1008⟩,⟨(R u101 Z1938 101),Z6021,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2793,Z6905,Z2793,Z2793⟩⟩,⟨⟨Z475,Z3719,(R Z7772 u104 104),Z475⟩,⟨(R Z1250 u86 86),(R Z4792 u8 8),(R Z1250 u86 86),(R Z1250 u86 86)⟩,⟨(R u37 Z2290 37),Z6283,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2943 121),(R (R Z7018 u44 44) u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z643 u5 5),(R Z3980 u8 8),Z7844,(R Z643 u5 5)⟩,⟨Z1447,(R Z5111 u56 56),Z1447,Z1447⟩,⟨Z2443,(R Z6612 u104 104),Z2443,Z2443⟩,⟨Z3166,(R (R (R Z7265 u44 44) u104 104) u108 108),Z3166,Z3166⟩⟩,⟨⟨(R Z776 u71 71),Z4272,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u94 Z1644 94),Z5735,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2630,(R Z6771 u104 104),Z2630,Z2630⟩,⟨Z3301,(R (R Z7381 u44 44) u108 108),Z3301,Z3301⟩⟩⟩,⟨⟨⟨Z175,Z3566,(R (R Z7667 u44 44) u108 108),Z175⟩,⟨(R u82 Z1031 82),Z4648,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u57 Z2070 57),Z6082,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R Z2832 u39 39),(R (R Z6925 u44 44) u108 108),(R Z2832 u39 39),(R Z2832 u39 39)⟩⟩,⟨⟨(R Z507 u66 66),Z3764,Z7790,(R Z507 u66 66)⟩,⟨(R u94 (R u82 Z1344 82) 94),(R Z4843 u8 8),(R u94 (R u82 Z1344 82) 94),(R u94 (R u82 Z1344 82) 94)⟩,⟨Z2335,Z6333,Z2335,Z2335⟩,⟨(R u121 Z2975 121),Z7034,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z682,(R (R Z4035 u8 8) u56 56),Z682,Z682⟩,⟨(R u94 Z1532 94),Z5296,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z6640 u44 44) u108 108),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3198,Z7281,Z3198,Z3198⟩⟩,⟨⟨Z805,(R (R Z4355 u56 56) u86 86),Z805,Z805⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5778 u36 36),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2675,Z6791,Z2675,Z2675⟩,⟨Z3319,(R (R Z7427 u44 44) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z3614,Z7736,(R (R Z272 u5 5) u38 38)⟩,⟨(R u7 Z1167 7),Z4708,(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨(R Z2141 u44 44),Z6199,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2887,Z6972,Z2887,Z2887⟩⟩,⟨⟨(R u91 Z558 91),Z3823,(R Z7807 u104 104),(R u91 Z558 91)⟩,⟨(R u91 Z1382 91),(R (R Z4866 u8 8) u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2376,Z6536,Z2376,Z2376⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7192,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z708,Z4112,Z708,Z708⟩,⟨(R u27 Z1560 27),(R (R Z5427 u56 56) u86 86),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2563 u18 18),Z6692,(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨Z3240,Z7337,Z3240,Z3240⟩⟩,⟨⟨Z821,(R Z4432 u36 36),Z821,Z821⟩,⟨(R Z1791 u39 39),Z5850,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2691,Z6852,Z2691,Z2691⟩,⟨Z3378,Z7455,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3446,Z7479,(R u1 Z36 1)⟩,⟨(R u27 Z951 27),Z4536,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u101 Z1890 101),(R Z5997 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2758,Z6873,Z2758,Z2758⟩⟩,⟨⟨(R u1 Z411 1),Z3689,Z7758,(R u1 Z411 1)⟩,⟨Z1232,(R Z4765 u8 8),Z1232,Z1232⟩,⟨Z2211,(R Z6261 u104 104),Z2211,Z2211⟩,⟨(R u57 Z2929 57),Z7005,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z613 u108 108),Z3874,(R (R Z7830 u44 44) u108 108),(R Z613 u108 108)⟩,⟨(R u27 Z1404 27),(R Z4901 u8 8),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2420,Z6580,Z2420,Z2420⟩,⟨(R u57 Z3117 57),Z7252,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z747,(R Z4216 u36 36),Z747,Z747⟩,⟨(R Z1627 u30 30),(R Z5550 u36 36),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2594,Z6754,Z2594,Z2594⟩,⟨Z3280,Z7369,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3528,(R Z7652 u104 104),(R u65 Z118 65)⟩,⟨(R Z1013 u18 18),Z4596,(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R Z1957 u104 104),Z6038,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R Z2802 u86 86),(R (R Z6910 u44 44) u108 108),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z483,Z3742,(R (R Z7776 u44 44) u108 108),Z483⟩,⟨Z1254,(R (R Z4806 u8 8) u86 86),Z1254,Z1254⟩,⟨(R u101 Z2304 101),Z6310,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2947 57),Z7022,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z665 u69 69),(R Z3996 u8 8),Z7849,(R Z665 u69 69)⟩,⟨(R (R Z1472 u21 21) u30 30),(R Z5156 u36 36),(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨Z2450,(R Z6619 u104 104),Z2450,Z2450⟩,⟨(R Z3181 u30 30),(R Z7269 u104 104),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z781,Z4292,Z781,Z781⟩,⟨(R u94 Z1648 94),(R Z5748 u56 56),(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2641,Z6775,Z2641,Z2641⟩,⟨Z3305,Z7386,Z3305,Z3305⟩⟩⟩,⟨⟨⟨Z185,Z3572,(R (R Z7671 u44 44) u108 108),Z185⟩,⟨Z1040,(R Z4660 u56 56),Z1040,Z1040⟩,⟨(R u121 Z2100 121),Z6088,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2840,Z6929,Z2840,Z2840⟩⟩,⟨⟨Z512,Z3783,Z7794,Z512⟩,⟨(R u94 (R u82 Z1351 82) 94),(R (R Z4849 u8 8) u36 36),(R u94 (R u82 Z1351 82) 94),(R u94 (R u82 Z1351 82) 94)⟩,⟨Z2342,Z6345,Z2342,Z2342⟩,⟨(R u121 Z2979 121),Z7176,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4048 u8 8),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u94 Z1539 94),Z5370,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u57 Z2503 57),(R (R Z6644 u44 44) u108 108),(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨(R u94 Z3202 94),Z7287,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨Z809,(R Z4368 u86 86),Z809,Z809⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5783 u36 36) u56 56),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2679,Z6824,Z2679,Z2679⟩,⟨Z3327,Z7431,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u86 86),Z3619,(R (R (R Z7741 u44 44) u104 104) u108 108),(R (R Z297 u69 69) u86 86)⟩,⟨(R u85 Z1176 85),Z4724,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2160,(R (R Z6205 u44 44) u108 108),Z2160,Z2160⟩,⟨Z2894,Z6977,Z2894,Z2894⟩⟩,⟨⟨Z576,Z3833,(R Z7812 u104 104),Z576⟩,⟨(R u91 Z1387 91),(R Z4874 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2380,(R (R Z6541 u44 44) u108 108),Z2380,Z2380⟩,⟨Z3074,Z7198,Z3074,Z3074⟩⟩,⟨⟨Z712,Z4128,Z712,Z712⟩,⟨(R u27 Z1570 27),(R Z5462 u86 86),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2570,Z6715,Z2570,Z2570⟩,⟨Z3251,Z7341,Z3251,Z3251⟩⟩,⟨⟨Z825,(R Z4456 u56 56),Z825,Z825⟩,⟨Z1813,(R Z5870 u56 56),Z1813,Z1813⟩,⟨Z2696,(R Z6857 u104 104),Z2696,Z2696⟩,⟨Z3385,(R Z7463 u104 104),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3463,Z7483,(R u1 Z42 1)⟩,⟨(R u91 Z979 91),Z4548,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1895 101),(R (R Z6003 u44 44) u108 108),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6877,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z443 65),Z3694,Z7762,(R u65 Z443 65)⟩,⟨Z1236,(R Z4776 u8 8),Z1236,Z1236⟩,⟨(R Z2220 u108 108),(R (R Z6266 u44 44) u108 108),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2933 121),(R Z7010 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z617 u108 108),Z3879,Z7834,(R Z617 u108 108)⟩,⟨(R u91 Z1424 91),Z4990,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2431,(R (R (R Z6601 u44 44) u104 104) u108 108),Z2431,Z2431⟩,⟨(R u121 Z3138 121),Z7256,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z757,(R Z4240 u56 56),Z757,Z757⟩,⟨Z1631,(R Z5671 u36 36),Z1631,Z1631⟩,⟨Z2604,Z6758,Z2604,Z2604⟩,⟨Z3293,(R Z7373 u104 104),Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z141,Z3542,Z7656,Z141⟩,⟨(R u82 Z1019 82),Z4612,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R (R Z2009 u71 71) u104 104),Z6064,(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨Z2806,Z6914,Z2806,Z2806⟩⟩,⟨⟨Z489,Z3749,(R (R Z7780 u44 44) u108 108),Z489⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4816 u8 8) u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2313 101),(R Z6317 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2951 57),Z7026,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4008 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u94 (R u85 Z1481 85) 94),(R Z5188 u56 56),(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨(R Z2461 u44 44),(R Z6628 u104 104),(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3187,(R (R Z7273 u44 44) u108 108),Z3187,Z3187⟩⟩,⟨⟨Z789,Z4308,Z789,Z789⟩,⟨Z1657,Z5752,Z1657,Z1657⟩,⟨Z2646,Z6781,Z2646,Z2646⟩,⟨Z3310,Z7391,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3578,Z7675,(R Z189 u66 66)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86),Z4676,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86)⟩,⟨Z2112,Z6169,Z2112,Z2112⟩,⟨Z2850,Z6936,Z2850,Z2850⟩⟩,⟨⟨(R u91 Z541 91),Z3792,(R (R (R Z7799 u44 44) u104 104) u108 108),(R u91 Z541 91)⟩,⟨(R u27 Z1366 27),(R Z4857 u8 8),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R Z2351 u38 38),(R (R Z6465 u44 44) u108 108),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z2998,(R (R Z7181 u44 44) u108 108),Z2998,Z2998⟩⟩,⟨⟨(R u94 Z700 94),Z4072,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u94 (R Z1548 u86 86) 94),(R Z5377 u36 36),(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨(R Z2537 u81 81),(R (R Z6652 u44 44) u108 108),(R Z2537 u81 81),(R Z2537 u81 81)⟩,⟨Z3211,Z7297,Z3211,Z3211⟩⟩,⟨⟨Z813,Z4388,Z813,Z813⟩,⟨(R Z1760 u66 66),(R Z5788 u36 36),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2683,(R (R Z6841 u44 44) u108 108),Z2683,Z2683⟩,⟨Z3351,(R (R Z7446 u44 44) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R (R u7 (R Z323 u5 5) 7) u8 8) u39 39),Z3635,(R Z7746 u104 104),(R (R (R u7 (R Z323 u5 5) 7) u8 8) u39 39)⟩,⟨(R u85 Z1187 85),(R (R Z4741 u8 8) u36 36),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R Z2164 u108 108),Z6211,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2903,Z6992,Z2903,Z2903⟩⟩,⟨⟨(R Z588 u44 44),Z3841,(R (R Z7818 u44 44) u108 108),(R Z588 u44 44)⟩,⟨(R u91 Z1391 91),(R Z4882 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2389,Z6548,Z2389,Z2389⟩,⟨Z3089,Z7228,Z3089,Z3089⟩⟩,⟨⟨(R u94 Z716 94),Z4148,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u91 Z1584 91),(R (R Z5477 u56 56) u86 86),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u82 Z2577 82),Z6722,(R u82 Z2577 82),(R u82 Z2577 82)⟩,⟨Z3260,Z7356,Z3260,Z3260⟩⟩,⟨⟨Z829,Z4472,Z829,Z829⟩,⟨Z1847,Z5930,Z1847,Z1847⟩,⟨(R u37 Z2703 37),(R Z6861 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3413,(R Z7467 u104 104),Z3413,Z3413⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39457 ok39457)
