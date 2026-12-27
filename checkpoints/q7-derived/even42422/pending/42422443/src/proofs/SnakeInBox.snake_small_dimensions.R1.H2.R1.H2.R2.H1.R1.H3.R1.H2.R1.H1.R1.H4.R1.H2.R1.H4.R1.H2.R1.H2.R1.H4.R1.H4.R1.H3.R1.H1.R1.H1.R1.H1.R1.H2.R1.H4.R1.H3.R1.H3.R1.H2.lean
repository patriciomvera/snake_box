import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s20225 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9297996769550045495326) (lf 57349) (lf 57349)) (node (lf 1515687) (lf 122052099014664) (lf 1515687) (lf 1515687)) (node (lf 15638241445) (lf 127558247841886) (lf 15638241445) (lf 15638241445)) (lf 3547567)) (node (node (lf 83418980732527781374738436) (lf 837768498280611892) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8523358271) (lf 1153043558988234760) (lf 8523358271) (lf 8523358271)) (lf 1941613) (lf 3178833)) (node (node (lf 1302559) (lf 9150593972437638709312) (lf 1302559) (lf 1302559)) (node (lf 7449747535) (lf 8781343814799604269076) (lf 7449747535) (lf 7449747535)) (lf 8389599349) (lf 8486204919017992585240)) (node (node (lf 2751782921) (lf 1466380) (lf 2751782921) (lf 2751782921)) (node (lf 12839366271999406669852) (lf 120957285662756) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304224719085) (lf 900814493943660572))) (node (node (node (lf 89070240841860) (lf 131952939434024) (lf 89070240841860) (lf 89070240841860)) (node (lf 8120639513) (lf 1153002877057400840) (lf 8120639513) (lf 8120639513)) (lf 128108608413863) (lf 3162395)) (node (node (lf 10671546515) (lf 1008922876307046484) (lf 10671546515) (lf 10671546515)) (node (lf 17114325151) (lf 1044919782924828684) (lf 17114325151) (lf 17114325151)) (lf 1135039063399366828) (lf 3408231)) (node (node (lf 15100797081) (lf 1144046260975550548) (lf 15100797081) (lf 15100797081)) (node (lf 14430150867) (lf 1044916484390387732) (lf 14430150867) (lf 14430150867)) (lf 16443416757) (lf 6862999526919656341528)) (node (node (lf 163834346553390) (lf 135800692539428) (lf 163834346553390) (lf 163834346553390)) (node (lf 1826911) (lf 130854501072956) (lf 1826911) (lf 1826911)) (lf 70927023726687) (lf 9297969746852769595420))) (node (node (node (lf 1368199) (lf 7379535391378320605224) (lf 1368199) (lf 1368199)) (node (lf 1126003273486450842) (lf 891816085010481160) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 13282196222757367775272) (lf 3211569)) (node (node (lf 10404369013426366930962) (lf 1080987067548958766) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 15369576581) (lf 1062958370958917644) (lf 15369576581) (lf 15369576581)) (lf 9372026984762366017742) (lf 3391859)) (node (node (lf 1017911383462019235) (lf 9298276031209849946212) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1761367) (lf 8117459189826991996954) (lf 1761367) (lf 1761367)) (lf 141303956185273) (lf 9371954879332323426328)) (node (node (lf 167130062766120) (lf 1112519963132674118) (lf 167130062766120) (lf 167130062766120)) (node (lf 9371950412022486253726) (lf 8781641079862801956934) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70927023841401) (lf 9371954881531346681884))) (node (node (node (lf 113261375897734) (lf 1080987067146305576) (lf 113261375897734) (lf 113261375897734)) (node (lf 103916399665325) (lf 129749620490248) (lf 103916399665325) (lf 103916399665325)) (lf 132506789159081) (lf 3506491)) (node (node (lf 33537050976269) (lf 1144046258828066868) (lf 33537050976269) (lf 33537050976269)) (node (lf 44535120453641) (lf 999920069864292364) (lf 44535120453641) (lf 44535120453641)) (lf 811091) (lf 3539327)) (node (node (lf 8412526040113757855906) (lf 12013142024) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14832853147) (lf 130852219371546) (lf 14832853147) (lf 14832853147)) (lf 17114816731) (lf 774711505353768988)) (node (node (lf 93091568007182266614972436) (lf 140749501890640) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 15504007331) (lf 1062970465587003472) (lf 15504007331) (lf 15504007331)) (lf 141304358904001) (lf 8412471989217083588638)))) (node (node (node (node (lf 155655) (lf 1080987066475216926) (lf 155655) (lf 155655)) (node (lf 1466519) (lf 140746078388232) (lf 1466519) (lf 1466519)) (node (lf 16443547813) (lf 129757942218856) (lf 16443547813) (lf 16443547813)) (lf 3326217)) (node (node (lf 6641530511650192507012) (lf 1116991675178090548) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228243487) (lf 693635708220506124) (lf 4228243487) (lf 4228243487)) (lf 1639378441399517284) (lf 3342673)) (node (node (lf 1288081174635470870) (lf 1135039060378615872) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 14966972615) (lf 7305757411287486660628) (lf 14966972615) (lf 14966972615)) (lf 8389566565) (lf 6862900447727854010392)) (node (node (lf 3825541129) (lf 98416223453204) (lf 3825541129) (lf 3825541129)) (node (lf 139103053766869) (lf 130852890460196) (lf 139103053766869) (lf 139103053766869)) (lf 141304224522429) (lf 1116987276057837596))) (node (node (node (lf 2483101701) (lf 6862972514117985091624) (lf 2483101701) (lf 2483101701)) (node (lf 16711622837) (lf 84667764260872) (lf 16711622837) (lf 16711622837)) (lf 9076870068535266394278) (lf 3359007)) (node (node (lf 7895918115861830975622) (lf 131956429127776) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8657575997) (lf 11006148620) (lf 8657575997) (lf 8657575997)) (lf 13503584176538449985582) (lf 3309929)) (node (node (lf 1581213) (lf 1080990369439334496) (lf 1581213) (lf 1581213)) (node (lf 14698569875) (lf 127553281785876) (lf 14698569875) (lf 14698569875)) (lf 974951) (lf 7896044216647034552344)) (node (node (lf 129754989961380) (lf 16577429564) (lf 129754989961380) (lf 129754989961380)) (node (lf 105785658228184424664186958) (lf 1044943972181082182) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 115457138711701987074490430) (lf 9297996768450533867548))) (node (node (node (lf 40134926082057) (lf 9150422822457658785832) (lf 40134926082057) (lf 40134926082057)) (node (lf 35738222026781) (lf 1071960072789655560) (lf 35738222026781) (lf 35738222026781)) (lf 128108608659657) (lf 3326257)) (node (node (lf 837756402579759250) (lf 7379535397975390371892) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 125358554284164) (lf 120952453726220) (lf 125358554284164) (lf 125358554284164)) (lf 9372026984762097385646) (lf 3424633)) (node (node (lf 10773348921001831055364) (lf 1144050660901109880) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 122609976533143) (lf 9445624763136495632410) (lf 122609976533143) (lf 122609976533143)) (lf 1121531563521933496) (lf 9150620972045170425880)) (node (node (lf 20401618984) (lf 122052099571763) (lf 20401618984) (lf 20401618984)) (node (lf 70925010329681) (lf 8707908146763358076998) (lf 70925010329681) (lf 70925010329681)) (lf 70927023808577) (lf 9150620974244193681436))) (node (node (node (lf 10403094675) (lf 8486529186987256873000) (lf 10403094675) (lf 10403094675)) (node (lf 139101174472877) (lf 14898937864) (lf 139101174472877) (lf 139101174472877)) (lf 9150666052578913616040) (lf 3350935)) (node (node (lf 10478164998020038606868) (lf 8486511182484352008250) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 15570903238) (lf 1153042459476590604) (lf 15570903238) (lf 15570903238)) (lf 2007267) (lf 1116985074618228776)) (node (node (lf 8412526040113757855876) (lf 127555362160648) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14698569883) (lf 8560289133987883630618) (lf 14698569883) (lf 14698569883)) (lf 2072701) (lf 7084306414808068325404)) (node (node (lf 101716973625493) (lf 15839158380) (lf 101716973625493) (lf 101716973625493)) (node (lf 59930430971941) (lf 1062971565098647632) (lf 59930430971941) (lf 59930430971941)) (lf 141303956250849) (lf 9297915704756752678942)))) (node (node (node (node (lf 548899) (lf 9298194927933650157598) (lf 548899) (lf 548899)) (node (lf 9076653869361316282518) (lf 891794094777597960) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 57731273252903) (lf 140753327095916) (lf 57731273252903) (lf 57731273252903)) (lf 3260685)) (node (node (lf 7822230220957683957892) (lf 1135009372222488634) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953575599) (lf 990873288056143884) (lf 12953575599) (lf 12953575599)) (lf 139104127639725) (lf 3277149)) (node (node (lf 1302679) (lf 9372081002112122585152) (lf 1302679) (lf 1302679)) (node (lf 1827023) (lf 8191246162823429537812) (lf 1827023) (lf 1827023)) (lf 16980582645) (lf 6862945483724127797272)) (node (node (lf 101166412513444) (lf 1071955127537877012) (lf 101166412513444) (lf 101166412513444)) (node (lf 123709890928797) (lf 8191246184813662093372) (lf 123709890928797) (lf 123709890928797)) (lf 9445872513900345131228) (lf 8486285986010308657180))) (node (node (node (lf 11074183301) (lf 9297942731852075089960) (lf 11074183301) (lf 11074183301)) (node (lf 16711622809) (lf 846766893925957640) (lf 16711622809) (lf 16711622809)) (lf 66527500755045) (lf 3227941)) (node (node (lf 10268893333) (lf 136355549380728) (lf 10268893333) (lf 10268893333)) (node (lf 17248559295) (lf 1071946878649925644) (lf 17248559295) (lf 17248559295)) (lf 140203907735783) (lf 3309933)) (node (node (lf 1843393) (lf 1144046261780856928) (lf 1843393) (lf 1843393)) (node (lf 1531287651155091476) (lf 90170288537626) (lf 1531287651155091476) (lf 1531287651155091476)) (lf 2023655) (lf 9150422813661565763608)) (node (node (lf 1433647) (lf 1071960077420576828) (lf 1433647) (lf 1433647)) (node (lf 123710025195735) (lf 122059079008326) (lf 123710025195735) (lf 123710025195735)) (lf 140204578824415) (lf 9298023790048298139676))) (node (node (node (lf 9740205152083657170950) (lf 1080969474959999016) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 68723570860061) (lf 999907975236206600) (lf 68723570860061) (lf 68723570860061)) (lf 136904835915977) (lf 3506485)) (node (node (lf 981886983952621714) (lf 1080966177230372916) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 98531217785703672605851654) (lf 130849266335756) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 141303419363561) (lf 3187075)) (node (node (lf 99517413499043) (lf 98417297514532) (lf 99517413499043) (lf 99517413499043)) (node (lf 1108007568553853078) (lf 1044919782925271066) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8389615707) (lf 6198817663272125448220)) (node (node (lf 1482931) (lf 127555362160720) (lf 1482931) (lf 1482931)) (node (lf 17248821471) (lf 14764703824) (lf 17248821471) (lf 17248821471)) (lf 70926889394241) (lf 1144046257217454108))) (node (node (node (lf 7748434236364146507923) (lf 9150620980841263448104) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9298023808194401697964) (lf 17180917768) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 909419) (lf 3506497)) (node (node (lf 103914386186389) (lf 9150611983537613340730) (lf 103914386186389) (lf 103914386186389)) (node (lf 1486246157188972610) (lf 1062977062656868364) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 2056419) (lf 136350985551939)) (node (node (lf 11745435815) (lf 130853897093128) (lf 11745435815) (lf 11745435815)) (node (lf 68725987057755) (lf 8191246171619522560036) (lf 68725987057755) (lf 68725987057755)) (lf 68727329366109) (lf 8486258964412544385052)) (node (node (lf 6936804533563976614036) (lf 1071984262045827123) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 128108474425509) (lf 1153049056546455632) (lf 128108474425509) (lf 128108474425509)) (lf 9482770506747171569856) (lf 8264952079822667284510)))) (node (node (node (node (lf 1335429) (lf 837764099965665320) (lf 1335429) (lf 1335429)) (node (lf 8120639541) (lf 999880487445102600) (lf 8120639541) (lf 8120639541)) (node (lf 108203214782563297027211302) (lf 9445777922907221852254) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3375385)) (node (node (lf 2080563219) (lf 1116998272247857216) (lf 2080563219) (lf 2080563219)) (node (lf 12819325087) (lf 84667764260876) (lf 12819325087) (lf 12819325087)) (lf 1135039063399416036) (lf 3318163)) (node (node (lf 14966841503) (lf 9371954905720602493000) (lf 14966841503) (lf 14966841503)) (node (lf 184723389923400) (lf 9445624759837960749076) (lf 184723389923400) (lf 184723389923400)) (lf 16980549861) (lf 9150341748868272947224)) (node (node (lf 127555698237604) (lf 12013748250) (lf 127555698237604) (lf 127555698237604)) (node (lf 9298167940976811344028) (lf 120958896275516) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 9335178535360133824700) (lf 7896017197248293535772))) (node (node (node (lf 1543577607) (lf 8486313014205142695976) (lf 1543577607) (lf 1543577607)) (node (lf 138001394393243) (lf 990882084149297160) (lf 138001394393243) (lf 138001394393243)) (lf 57731273269289) (lf 3195179)) (node (node (lf 32437673631771) (lf 1144052855360962684) (lf 32437673631771) (lf 32437673631771)) (node (lf 1153027620231151800) (lf 108857020432396) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 131407411994799) (lf 3285391)) (node (node (lf 319523) (lf 1080990369707769956) (lf 319523) (lf 319523)) (node (lf 16443482325) (lf 8117414153830718210074) (lf 16443482325) (lf 16443482325)) (lf 13872528070710259515448) (lf 9371810764144247308312)) (node (node (lf 16040452263) (lf 16577511494) (lf 16040452263) (lf 16040452263)) (node (lf 8265145767599913156766) (lf 140750776959046) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9445881521099733975230) (lf 8486511165991677591580))) (node (node (node (lf 17985404941) (lf 1080973873006575656) (lf 17985404941) (lf 17985404941)) (node (lf 68723570810909) (lf 655368) (lf 68723570810909) (lf 68723570810909)) (lf 132506789388457) (lf 3506487)) (node (node (lf 51129237069845) (lf 1080987067951611956) (lf 51129237069845) (lf 51129237069845)) (node (lf 1035941177416278150) (lf 15570108428) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 140753663541480) (lf 3416479)) (node (node (lf 125905692598437) (lf 98416625664008) (lf 125905692598437) (lf 125905692598437)) (node (lf 6376087579) (lf 120956614574106) (lf 6376087579) (lf 6376087579)) (lf 16980599019) (lf 8412426952121298173980)) (node (node (lf 1482805) (lf 135805524607056) (lf 1482805) (lf 1482805)) (node (lf 15504023779) (lf 15972810832) (lf 15504023779) (lf 15504023779)) (lf 141304359002353) (lf 774711505487986718))) (node (node (node (lf 46731190542357) (lf 9298275998224501112872) (lf 46731190542357) (lf 46731190542357)) (node (lf 9298023808193998979228) (lf 1071977664975962120) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 16846266603) (lf 3227975)) (node (node (lf 14832345237) (lf 8265042170506912530496) (lf 14832345237) (lf 14832345237)) (node (lf 15705260238) (lf 6936669407425293664276) (lf 15705260238) (lf 15705260238)) (lf 1859763) (lf 6862891440528599253016)) (node (node (lf 11745419399) (lf 103366105989132) (lf 11745419399) (lf 11745419399)) (node (lf 53332555767837) (lf 999889283538616356) (lf 53332555767837) (lf 53332555767837)) (lf 141304224768237) (lf 9371702679952213475356)) (node (node (lf 9002857884217955877012) (lf 108856348868616) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134706081112293) (lf 127558113624156) (lf 134706081112293) (lf 134706081112293)) (lf 3187075) (lf 9297969747952281223198))))) (node (node (node (node (node (lf 155653) (lf 1080973872335487006) (lf 155653) (lf 155653)) (node (lf 1515671) (lf 127550328242184) (lf 1515671) (lf 1515671)) (node (lf 16443613413) (lf 129757271130206) (lf 16443613413) (lf 16443613413)) (lf 3383707)) (node (node (lf 83418980840616371454885892) (lf 864790096044884020) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4228341807) (lf 1062977062656868360) (lf 4228341807) (lf 4228341807)) (lf 1639378441399517284) (lf 3211601)) (node (node (lf 1288063580369010710) (lf 9298167925027583557696) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 6375989319) (lf 90169885884436) (lf 6375989319) (lf 6375989319)) (lf 8121131109) (lf 9150287705672744402968)) (node (node (lf 2751766537) (lf 2023436) (lf 2751766537) (lf 2751766537)) (node (lf 12839492374438441861148) (lf 122056797306916) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304224719069) (lf 954857689472204828))) (node (node (node (lf 1089541) (lf 1135001675372658728) (lf 1089541) (lf 1089541)) (node (lf 12953526453) (lf 738675003700232200) (lf 12953526453) (lf 12953526453)) (lf 131407143526599) (lf 3195163)) (node (node (lf 14429642899) (lf 1117009267364134996) (lf 14429642899) (lf 14429642899)) (node (lf 1581121) (lf 1071941381091704844) (lf 1581121) (lf 1581121)) (lf 1957999) (lf 3457383)) (node (node (lf 1581215) (lf 1080987070233313366) (lf 1581215) (lf 1581215)) (node (lf 14698586323) (lf 1062930883168305172) (lf 14698586323) (lf 14698586323)) (lf 9298276040562678857908) (lf 7896017195049270280216)) (node (node (lf 163834346553378) (lf 12013830180) (lf 163834346553378) (lf 163834346553378)) (node (lf 53332690001951) (lf 140750105870396) (lf 53332690001951) (lf 53332690001951)) (lf 70927023595583) (lf 7084387479601361141788))) (node (node (node (lf 1630343) (lf 8264979106917989695528) (lf 1630343) (lf 1630343)) (node (lf 1126004372998078618) (lf 12616957960) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 13282196222757233557544) (lf 3244337)) (node (node (lf 10404369013426501148690) (lf 8486529190285791756334) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 15302557896) (lf 1071965570347876364) (lf 15302557896) (lf 15302557896)) (lf 9372026984762366017710) (lf 3252619)) (node (node (lf 1351717) (lf 1117024664419237990) (lf 1351717) (lf 1351717)) (node (lf 12618104422856248672278) (lf 8191246166121964421146) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1153058410315284712) (lf 8486529178191163850776)) (node (node (lf 20401471528) (lf 1466448) (lf 20401471528) (lf 20401471528)) (node (lf 1843297) (lf 9445723866517553774662) (lf 1843297) (lf 1843297)) (lf 70927023841377) (lf 8486529180390187106332))) (node (node (node (lf 1204243) (lf 9150593959243499175976) (lf 1204243) (lf 1204243)) (node (lf 139100906021037) (lf 130849266335752) (lf 139100906021037) (lf 139100906021037)) (lf 136904835670185) (lf 3522875)) (node (node (lf 51129237020685) (lf 8265006138411358617658) (lf 51129237020685) (lf 51129237020685)) (node (lf 57729259986953) (lf 1044956066809085964) (lf 57729259986953) (lf 57729259986953)) (lf 111830139851395718072385586) (lf 3277185)) (node (node (lf 8412490009117514285188) (lf 16576544776) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14967070931) (lf 8191345245313766752282) (lf 14967070931) (lf 14967070931)) (lf 17114816699) (lf 6420223628153316507676)) (node (node (lf 103916265447589) (lf 14765416540) (lf 103916265447589) (lf 103916265447589)) (node (lf 1053968771944571042) (lf 1071977664975962192) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 141304224751857) (lf 8486258965512056012830)))) (node (node (node (node (lf 286727) (lf 8486529181489698734110) (lf 286727) (lf 286727)) (node (lf 1564839) (lf 693635708220506120) (lf 1564839) (lf 1564839)) (node (lf 9003074085041039229092) (lf 130857453863016) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3178765)) (node (node (lf 7822122132367603810436) (lf 1135006073687605300) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8523341871) (lf 846758097832804364) (lf 8523341871) (lf 8523341871)) (lf 200119438647396) (lf 3391829)) (node (node (lf 10671579287) (lf 1144046259633373248) (lf 10671579287) (lf 10671579287)) (node (lf 16040714439) (lf 103364025614356) (lf 16040714439) (lf 16040714439)) (lf 8389566517) (lf 8412426949922274918424)) (node (node (lf 7046766601) (lf 135799618797588) (lf 7046766601) (lf 7046766601)) (node (lf 121510733455517) (lf 140748495257636) (lf 121510733455517) (lf 121510733455517)) (lf 139104664527069) (lf 1135001674567352348))) (node (node (node (lf 1409392645) (lf 7084333443002902364200) (lf 1409392645) (lf 1409392645)) (node (lf 12953526441) (lf 10334978056) (lf 12953526441) (lf 12953526441)) (lf 9076843046387410583718) (lf 3440927)) (node (node (lf 1253401) (lf 1117015864433901664) (lf 1253401) (lf 1253401)) (node (lf 8657575993) (lf 990882084149297164) (lf 8657575993) (lf 8657575993)) (lf 13503584176538181550126) (lf 3178861)) (node (node (lf 1843357) (lf 9150621011627589025888) (lf 1843357) (lf 1843357)) (node (lf 981902380739747986) (lf 129752305074196) (lf 981902380739747986) (lf 981902380739747986)) (lf 974935) (lf 8264979098121896673304)) (node (node (lf 15839109284) (lf 990895284127760444) (lf 15839109284) (lf 15839109284)) (node (lf 105784551419033653416149022) (lf 1062958370958999622) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304358985967) (lf 7379562406379015110684))) (node (node (node (lf 9740061028098481635332) (lf 9297996775047603634216) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 68723839311931) (lf 108857020432392) (lf 68723839311931) (lf 68723839311931)) (lf 128108608659625) (lf 3375413)) (node (node (lf 981871590655615122) (lf 8264979113515059462196) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 15302557828) (lf 122052099571724) (lf 15302557828) (lf 15302557828)) (lf 9372022478413690945710) (lf 3449251)) (node (node (lf 10773348927598900822020) (lf 1144052859924365436) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1108007568553951430) (lf 10335420442) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1153058410315186360) (lf 9298194924635115274264)) (node (node (lf 1466419) (lf 122057803939920) (lf 1466419) (lf 1466419)) (node (lf 70925010313297) (lf 9445777909713082318918) (lf 70925010313297) (lf 70925010313297)) (lf 70927023611969) (lf 9298194926834138529820))) (node (node (node (lf 14161191059) (lf 1080989266169593896) (lf 14161191059) (lf 14161191059)) (node (lf 139101174472861) (lf 15570108424) (lf 139101174472861) (lf 139101174472861)) (lf 1925227) (lf 3375425)) (node (node (lf 10537361557) (lf 1080987068354265146) (lf 10537361557) (lf 10537361557)) (node (lf 745551) (lf 1044957166320730124) (lf 745551) (lf 745551)) (lf 2007251) (lf 1134999473396146216)) (node (node (lf 3154452519) (lf 135805256138760) (lf 3154452519) (lf 3154452519)) (node (lf 16846119067) (lf 103365099356196) (lf 16846119067) (lf 16846119067)) (lf 70926889492573) (lf 7822176177757792567324)) (node (node (lf 103915996881045) (lf 17181335680) (lf 103915996881045) (lf 103915996881045)) (node (lf 13134604255219359170596) (lf 1071978764487606352) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 141303956250817) (lf 1008900885134966814)))) (node (node (node (node (lf 9518817198302440767492) (lf 1144046257351671838) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1515577) (lf 81369229328392) (lf 1515577) (lf 1515577)) (node (lf 108203214782563847118798886) (lf 140753461313646) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3293453)) (node (node (lf 7822230220957885309060) (lf 900825490133680192) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953575583) (lf 1062930883167813644) (lf 12953575583) (lf 12953575583)) (lf 139104396091621) (lf 3293533)) (node (node (lf 1564831) (lf 1080981571735568456) (lf 1564831) (lf 1564831)) (node (lf 1958095) (lf 8560181044298291658772) (lf 1958095) (lf 1958095)) (lf 16712114405) (lf 8264898033328603856920)) (node (node (lf 1044936279962468516) (lf 846775146571595802) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 139103053717661) (lf 8560181066288524214332) (lf 139103053717661) (lf 139103053717661)) (lf 9445872513900345131196) (lf 1080959578549895196))) (node (node (node (lf 1220741) (lf 9371729708147047514152) (lf 1220741) (lf 1220741)) (node (lf 1531963) (lf 891802890870751240) (lf 1531963) (lf 1531963)) (lf 57731273498665) (lf 3309861)) (node (node (lf 12416393365) (lf 139654084264062) (lf 12416393365) (lf 12416393365)) (node (lf 12953559225) (lf 12616957964) (lf 12953559225) (lf 12953559225)) (lf 132507192058031) (lf 3342701)) (node (node (lf 1008911880251736216) (lf 9298276029010826690656) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 14832804051) (lf 8191093043734633545754) (lf 14832804051) (lf 14832804051)) (lf 2023639) (lf 9297996766251510611992)) (node (node (lf 385063) (lf 108863664291910) (lf 385063) (lf 385063)) (node (lf 140202833862871) (lf 127556637229126) (lf 140202833862871) (lf 140202833862871)) (lf 140203773386943) (lf 8265042150715703230492))) (node (node (node (lf 9740205152083657170948) (lf 9150449844055423057960) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 35738221977629) (lf 1062958370958917640) (lf 35738221977629) (lf 35738221977629)) (lf 128108608430249) (lf 3359031)) (node (node (lf 1286173) (lf 9150422829054728552500) (lf 1286173) (lf 1286173)) (node (lf 127008023060679) (lf 140746078945292) (lf 127008023060679) (lf 127008023060679)) (lf 141303419347177) (lf 3219847)) (node (node (lf 125905692565667) (lf 12012584968) (lf 125905692565667) (lf 125905692565667)) (node (lf 1794139) (lf 1062934181703188506) (lf 1794139) (lf 1794139)) (lf 8389615675) (lf 774706007795548188)) (node (node (lf 1532083) (lf 129749620490291) (lf 1532083) (lf 1532083)) (node (lf 17248821469) (lf 14898937936) (lf 17248821469) (lf 17248821469)) (lf 70926620958785) (lf 9298275991627431346204))) (node (node (node (lf 1220629) (lf 1117024660258488360) (lf 1220629) (lf 1220629)) (node (lf 9298023808194401697948) (lf 999920069864292360) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1007723) (lf 3522881)) (node (node (lf 121506572230805) (lf 9150620990736868098106) (lf 121506572230805) (lf 121506572230805)) (node (lf 1794255) (lf 1153049056546455564) (lf 1794255) (lf 1794255)) (lf 2056403) (lf 131956428505155)) (node (node (lf 15503532199) (lf 135805658841096) (lf 15503532199) (lf 15503532199)) (node (lf 53332555816989) (lf 8781541981979301953572) (lf 53332555816989) (lf 53332555816989)) (lf 68726792364093) (lf 1080956280014962716)) (node (node (lf 9002857885867424759972) (lf 84664140267528) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15906676963) (lf 1071986461069115472) (lf 15906676963) (lf 15906676963)) (lf 9482770506746634698944) (lf 8412526032412612132894)))) (node (node (node (node (lf 1204359) (lf 864785697729937448) (lf 1204359) (lf 1204359)) (node (lf 4362543145) (lf 1044916484389896200) (lf 4362543145) (lf 4362543145)) (node (lf 131407277777123) (lf 8781713150650979549278) (lf 131407277777123) (lf 131407277777123)) (lf 3408153)) (node (node (lf 5838725143) (lf 1135012670757371968) (lf 5838725143) (lf 5838725143)) (node (lf 17114325179) (lf 10334978060) (lf 17114325179) (lf 17114325179)) (lf 1080994218402152620) (lf 3514795)) (node (node (lf 1302685) (lf 1080990367828721736) (lf 1302685) (lf 1302685)) (node (lf 184724396580942) (lf 9932767252) (lf 184724396580942) (lf 184724396580942)) (lf 16980549845) (lf 1008900884732313624)) (node (node (lf 7181131823) (lf 16577151002) (lf 7181131823) (lf 7181131823)) (node (lf 1135030266232520860) (lf 122058407919676) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 9445872510601273245884) (lf 8486313007608072929308))) (node (node (node (lf 2617319431) (lf 9150395800859894513704) (lf 2617319431) (lf 2617319431)) (node (lf 855787295844221082) (lf 999889283538255880) (lf 855787295844221082) (lf 855787295844221082)) (lf 66527500738601) (lf 3309867)) (node (node (lf 50031738724379) (lf 8486313017503677579310) (lf 50031738724379) (lf 50031738724379)) (node (lf 581699) (lf 13288128524) (lf 581699) (lf 581699)) (lf 140203773485231) (lf 3309935)) (node (node (lf 811043) (lf 9150621013826612281444) (lf 811043) (lf 811043)) (node (lf 14832803989) (lf 8560136011600552755226) (lf 14832803989) (lf 14832803989)) (lf 13872496543863466164280) (lf 8412724187497681911832)) (node (node (lf 16040583343) (lf 1112511167039520838) (lf 16040583343) (lf 16040583343)) (node (lf 9371954918371161194654) (lf 8191345269503022563398) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 9445881518900173848766) (lf 1080987066340999196))) (node (node (node (lf 147336437276676) (lf 8265096200508301541416) (lf 147336437276676) (lf 147336437276676)) (node (lf 11658900736126696718364) (lf 120952453726216) (lf 11658900736126696718364) (lf 11658900736126696718364)) (lf 136904835899561) (lf 3522871)) (node (node (lf 33537051025421) (lf 9298167918430513791028) (lf 33537051025421) (lf 33537051025421)) (node (lf 1035945575865442438) (lf 15838576652) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 140753663525096) (lf 3539325)) (node (node (lf 125905424130181) (lf 98417296834568) (lf 125905424130181) (lf 125905424130181)) (node (lf 14967087323) (lf 122056126218266) (lf 14967087323) (lf 14967087323)) (lf 16980599003) (lf 8486213928416270598172)) (node (node (lf 33538661720085) (lf 130849266335795) (lf 33538661720085) (lf 33538661720085)) (node (lf 15772459235) (lf 17180917840) (lf 15772459235) (lf 15772459235)) (lf 141304359002337) (lf 6641584558137745408030))) (node (node (node (lf 46732801155093) (lf 9372062974519473537064) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362592315) (lf 1153042459476590600) (lf 4362592315) (lf 4362592315)) (lf 16040943843) (lf 3162443)) (node (node (lf 14832607389) (lf 9298059838636526469184) (lf 14832607389) (lf 14832607389)) (node (lf 1695823) (lf 693635711844433940) (lf 1695823) (lf 1695823)) (lf 1728691) (lf 7084252369413516525592)) (node (node (lf 15503581351) (lf 108863664209932) (lf 15503581351) (lf 15503581351)) (node (lf 68725987057693) (lf 1062939679261327396) (lf 68725987057693) (lf 68725987057693)) (lf 141304224768221) (lf 810742501396086812)) (node (node (lf 93696104730989123072213014) (lf 5368807432) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15906709733) (lf 129757136912476) (lf 15906709733) (lf 15906709733)) (lf 3227907) (lf 8412553054010376405022))))) (node (node (node (node (node (lf 286725) (lf 8412724190796216795166) (lf 286725) (lf 286725)) (node (lf 1564851) (lf 129749619933192) (lf 1564851) (lf 1564851)) (node (lf 134706081079461) (lf 130856782774366) (lf 134706081079461) (lf 134706081079461)) (lf 3211529)) (node (node (lf 117110136283283) (lf 1008905284121002036) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228341791) (lf 1071984262045827080) (lf 4228341791) (lf 4228341791)) (lf 200118431989860) (lf 3244369)) (node (node (lf 10551960982613777399830) (lf 9371954901322555981888) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 7449731143) (lf 8117306064141126238228) (lf 7449731143) (lf 7449731143)) (lf 8121131093) (lf 9297861658262689251352)) (node (node (lf 7046766629) (lf 127555362160652) (lf 7046766629) (lf 7046766629)) (node (lf 12839492372788973043740) (lf 127554355527716) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304224653533) (lf 1008900885000749084))) (node (node (node (lf 872488965) (lf 1144008874627416104) (lf 872488965) (lf 872488965)) (node (lf 12416622761) (lf 846761396367736840) (lf 12416622761) (lf 12416622761)) (lf 127008828350631) (lf 3277083)) (node (node (lf 14429708439) (lf 1135023665873649748) (lf 14429708439) (lf 14429708439)) (node (lf 4362592317) (lf 1153006175592333324) (lf 4362592317) (lf 4362592317)) (lf 13503584176538450182222) (lf 3539303)) (node (node (lf 1843359) (lf 1080989269927690336) (lf 1843359) (lf 1843359)) (node (lf 14698602707) (lf 1071938082557263892) (lf 14698602707) (lf 14698602707)) (lf 991351) (lf 8412526029114077249560)) (node (node (lf 130304812884133) (lf 1071955128611618852) (lf 130304812884133) (lf 130304812884133)) (node (lf 69825498701855) (lf 13288210502) (lf 69825498701855) (lf 69825498701855)) (lf 115457138711704186634747966) (lf 8486340029205837201436))) (node (node (node (lf 13355901063) (lf 8412553059507934543912) (lf 13355901063) (lf 13355901063)) (node (lf 1548349) (lf 990895278289027080) (lf 1548349) (lf 1548349)) (lf 132506789404901) (lf 3260721)) (node (node (lf 120409073885339) (lf 9150620984139798331438) (lf 120409073885339) (lf 120409073885339)) (node (lf 14228717700) (lf 1153030364848504844) (lf 14228717700) (lf 14228717700)) (lf 8855513644349823500462) (lf 3375481)) (node (node (lf 55528894308389) (lf 9298276032309361573990) (lf 55528894308389) (lf 55528894308389)) (node (lf 122609976631495) (lf 8707755000186771390490) (lf 122609976631495) (lf 122609976631495)) (lf 9445854497302812360888) (lf 9150611964845915668504)) (node (node (lf 20401618990) (lf 2023504) (lf 20401618990) (lf 20401618990)) (node (lf 53332690051153) (lf 8560289158177139441734) (lf 53332690051153) (lf 53332690051153)) (lf 70927023841345) (lf 1080989265364287516))) (node (node (node (lf 1812111379) (lf 9298167911833444024360) (lf 1812111379) (lf 1812111379)) (node (lf 106115557138605) (lf 140746078945288) (lf 106115557138605) (lf 106115557138605)) (lf 9150666052579048063144) (lf 3277117)) (node (node (lf 51131384569877) (lf 1080969476167958586) (lf 51131384569877) (lf 51131384569877)) (node (lf 57729796874249) (lf 1062970465587003404) (lf 57729796874249) (lf 57729796874249)) (lf 2023669) (lf 131951864864796)) (node (node (lf 8412526037914533249156) (lf 1466376) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16846151899) (lf 8560280126788628873242) (lf 16846151899) (lf 16846151899)) (lf 16846250171) (lf 6641584557038233780252)) (node (node (lf 103916265447573) (lf 14899634270) (lf 103916265447573) (lf 103916265447573)) (node (lf 1876069) (lf 1153042459476590672) (lf 1876069) (lf 1876069)) (lf 141304224751809) (lf 1080956280149180446)))) (node (node (node (node (lf 548871) (lf 9150611968144450551838) (lf 548871) (lf 548871)) (node (lf 1564823) (lf 738671705165299720) (lf 1564823) (lf 1564823)) (node (lf 1892455) (lf 140753058660456) (lf 1892455) (lf 1892455)) (lf 3195149)) (node (node (lf 7822230220957885309074) (lf 1144013272942362676) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8523341855) (lf 81369229328396) (lf 8523341855) (lf 8523341855)) (lf 139104396091627) (lf 3539287)) (node (node (lf 1302683) (lf 9298276011418640646208) (lf 1302683) (lf 1302683)) (node (lf 1695943) (lf 8117414150532183326740) (lf 1695943) (lf 1695943)) (lf 7852564533) (lf 9297870665461944008728)) (node (node (lf 128104447402149) (lf 12013699092) (lf 128104447402149) (lf 128104447402149)) (node (lf 139103053766813) (lf 8707854084876131860516) (lf 139103053766813) (lf 139103053766813)) (lf 139104664527037) (lf 1144008873822109724))) (node (node (node (lf 2483134469) (lf 8264925063722461151272) (lf 2483134469) (lf 2483134469)) (node (lf 16711688377) (lf 990876586591076360) (lf 16711688377) (lf 16711688377)) (lf 9076870068535266164902) (lf 3490079)) (node (node (lf 1261038683667218452) (lf 1135030262943416416) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 11806492703664705601592) (lf 999889283538255884) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 140203907735787) (lf 3195245)) (node (node (lf 1581209) (lf 1117024664016584800) (lf 1581209) (lf 1581209)) (node (lf 1744981) (lf 8781641052375011262484) (lf 1744981) (lf 1744981)) (lf 2040055) (lf 8412553050711841521688)) (node (node (lf 15839232173) (lf 1112510066856788028) (lf 15839232173) (lf 15839232173)) (node (lf 105785658228184424664121374) (lf 1153030364848586822) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304358887647) (lf 8265006121918684200988))) (node (node (node (lf 9740205143286557491204) (lf 9371783751342576058408) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 33539064504349) (lf 13288128520) (lf 33539064504349) (lf 33539064504349)) (lf 136905372803303) (lf 3391797)) (node (node (lf 981886983952629915) (lf 8412553066105004310580) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1630279) (lf 127550328799244) (lf 1630279) (lf 1630279)) (lf 132507192107241) (lf 3506553)) (node (node (lf 95119098552483) (lf 9372081032898448162936) (lf 95119098552483) (lf 95119098552483)) (node (lf 1108007568553951382) (lf 990876586591518746) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2056315) (lf 1144046256949018648)) (node (node (lf 434227) (lf 122053777408080) (lf 434227) (lf 434227)) (node (lf 141302345490653) (lf 8781713137456840015942) (lf 141302345490653) (lf 141302345490653)) (lf 70926889590881) (lf 1117024659453181980))) (node (node (node (lf 10403111059) (lf 9298185926231953539112) (lf 10403111059) (lf 10403111059)) (node (lf 103915996946589) (lf 15838576648) (lf 103915996946589) (lf 103915996946589)) (lf 7449976939) (lf 3408193)) (node (node (lf 12684861595) (lf 9298167921729048674362) (lf 12684861595) (lf 12684861595)) (node (lf 876623) (lf 1062971565098647564) (lf 876623) (lf 876623)) (lf 2007219) (lf 105564659540032)) (node (node (lf 6912548903) (lf 129754385448968) (lf 6912548903) (lf 6912548903)) (node (lf 9224371956933029675162) (lf 891802891542118436) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 70926889492541) (lf 8264898035527627112476)) (node (node (lf 134702859460773) (lf 999920069864292403) (lf 134702859460773) (lf 134702859460773)) (node (lf 130307766132963) (lf 1153043558988234832) (lf 130307766132963) (lf 130307766132963)) (lf 141303419248833) (lf 1144008873956327454)))) (node (node (node (node (lf 1106053) (lf 783720904437121064) (lf 1106053) (lf 1106053)) (node (lf 4362543157) (lf 9932275720) (lf 4362543157) (lf 4362543157)) (node (lf 108203214755541699262988326) (lf 8560289170271767347292) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3326221)) (node (node (lf 2080579607) (lf 954868685662224448) (lf 2080579607) (lf 2080579607)) (node (lf 17114341567) (lf 1071938082556772364) (lf 17114341567) (lf 17114341567)) (lf 132507057823917) (lf 3342685)) (node (node (lf 1826975) (lf 1080987069293789256) (lf 1826975) (lf 1826975)) (node (lf 1513262256791076936) (lf 8707754996888236507156) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16712114389) (lf 8486258962213521129496)) (node (node (lf 127554691580068) (lf 846761400327438362) (lf 127554691580068) (lf 127554691580068)) (node (lf 1135030266232520916) (lf 8781541995173441486908) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 9445872513900345000124) (lf 6862999529118679597084))) (node (node (node (lf 1351813) (lf 6862999535715749363752) (lf 1351813) (lf 1351813)) (node (lf 4094124059) (lf 90165322481672) (lf 4094124059) (lf 4094124059)) (lf 66527500755017) (lf 3326245)) (node (node (lf 101165338640532) (lf 1135043457082949752) (lf 101165338640532) (lf 101165338640532)) (node (lf 17248559293) (lf 990895278289027084) (lf 17248559293) (lf 17248559293)) (lf 140203907735759) (lf 3211631)) (node (node (lf 1335331) (lf 9372063005305799114848) (lf 1335331) (lf 1335331)) (node (lf 121510330785941) (lf 8707601877799440515098) (lf 121510330785941) (lf 121510330785941)) (lf 2039929) (lf 8265006119719660945432)) (node (node (lf 516143) (lf 135802974240838) (lf 516143) (lf 516143)) (node (lf 140202699612375) (lf 129755660517446) (lf 140202699612375) (lf 140202699612375)) (lf 9445881521099734106334) (lf 9298059818845317169180))) (node (node (node (lf 147336437276676) (lf 9298023796645367906344) (lf 147336437276676) (lf 147336437276676)) (node (lf 68723839311925) (lf 1071965570347876360) (lf 68723839311925) (lf 68723839311925)) (lf 136905372803301) (lf 3424567)) (node (node (lf 15944730714125) (lf 9297996781644673400884) (lf 15944730714125) (lf 15944730714125)) (node (lf 1035945575865450695) (lf 14764703756) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 132507124990184) (lf 3375485)) (node (node (lf 99517413531813) (lf 98416222961672) (lf 99517413531813) (lf 99517413531813)) (node (lf 6376104027) (lf 1071941381092147226) (lf 6376104027) (lf 6376104027)) (lf 8523833403) (lf 6641539521041959993372)) (node (node (lf 1466531) (lf 129754385449040) (lf 1466531) (lf 1466531)) (node (lf 140752589668572) (lf 15570108496) (lf 140752589668572) (lf 140752589668572)) (lf 14167680482238421467200) (lf 9372062967922403770396))) (node (node (node (lf 29138736029715) (lf 1135039058768003112) (lf 29138736029715) (lf 29138736029715)) (node (lf 9298023808194401632412) (lf 1044956066809085960) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 16040960235) (lf 3547567)) (node (node (lf 121508719730843) (lf 9298194943326812946490) (lf 121508719730843) (lf 121508719730843)) (node (lf 1925327) (lf 1071986461069115404) (lf 1925327) (lf 1925327)) (lf 2056371) (lf 6198808653873847435288)) (node (node (lf 11745419427) (lf 98417296834572) (lf 11745419427) (lf 11745419427)) (node (lf 68725718605853) (lf 11006509092) (lf 68725718605853) (lf 68725718605853)) (lf 114852675792889672658419772) (lf 9150341751067296202780)) (node (node (lf 9002857885867424759956) (lf 90162369495048) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 130307497681061) (lf 1153051255569743952) (lf 130307497681061) (lf 130307497681061)) (lf 9482770504547611443392) (lf 8486313008707584557086)))) (node (node (node (node (lf 1335431) (lf 1008900885806055464) (lf 1335431) (lf 1335431)) (node (lf 4362543129) (lf 1062930883167813640) (lf 4362543129) (lf 4362543129)) (node (lf 128108608643271) (lf 8781713156148537688168) (lf 128108608643271) (lf 128108608643271)) (lf 3424537)) (node (node (lf 10671562903) (lf 1144019870012129344) (lf 10671562903) (lf 10671562903)) (node (lf 12819226783) (lf 990876586591076364) (lf 12819226783) (lf 12819226783)) (lf 1135039063399415980) (lf 3391845)) (node (node (lf 12953313437) (lf 1117024662405972040) (lf 12953313437) (lf 12953313437)) (node (lf 184724396580936) (lf 990873288056635412) (lf 184724396580936) (lf 184724396580936)) (lf 16980549813) (lf 1144008873553674264)) (node (node (lf 163831125229602) (lf 846775147242684452) (lf 163831125229602) (lf 163831125229602)) (node (lf 1135028616763703452) (lf 127555966140476) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 2089087) (lf 1080962877084827676))) (node (node (node (lf 4764803079) (lf 9297969753449839362088) (lf 4764803079) (lf 4764803079)) (node (lf 1126004373065261234) (lf 1062939679260966920) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 57731139051561) (lf 3326251)) (node (node (lf 10404368998033204142098) (lf 8412553062806469427246) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 15369674953) (lf 990900775847247884) (lf 15369674953) (lf 15369674953)) (lf 140203773452463) (lf 3342703)) (node (node (lf 11208532131) (lf 1117024664285020260) (lf 11208532131) (lf 11208532131)) (node (lf 16443416725) (lf 891797393983979546) (lf 16443416725) (lf 16443416725)) (lf 13872528070710259417144) (lf 1080987066072563736)) (node (node (lf 130854635823270) (lf 1044943977214443590) (lf 130854635823270) (lf 130854635823270)) (node (lf 9371954918371161129118) (lf 8560280150977884684358) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 9408965512754617893054) (lf 9150593952646429409308))) (node (node (node (lf 1433735) (lf 9298113868637915480104) (lf 1433735) (lf 1433735)) (node (lf 106115557187757) (lf 122052099571720) (lf 106115557187757) (lf 106115557187757)) (lf 136905372803273) (lf 3359035)) (node (node (lf 51129237069837) (lf 9150620987438333214772) (lf 51129237069837) (lf 51129237069837)) (node (lf 1646665) (lf 15972810764) (lf 1646665) (lf 1646665)) (lf 958547) (lf 3359103)) (node (node (lf 99517413499013) (lf 103366105989128) (lf 99517413499013) (lf 99517413499013)) (node (lf 14832853203) (lf 127553684439066) (lf 14832853203) (lf 14832853203)) (lf 16980598971) (lf 9150296715071022415900)) (node (node (lf 93091568025198314593337380) (lf 130853897093200) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15369789603) (lf 999920069864292432) (lf 15369789603) (lf 15369789603)) (lf 141304359002305) (lf 6862945487022662680606))) (node (node (node (lf 46732801187861) (lf 9372080988917983051816) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362592303) (lf 1044957166320730120) (lf 4362592303) (lf 4362592303)) (lf 16846282987) (lf 3195211)) (node (node (lf 121508719730837) (lf 9371846814931498893376) (lf 121508719730837) (lf 121508719730837)) (node (lf 5436465223) (lf 84672327663636) (lf 5436465223) (lf 5436465223)) (lf 9224480056518695862450) (lf 8264843990133075312664)) (node (node (lf 15503515783) (lf 12013142028) (lf 15503515783) (lf 15503515783)) (node (lf 68725718556701) (lf 1071946878650286116) (lf 68725718556701) (lf 68725718556701)) (lf 139105067180253) (lf 837764099160358940)) (node (node (lf 1515699) (lf 98312) (lf 1515699) (lf 1515699)) (node (lf 130307766132901) (lf 130856648556636) (lf 130307766132901) (lf 130307766132901)) (lf 3318163) (lf 8486340030305348829214))))) (node (node (node (node (node (lf 548869) (lf 8486511167091189219358) (lf 548869) (lf 548869)) (node (lf 1466535) (lf 130849265778696) (lf 1466535) (lf 1466535)) (node (lf 15906676901) (lf 140752387571806) (lf 15906676901) (lf 15906676901)) (lf 3227913)) (node (node (lf 117110136348821) (lf 131953476337716) (lf 117110136348821) (lf 117110136348821)) (node (lf 8523341883) (lf 1071986461069115400) (lf 8523341883) (lf 8523341883)) (lf 200119438647402) (lf 3293521)) (node (node (lf 1288081174635470874) (lf 1117024661869101120) (lf 1288081174635470874) (lf 1288081174635470874)) (node (lf 7449862223) (lf 8707601874500905631764) (lf 7449862223) (lf 7449862223)) (lf 8121131061) (lf 6198817661073102192664)) (node (node (lf 57727112224777) (lf 130853897093132) (lf 57727112224777) (lf 57727112224777)) (node (lf 123709890978005) (lf 129753378816036) (lf 123709890978005) (lf 123709890978005)) (lf 141304224653501) (lf 131952939335708))) (node (node (node (lf 1409359877) (lf 6641611585233067819048) (lf 1409359877) (lf 1409359877)) (node (lf 12416622745) (lf 891797393312530440) (lf 12416622745) (lf 12416622745)) (lf 131407143297191) (lf 3490077)) (node (node (lf 14429642887) (lf 1144030865128407124) (lf 14429642887) (lf 14429642887)) (node (lf 4362575929) (lf 90165322481676) (lf 4362575929) (lf 4362575929)) (lf 13503516619794991923246) (lf 3211625)) (node (node (lf 1286297) (lf 9150612004428334268512) (lf 1286297) (lf 1286297)) (node (lf 14430134419) (lf 1153002877057892372) (lf 14430134419) (lf 14430134419)) (lf 1040503) (lf 8486313005409049673752)) (node (node (lf 12617883812) (lf 12617932860) (lf 12617883812) (lf 12617883812)) (node (lf 69825364451415) (lf 990900775847329862) (lf 69825364451415) (lf 69825364451415)) (lf 115457138711704186634616894) (lf 1080966175619760156))) (node (node (node (lf 13356032135) (lf 8486340035802906968104) (lf 13356032135) (lf 13356032135)) (node (lf 35738222026805) (lf 1044938474622779400) (lf 35738222026805) (lf 35738222026805)) (lf 136904835916005) (lf 3309873)) (node (node (lf 120409073901723) (lf 9298194936729743179822) (lf 120409073901723) (lf 120409073901723)) (node (lf 15302459524) (lf 655372) (lf 15302459524) (lf 15302459524)) (lf 9372026984762365821102) (lf 3408249)) (node (node (lf 10773132748219717271556) (lf 1135043461646352504) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 118211661586583) (lf 8781541976481743814682) (lf 118211661586583) (lf 118211661586583)) (lf 1153058410315284664) (lf 9298185917435860516888)) (node (node (lf 167130062766120) (lf 120958292295760) (lf 167130062766120) (lf 167130062766120)) (node (lf 70925010329693) (lf 8707863110767084290118) (lf 70925010329693) (lf 70925010329693)) (lf 70927023808609) (lf 9150611967044938924060))) (node (node (node (lf 10134659219) (lf 9371954888128416448552) (lf 10134659219) (lf 10134659219)) (node (lf 139101174472885) (lf 14764703752) (lf 139101174472885) (lf 139101174472885)) (lf 9150634525732254580904) (lf 3309885)) (node (node (lf 51131384569869) (lf 9150485882748046737466) (lf 51131384569869) (lf 51131384569869)) (node (lf 15638012103) (lf 1071977664975962124) (lf 15638012103) (lf 15638012103)) (lf 2056437) (lf 864783491928686632)) (node (node (lf 8412526040113556504708) (lf 2023432) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14967070875) (lf 9445723842328297963546) (lf 14967070875) (lf 14967070875)) (lf 16846119099) (lf 6862945485923151052828)) (node (node (lf 134702859493557) (lf 15570722920) (lf 134702859493557) (lf 134702859493557)) (node (lf 57731139264549) (lf 1044957166320730192) (lf 57731139264549) (lf 57731139264549)) (lf 141304224686273) (lf 9150341752166807830558)))) (node (node (node (node (lf 286739) (lf 9150620975343705309214) (lf 286739) (lf 286739)) (node (lf 1368215) (lf 846758097832804360) (lf 1368215) (lf 1368215)) (node (lf 61029942616135) (lf 130857722298476) (lf 61029942616135) (lf 61029942616135)) (lf 3244301)) (node (node (lf 7822230218758660702340) (lf 864793394579767354) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953575611) (lf 9932275724) (lf 12953575611) (lf 12953575611)) (lf 139104127639781) (lf 3195229)) (node (node (lf 14966579355) (lf 9372062987713613070400) (lf 14966579355) (lf 14966579355)) (node (lf 16040845519) (lf 891794095449096212) (lf 16040845519) (lf 16040845519)) (lf 7852433461) (lf 6641584554839210524696)) (node (node (lf 128105521160357) (lf 1044933529773604884) (lf 128105521160357) (lf 128105521160357)) (node (lf 139103322218709) (lf 108864268189756) (lf 139103322218709) (lf 139103322218709)) (lf 139104127525053) (lf 6862972507520915324956))) (node (node (node (lf 2483200005) (lf 9150368779262130241576) (lf 2483200005) (lf 2483200005)) (node (lf 16711622825) (lf 999883785980035080) (lf 16711622825) (lf 16711622825)) (lf 1908841) (lf 3195173)) (node (node (lf 1261038683667218440) (lf 1144037462198173792) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12953575613) (lf 1062939679260966924) (lf 12953575613) (lf 12953575613)) (lf 132507192090799) (lf 3260781)) (node (node (lf 1843353) (lf 1135039062526099552) (lf 1843353) (lf 1843353)) (node (lf 1531274456545771540) (lf 8560289130689348747284) (lf 1531274456545771540) (lf 1531274456545771540)) (lf 2089207) (lf 8486340027006813945880)) (node (node (lf 129754989961380) (lf 1044938479656304700) (lf 129754989961380) (lf 129754989961380)) (node (lf 105785658228184424395685918) (lf 120959567364166) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 141304358887615) (lf 1080969474154692636))) (node (node (node (lf 9740205152082650513412) (lf 8265006128515753967656) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 68723570860085) (lf 990900775847247880) (lf 68723570860085) (lf 68723570860085)) (lf 132506789404873) (lf 3424565)) (node (node (lf 981886983818403986) (lf 8486340042399976734772) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 98530627489893313900199942) (lf 129749620490252) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 141303419363565) (lf 3539321)) (node (node (lf 125905424130211) (lf 12013461516) (lf 125905424130211) (lf 125905424130211)) (node (lf 1108003719927611542) (lf 999883785980477466) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8523849851) (lf 9372080980121890029592)) (node (node (lf 483379) (lf 135804584968272) (lf 483379) (lf 483379)) (node (lf 15101321437) (lf 9445795924111591833670) (lf 15101321437) (lf 15101321437)) (lf 70926889590849) (lf 1135039057962696732))) (node (node (node (lf 14161240211) (lf 1080990365681238056) (lf 14161240211) (lf 14161240211)) (node (lf 139100905906333) (lf 15972810760) (lf 139100905906333) (lf 139100905906333)) (lf 893035) (lf 3440961)) (node (node (lf 14832345243) (lf 8486529196882861523002) (lf 14832345243) (lf 14832345243)) (node (lf 876635) (lf 1071978764487606284) (lf 876635) (lf 876635)) (lf 2056439) (lf 16107536451)) (node (node (lf 6912598055) (lf 135805524606984) (lf 6912598055) (lf 6912598055)) (node (lf 1810525) (lf 108862657576996) (lf 1810525) (lf 1810525)) (lf 70926889361469) (lf 8412471988117571960860)) (node (node (lf 134702859460757) (lf 999920071542030428) (lf 134702859460757) (lf 134702859460757)) (node (lf 15638241507) (lf 1062977062656868432) (lf 15638241507) (lf 15638241507)) (lf 9482770506747171700960) (lf 6862999530218191224862)))) (node (node (node (node (lf 1204357) (lf 810742502201393192) (lf 1204357) (lf 1204357)) (node (lf 3825639449) (lf 990873288056143880) (lf 3825639449) (lf 3825639449)) (node (lf 108203214782563847118569510) (lf 8781650099156684619868) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3227925)) (node (node (lf 5838675991) (lf 1008911881190768704) (lf 5838675991) (lf 5838675991)) (node (lf 12819325103) (lf 846761396367736844) (lf 12819325103) (lf 12819325103)) (lf 139104396091565) (lf 3162463)) (node (node (lf 14966579355) (lf 9298167929425630068808) (lf 14966579355) (lf 14966579355)) (node (lf 1513262256791076936) (lf 8781541973183208931348) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16712114357) (lf 1080956279746527256)) (node (node (lf 127555698237606) (lf 98416626106394) (lf 127555698237606) (lf 127555698237606)) (node (lf 1008927827197329564) (lf 12617121852) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 9445872513899808129212) (lf 7084360458003596869660))) (node (node (node (lf 1105927) (lf 7084360464600666636328) (lf 1105927) (lf 1105927)) (node (lf 94905178124558541550665754) (lf 11006148616) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 66527500754985) (lf 3162411)) (node (node (lf 1269787) (lf 1144050656337707128) (lf 1269787) (lf 1269787)) (node (lf 17248559289) (lf 1044938474622779404) (lf 17248559289) (lf 17248559289)) (lf 140203907735727) (lf 3244399)) (node (node (lf 303139) (lf 9372081019704308629600) (lf 303139) (lf 303139)) (node (lf 14295916693) (lf 103364428267546) (lf 14295916693) (lf 14295916693)) (lf 113643749955258445950943288) (lf 9298023787849274884120)) (node (node (lf 909359) (lf 13289021510) (lf 909359) (lf 909359)) (node (lf 122610245099679) (lf 130855172161606) (lf 122610245099679) (lf 122610245099679)) (lf 9445881521099734106302) (lf 8412679153700431380508))) (node (node (node (lf 17985282052) (lf 9371810772940340330536) (lf 17985282052) (lf 17985282052)) (node (lf 68723839311901) (lf 1153030364848504840) (lf 68723839311901) (lf 68723839311901)) (lf 132506789388489) (lf 3473719)) (node (node (lf 33537051025429) (lf 8265006135112823734324) (lf 33537051025429) (lf 33537051025429)) (node (lf 963883583378350214) (lf 14898937868) (lf 963883583378350214) (lf 963883583378350214)) (lf 140753663541484) (lf 3391869)) (node (node (lf 95119098552453) (lf 135799618306056) (lf 95119098552453) (lf 95119098552453)) (node (lf 6241869851) (lf 1153006175592775706) (lf 6241869851) (lf 6241869851)) (lf 17114833147) (lf 6862900449926877265948)) (node (node (lf 1466515) (lf 129750358917200) (lf 1466515) (lf 1466515)) (node (lf 6913040483) (lf 15838576720) (lf 6913040483) (lf 6913040483)) (lf 141304359002361) (lf 9372080982320913285148))) (node (node (node (lf 29139004497941) (lf 1144046258022760488) (lf 29139004497941) (lf 29139004497941)) (node (lf 9298010295745849426076) (lf 1062970465587003400) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 15906726115) (lf 3162439)) (node (node (lf 12684861589) (lf 1135039059975962682) (lf 12684861589) (lf 12684861589)) (node (lf 1925339) (lf 1153051255569743884) (lf 1925339) (lf 1925339)) (lf 1859795) (lf 774704908015468568)) (node (node (lf 15503515811) (lf 103358119960588) (lf 15503515811) (lf 15503515811)) (node (lf 68725987057749) (lf 990882084149657636) (lf 68725987057749) (lf 68725987057749)) (lf 114852675792889672658288700) (lf 9297915703657241051164)) (node (node (lf 9002839869819446395028) (lf 103358119641096) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15369789605) (lf 122060555403356) (lf 15369789605) (lf 15369789605)) (lf 9482761497348356702400) (lf 9150395795362336374814)))) (node (node (node (node (lf 1335443) (lf 1026915284315570216) (lf 1335443) (lf 1335443)) (node (lf 8120705081) (lf 1071938082556772360) (lf 8120705081) (lf 8120705081)) (lf 131407277777095) (lf 3490073)) (node (node (lf 14429659287) (lf 131954818515016) (lf 14429659287) (lf 14429659287)) (node (lf 17114325167) (lf 999883785980035084) (lf 17114325167) (lf 17114325167)) (lf 1135037413930598572) (lf 3359079)) (node (node (lf 1302681) (lf 9372081006510169096264) (lf 1302681) (lf 1302681)) (node (lf 6107619411) (lf 999880487445594132) (lf 6107619411) (lf 6107619411)) (lf 16443547829) (lf 6862972505321892069400)) (node (node (lf 163834346455074) (lf 98417297195044) (lf 163834346455074) (lf 163834346455074)) (node (lf 1135030266232471708) (lf 129754989428796) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 70927023824991) (lf 9150395794262824747036))) (node (node (node (lf 1237127) (lf 7084387486198430908456) (lf 1237127) (lf 1237127)) (node (lf 9224227824150620029082) (lf 1071946878649925640) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 66527500509225) (lf 3178801)) (node (node (lf 10404369013426501156891) (lf 9150422825756193669166) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 14295834757) (lf 999907975236206604) (lf 14295834757) (lf 14295834757)) (lf 140203773255855) (lf 3482023)) (node (node (lf 15235063971) (lf 1135039062794535012) (lf 15235063971) (lf 15235063971)) (node (lf 1098999269653364884) (lf 108861986488346) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 141303956283625) (lf 9298167903037351002136)) (node (node (lf 4362461225) (lf 1112516664597741638) (lf 4362461225) (lf 4362461225)) (node (lf 9371954918370892693662) (lf 8707854103567829532742) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 2105473) (lf 9298167905236374257692))) (node (node (node (lf 1433759) (lf 8486511172588747358248) (lf 1433759) (lf 1433759)) (node (lf 139101174472891) (lf 127550328799240) (lf 139101174472891) (lf 139101174472891)) (lf 136905372803241) (lf 3440955)) (node (node (lf 51131384569883) (lf 1135039059573309492) (lf 51131384569883) (lf 51131384569883)) (node (lf 57729796874311) (lf 17180917772) (lf 57729796874311) (lf 57729796874311)) (lf 1007667) (lf 3383707)) (node (node (lf 6641602578041397330052) (lf 108863664209928) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 16846135515) (lf 129752707727386) (lf 16846135515) (lf 16846135515)) (lf 17114816747) (lf 9297870667660967264284)) (node (node (lf 93091568025198314593337364) (lf 130849870561360) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15772475619) (lf 1044956066809086032) (lf 15772475619) (lf 15772475619)) (lf 141304358969537) (lf 8264898036627138740254))) (node (node (node (lf 83417800140907063963435012) (lf 1008901985586118702) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4362592287) (lf 1071978764487606280) (lf 4362592287) (lf 4362592287)) (lf 1126030764565946594) (lf 3342667)) (node (node (lf 990895282651873428) (lf 1080987068756918336) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 6376005711) (lf 8117261028144852451348) (lf 6376005711) (lf 6376005711)) (lf 2007157) (lf 8412417942723020161048)) (node (node (lf 1384489) (lf 16576544780) (lf 1384489) (lf 1384489)) (node (lf 12839492374438441861204) (lf 1153011673150914596) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 139105067180221) (lf 864785696924631068)) (node (node (lf 1564857) (lf 120952453169160) (lf 1564857) (lf 1564857)) (node (lf 16443580645) (lf 140752253354076) (lf 16443580645) (lf 16443580645)) (lf 3514795) (lf 9150422816960100646942))))))
set_option maxRecDepth 524288 in
private def p20225 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b0417b836713f2009402b86130c1a1a64369863b0c0a2c3c66d8b4519ea0184263803709a22b145e44b0f85f62d0467a8061098e00dc2688bbd158b0b946224a5385da294a560c11517852af62b6856f177d29565d58573174d28465608573157901360018a5519a22eac55c856d175a0f4c2b482fb05da2b141b08b3d01b62844309860b0c1a1a6436886d30d62191c31d86210c0a121464683e5009a04046818b0f162b03e419d839e809b0f4c4d989b500c2292c00a8037008200fc01282cb058e0ac41c582dd009a04ca562c56905d60e6c1ca80d301f203bc1968ac494ab15a4175835b079e0e6c1ca80d301f203bc1968a5515722b165878ac51679295618082eb14aa15b45608b15168a2b1602c802b00ca182c30786d10d86188430b8ce294ab0bec08a835b07420bac5628a5500b20094305860f0da21b0c3108617162e290458c8d1116912c5e1758b17168e34460328ce38182093c0414541856208442a085f6991b0bb40d881c504960682643c015003a321a562cac517862b0a643c1ad02c51a2e643868a979f13442634bc786b6290464683bc8007000c5d24bc387a2338a5ddc5b30779294e5e38cdb1775293e1768ac5179e336c5e149f985da27e45298cdb149d343e2d684c69a1b06b43c34d0b8a3613f22aec55d047934261e383829a0f08ac15c4d05989e1aaa681c2eb195533be0d882a303892f361768bcd1586336c5e04b91865a0e1230ac6690c290136055804c9423036c02c40039422040417f82eb022a04345c88cef1686000c55f4d018c82071231bc6370da218fa001c0db00051a3e369868e99ff005400e825a99fb0f941654cfb877633e61b1834f8a660d3a67ac2ed036208d40d04a5786b60ef252aca5114aa295c520c35b0b5a0f341de4a2788020b1a508c2ed176a121c35886990c2633d44fc8a4119d2016466d80db0056034c5278a27142233de034859a99eb2ed455d8cf3804a33a212dc25b03b206b40af4cf180d20d9c0654cef85da121c5e34ced804a015a675ccc90d0d33a61768cdc99cf14cc29783c08cab0154305860d0da21b4c3108605017a00240274625804a013a084c6b90c49026605f80c1013219540844ce580b2182c3688621046a02fa671c5ad077933860c28c5880071aac35886d10d321884309800299bf009466eccd300ad336e2b980e719b3121c66bcc2b00b10ac615882b7042133560eb81d50041334e615848699a30bfc5d84c57804a315a667c41f05ce0b62657c3eb055a32bc34e4ccd8bee12dc2f84ccb804a06c462bc18b18ad332634c8646877304541dc4cc780660cec1624cc58222044c1084cc382da055a660c02b00b630ac2424cbf8d321ac21dfc03505910eee1df82f3077532f625a84ad05f132ee051834c990714bc14d8c828b7314bc2dc423b83a608ea65cc3cf073519fe33f82f0996f015c18b8c938c2a19a4344423b853208ea2a3c52d0a8d066629681988c0f1b0c303454b8a5a152a36ecc930db932d636986ac986b14b461a4237839e02e411b4cb3839e08da658c6df0db932be36c866c995b14b411785449957019405e400380aa000c05e4ca9817a30b4305419988c60662653c321069d1b2e34b86d10d0119ce33986750db5193e365864e994b01ec0ef465d8dbe1972651cb0d03bd116e296845b0a8932660e782850172149411080951931322e2928219191532862798594993f0a7c26244938a32124a64ec22b19370a5415c4c99820a19560fd86550c552a760728a9c83bf07340ef4c978a5e155c2da4c9583a2099c111851d03e9194e0fd853b0ca6324e36f86c48c3b18740564c918cde1b2636586c88d9b02bc2ffc5ff0d9907e60e881f8991f115c26d4c8d8aae164a249c4930b25322e29d81dd161b19343634af995f2037458646bf8a3a1652300c6010ce51a8e35f86a2991332140564c878db2186a642c64d0c3510ae1ec842a8c9b1b643264c838ac616e2301c6030ca607ea34fc6df0d3d30be0fd8c2f0c3110b60bd84b30859187630e86cb0cdd320627a82108c3f147c0fb45ff8bfe187a611c1d3184507ce0e881f283ef07440fb4c238ac6308a63fc46f090d31f604f80b48b370d8406541f183a207c22cbc59b09ce165a63dc769106e093441f4c798a66027c190834c98ef13c42054c7583a608ea636c52d18d931ce28d859898bf14b462f4c718a6205dc1f0842898df139c279833e98db08bc28a854898d7241c4a385c5129131a607c833b072d1aa644b85c9115d17f62fe86a898cf08ac0cb8c6584160ae2631c22d0a951956365865498c314b40ccc22f0a9506560ca82010331317e118854898bb05ec1ec842898b7144c2a14c59805a315e02b8c558386314e30686d30c8131461718c38989f1b4431b4c4d8c22312e35c869098930c8c27e4c478a3213f2622c18b009d310e0148187009d31062fe863a987f11d417c46338d3218ca61ec36309f918e6369863898770d9c17c4c29805a30a402b4c39807a013a2fcc60b0bf218dc61bc471036e067a61ac5110a8d19de3688676986711bc2424c3183f6192c617c6df0ca530b6368862098571ac434c861298530524613c60f0c631b0c3184c2587d21212611c29b0485056e1898060829f053c0ad80209843250c219887282e705cc2144c1f813e0d320abc3d7082505360a681570041) (ReplayFast.packedGroup 6 0x7860e681e0859f0aec167455d83a61572334c30b199d198e33a86628c7b19a431e46358cd218d2178c6d305e118be369862e8c4f1a6c31344e38db2138a34bc6d90dad19f636c869c8c531b7c314467b8d721b8a009c6c3002519e636186788caf1b4432b46598da21a5a178c67d05e1195e33d82f083f719640fd45fb8cae07ea009c5fb002526b61938cba88b708bc22d442d8a6210b2215c531085526ae2f08c9c8d8314b462d46bb8a5a318a358c53118b916d629785b48487074c121424183a609022dec52f0b7916de29785b68a9314b42a445458a5a15122a1c52d0a8516ee29785ba80e3075c03841f583a207d20b9c53102e510a62988428828307540a046af8a66307a1a5c53306950d36299834c86a314cc1a846ad81aa0194654805a8d4f084405981e901111a6601a833908120b2a348c30b05f118861af86208d1f1a6435d466787de0ffc27e466585d20b1a32dc5a109510ee6188835b079e0ee232ac46d0951182633486088c930b7c18c464785c20c622c9c5190b2518ee01e862482d3063c108416182d200640b0462386460db2310c35d09f9185e0fd86750cb5183636986228a7f14fc2fb45af8c0a15b6369860c888726ac4d6821082b305640ca4399806a0b1a153c0250d810a961528ae101be2a7a152c0db01ce2d8a12dc5610b71095e2b98486847f00940c5815f80ae026662981c88103009432a407f90f221942e3887c80c7074c14c823e8007000c17e8b9700060c0c17e8063020204540868b4f1596036c1758ce480c7000c03f830305fa018c0698099010227ec06d80e1145233dc509409981322f740738aca8133034c04c8ac901be039454c8cf11519026606980db01c2039c5a040818102034c04c8acb01b603845a78cf7163d026612b82fb079e0d6c5208ce71776057c04c425781a62b3c06d80e116a633dc591415f85f60bb42b6848719e61acc0af86690c91057e4be80d3038a07240d8817f03060184553801b002a0074020803f0196084454c81ad01ae057c0f48a8c8133034c56980db01c22c5a040c2fb055202044fd8a5d14ca039c5208a5a8103095c15482fb0132020412d8cf301ce2f8212dcac915a6037c5608367153102665658cf317d1020617d8a4115a633cc5fa406380060bf403f830305da018c4fd8a5d14c2020466d8a5a81030bec1768a4114ca15b466c406380c6000c17e8303013202045ee8acb17d215cc67940818006018c04c82fd00fe0bec15289d513b22f8456780590c261a643238667038a07240d8817f030601845bd8015003a010401f825b0ade2fd41588080854b000c031809905fa01fc17d82ed054a0bf417d82ed05d615b42b98ac917ca016456086130c160d9c34c86d1169a2cf431d86210182003c0d1409985fa01fc18182fb01322b2c4e589cf17d233cc02c85690ada184c5f6869907a6191c0e281c90362062c0308be7008200fc26882b10be616bc2a0409985fa01fc17d83cf06b62904673809913aa2b3c02c86130d32191c33381c5039206c40bf818300c22dec00a801d0d1e096a04cc2fd05f60bb404c82a599e6121c35686af0da61ae43208665038a07240d8817f0306018467f8aa681330bf417d85690ada2784562406380060bf403f82ed00c602644fd8a5b19b6298204cc00300fe0bf4031830305da2c64001807f05fa0bec03182a5054e0aa4151830305d602041cc89d313ae2b3c5fa80250b5a2b0402c82f706ce184c305860d16a61a6436886d3046a191c3108605013206040e18c5103622f3c5f7439980060bf417d82ed05d6121c35686af0da61ae430286a70d2233cc5648385065a2b4c1e885ad15820d941cc85990a3214442fa84d1159a062c628802305950e662f985f109a214d4566818b05c63144221802319f9020617e8569073215cc5678bf5004a0f442d680590be6183426886d301022fba1ccc2fd15922f9401283d10b5a01642f9860d09a21b4c5ef80818c0a1b02031c2a906060bf417d806314ba29045324063854a0a9c15482a306060bf43588acb17d22fb4679802507a601642b4824b0c16183430786d10da61b0c31086050c2e27245a780ef06c20e642cd8133065a018c03480ab01022c7a4e4c2fd060627344e4803d05d60264060818100ca012c5a38b1e8d630aa417e82fb079e0d6c5208ce717ea2b4c4f08cf30d1f15a4562407f860a0c0c17e82ed17e62b445f5811519b62f8c03f80d301b60384347407f85da0bf41828bf315a20bec1818beb022a298c01280570c261a64358848507ca183c36186170c1a1b4c302860b0da218843238cf319b62f8c03f81c5039206c40bf818300c2321c5be407f86060c1417e8beb079e00f44ed89df05d60a8c153824b054a095403f809901820604032804b164a2d1e05580f9026501fe5aa80ef0b3604cc3478063015601fa360c18b18a1138e36084e2968b08d45144b41969a33c458e4b3d846a2d3258ccbdd1596336c5f4462d8d3618b258bcb2719ee2d5a347cb5519ee2c92029c68f0d05014635686d30d05000e0018b8e8003014c0008050958b2b141ca4b0f86720ccc0264ac586722af61998a1094ab1b0c30b4a5382e206f211ec1d30479293e1ad8cb89423013417c49f98a66329a026c47d08f613f2001c00305f60bb40268a1114aa0c0417f8bcd157a293c52981150b5a)) (q (ReplayFast.packedGroup 6 0xe0c5e38694879b146c19f438186b60f346bb433187020162197c33109ba0cba695c2171b3914e610c8538808b01146954de9992637426f3c11701a1379601d8602811f007c00c808e8ca710ec0c086529bc7010c18682d69a5b00546964ddd803e05926b2c34f1aca0d32447c409110300d41654109910204243bd82470efd04264408249049a220a032c0650056042406048818efa2204129888e8b07074c0e88ddc8a7f160c29f489181f609d2445cde31136222c12388909bc7378c447824f1105378e125825511011a760e6824d0d39378607c833b006602426efc0fb0b120e7a6eec0fb056a16241394ddb8ada1a0c18c449d899e12721f6c3ed0c41376605180209baf108c16d41098212184402d44df9962149c1458daf09be180a6eac18b030a28f26e9c4cf093114de28385369ba30bf418c4dcf8a6214bc2604dcd806202226e5c067011137261708a6a9b8f371c6e482e314b137265d28dc785be0b945264dc58ebe1d541278756889311242154d638062023404581d11ac5370e23683010cad370618e848505ba0f9416443af82020d041d74dbf81ee0ad409940bd81ba0d5c05e4c4d81c62a7c1c0cc4d07010bc61aa82ff05e1334e669805a8b3703bc2cd4bbb86ae2eea6decc93063536ee23781a29b7300f41674db7896636d60bd84289b670d9c0664db1804233540ba82108ab715642ad82f89b5f0a2c2d24dad802a00740b34dab836e06826b6c02d07d235b26d4c5070a75369e2aa8cb29b4b17146d1c2810559368613f82ac9b3f02546cec07b0159127623a849c9b37155c2dc4d0986aa34226ccc35b1b2f0c3c17c4d75806a35d26cac02d00ad364e18c82ed0909364618083189b1f0f1418a49df807a277c6b8cd710c8d346e1958d1a9b1b15a41ca4d8b8cae1aac2434d89827205bc0cf4d8785ee126a6c2c0ef06c20e5a6c1c2f7072d2b0619e8ac09b0318e42b6846f05e2016402b80bb000a068a4edc0eb021e276a68dc4a10936156468d4d7f87f6275a6bec3fb179935ee2c283d307360bdc24c4c5188f211dc19c833309f91ace23783e9090a35cc31ac6350d651a260148c510c92182630486889af316b41dd4d778b0a0e526bac4070cc935ce09b81489ae319e43424d6f99fe01326b6c4851856015a6b5cc9300ad35a61ab82f0979304545e44d678056015a6b2c30905b133c608b8cf09ac7019c1084d618292002c0274d13860a344a6afc3d909f935761b283631a951b3e30b86ce9ab70f746acc1750281355e23786569aab11bc1784d538b5a1302508c30b14213546237819e9a4f033c69380ca8a6f086429b4d4f841e06f22b1c39b072e146c2ac84fc8537158c14d85b69a9b0c8419f4d4b87e6100c27e4d49880205921f0c17707c205026a3c46d0909351618386569a8704d461b4d41837206ec1084d3f864e0d3a69ec1bf103934ee18882f89a7301ac1a2832a9a6f0d6405e4d3588e2067a699c03f00820842698c03506d60da420482ca93bf0c144ef4d2f9a3a0be2696c01d02c934ae02382109a5311d45a94d2785321572692c40713ad31460c38c508da30c2c368437f878e0dfa03ac0770179004e09b814700ea004a691c4750d21340e28b8d029a430f4c1cd4d1f881a0b6a68ec4791a3711dc27e4d198ad20dfa68bc47119da185433f4d158c4213f423c82f899fb0c4c266847507fa33f2689c47105e1344601982c69a17126c24f858509b1273e23a830b099a273a681c2290a8d33fe035832a9917101c1cc40938306322c31d408d8126005c0464cfd87e232ea239c473034133d60c18ce599da16bc3124ce3801630a266cc10d00c1123e1f98403057a18841ce848f05f1333e1b484fc998716bc02b4cbb893232e62c58cab8c420be258cc10d163132a614b855c994f322c1534c9d8202323606a8caa988b0c8c6224c8b8b5e33b2643c00b05a1318e2c084fc98bb161424c4c5b85ce0fec17c82d905ae0b0c24c841d064231162ad8d0a987700541634c1f8c16016a5fac035080e0b2a5f9c11b00c12fae14d85630b791a8e1ec84288bf71a8c2fd4be38362070a5e7c32106992f3623a84cd09352f2618883bc978f185402a4bc38806127c28d82ca977f146c2ca4b2589a21a6c2d68b24977b31040cf4bbb80ca036405e40638ace018a244c56909112d8e2b5848a96ab04dc0cf4b53861e30ea5a4c3e5058d2d1e17b869a968315ac2434b3d8c7a19fa592c2f709810fc609f83f0963303ac4ed4b17861a010c0d8806095c304f40104ac1866e13f254fc0e30056016a531c03305951b7e07586de88130fdc20484fc94c30d9c34d44478a26111c1ec840a948316b42f946a780621a9a4efc40f05a1276e03480ca93b3009402a49d780660cec16549d385ce331a4e7c41f098927361ac86ac939702c4059821087e30fc44e4c41b07c51b8e186804300c11b7e034808a8db30d741af83f709f91b5e2b1829b04791b4e1e7835b061e0ef2368c41f05b11b0e02186688d730c3c5e346ad80561ab2324c2fd0c91191e17e86468d3b141c645469b861e2f0a33ac313158114ae2948cc282af14a40ab44158a52105220bc529082d10662948418882714a420943438a560d0a29cc5250a7114f6292853c8a6f149429b453b8a4a14ea2d3c5270b4d16a629385a88b4b149c2d242d185760b420eec1cd03b9) (q (ReplayFast.packedGroup 6 0x11b418284a70d6a1adc31c8679190e354277bc0051aa13aee1198eba9a6b0f946b947c581aa2d2a35ec4710d7a34d21a8c7c50ee605143ce409f813e0d420a5c0e103b6052c02d4ef586020bfc5774ef381aa2ce2650c4eb19413bc66a2868095ff0e3424f4af995f2036c0738afe9ddf0c941a64eed81a2032c076823c9b631eb43df85c50f8132062778c80944b36f402b491d866a01ac045491b923a246c21b88589417282c51280d5141d02d610080b482f336c40bc82109cbf039c5214a7b9cbe29cc1e48a7a8033007c00c808f024e0242775c3cb14cd3ba62b78d089dcf0bdc1ce468b8d1602b268dcd871a353b962c7849e944728e406e8a22819f033c03784fc9dc7061c6b94e9784663a5a770c0e701b62d32353c0eb0d4d3b7e2b48270862b0f2418a4edd81ba3b6e50a89db1455147e28f86109db3312c1c244f389e616424b5c96b12d2084276bc04506920b6a76ac7af0b9e1f32769c1e504211a9e03486a69da30bb42434ecf8a5a14bc2fa4ecd999e03426cec55d0dae17ca11ac0e71b39030611a80db0182307a16bc04305ad03d61b080f5073539a60f58e689d97035402a4ec9889a17c2763c0d51d5e307a2d7c1830b5e3652592c11516493b160d88c589d8713442d682b50be53b0611a80c09d7f0c0472e4ebd856a03b40994ebb81de0d847304eb981c6334e2b58cd297cf2c845f389cd16a1395e1818e569d6f04fc0104eb588761f12753c3011d4d3ace6b58dd09d6303ec1cf4c1b85fe306a757c3071cad3ab611a8daa9d570c4408a80609d5312dc25e84649d4f11b42534ea5868204047214ea383d20232750c5330a5e0eea74fc57309153a7634086771b722b5c1a083b88b3704342cd4e9b85220ae274cc2910379022619086af01113a1e61b86371d0d3a5e0058dba9d2b0a542dd4e939aaa1a0a748c56504813a3e21382da970f060c5c34e8d827e0f8a745c5731d1311b42434e87836e0712742c4bd05b53a0e34f8e818d8a14ea136c26d02c939fe1ab8dc29a9f08346a7422583a207540b241f182aa089413681f09cfb0c64675cceb038539ee2378e5681e303c40674e7987ca30ca73bc46f16a90a5e14b81bc9ccf11c47334e7585fe2b5a08cc1191ce706ec37142939ce61b8c14982a10be139ce14f82910be1398e1868e629ce332fc6194e6f8a260082736c1b709512d8e65f8b629cd711b46c5418d837604640ad4169831a05a2734c06901e23732733c1b7094d0e0e1ab80dd070539962978533022a0f02731c5310a66010c16d4e61821a0332505c0db01c2282a60bc30105fe305a72fc3c507962a0272ecd6b0631396e29882da9a6b04dc69a4e5985fe395e1ac86569a8b0d542388d449cab0d5c1aa8b4e9ca7075c0e980ce813b028404e8dcc9ca301a4078803103d60242667c36b199d393e2b68e489c9b1a0c18e4e4b85ee127a724c6831bdd147e6258d0883e7147c0f94e478b1e03ec527465b860e196a2bac5cf0ae9019606a80649b3f085c6cf49df85ca277a592c30f16492c3610c8b0c9b930b7c6e44e0f850e383a6f5c5071bd5375e1858dd69bbf0f4c6ef4da9843236a26d3c2871b4d29860878a608a5710cc29549ad8622046414f806087e311ec1f845138a6626b222dc51308b507b627e81ed02cd39161b080ef0735390e1aa83aa8d971b2c1d64e419396022264fcc9f098138fe1ad83cf072d38f61e5831a99ef10041df40f381e633da71dc35f1a950b4617e82e105a138e6087836701da032a71bc2310a8d38d618482f89c67379433582ac8b5f16bc0004d8f85fe363a34ac6950c8d1ace01486b29c6300a40c18df89c5f14542a1414980160522716c4010731330e66182a69c470aec1aa83030cad1ace0c386b28ccb00cc33249db86ce276a063c3fb058d018e063806299530c841a544c984c632a2261c4c905ea130a586ce23161a14da715c06901912b860238ae0897f12ec25f82f88aef154c2bb4e298a1a077a713c0d501b22b92705c2871c15192e32e864a8ce7142c0ef4575843e14041258553055a19cc2ba4e2588be3182711c50703b917962f2822d186938862e985398a0e14e270fc5110a8538762a98cb28b4f153c2d34e1b852e090a70cc297098d385e0d68166833b0ff424c40c1989e30b40d0819d05de003c0604c278aee1a5c363414b984e052a57ec0db01c22bf270ac0570c26384e65f8c7e9c2316241cd4e0f8aaa169a705c555074a169a617c5171c1502be61780ae9c1b08a40fa4e0b8452152264dc02d196d177e11685df1935086e0e1821b0389382607380589c0f04dc61b4e0583060722701c1830385379601c8de49c03010c0104dab88e236aa6fcc03d05c237e432344ab80861a1c255868f05de1292029c053070537fe14a83110b7537f600e8c7105b11af6253863d8c7a1af26fdc0ab000137e6304804e98ab315402c410b80da042c0654df7844a07c2368c0430da137d60788cf0880b10141fa84fc9be736f454f44ab861a1a1c340868f0cb20eb41d481010682018416d81b1081a12aa6f8c12500c137be1e282ff063537b615a84d89bd708640f04d9d8ae611b4669444f839e0a1430b442d85a6113c2164d89827a1a9a2d4c28d0b5110561eb84149aef0c4c021842305b12f1e180831a8d2b014424241579b12055a168c03d05a10296052834c89bb) (ReplayFast.packedGroup 6 0xde43bb485b90b61db2452c37911492d961b0835d00e124f61928efe846f0a1411b47c796ca24f43e34b6596ca1dbc218877096cb10dc21d87c295f317342e187d48dbb1b747074a45827e13f2516ca2d13fe036c522485b90b60df44324ab784a2250a152c2a517352a865d18b9b07922e5a54ecbff1e491f5e2e387d695231ef43df85c10f812a2e023830b1d1d2a262e687ce928717345d1491b95422adc06f8ae290e72a244398af901c63bca439ca89151521be06d80e716c910fe296852f0bdd10e621c891b086a10fc43744399236250c21c887295133d6c54e8a8901be2a4254ec0d715393d6e0708af89eb317044334c2187962e6249ec7c908661dd2435c86b184224f2147c28f04793d5e3c2878b06ee1e0a7aac555196206dc6d74f5388fa0be27a8c56b1a113d3e2a186c10a2212627a6c6391aaa06dc7a5c0111aa138a612680771c513d262af85b49dc70f1c6264c3f862630fa2c2c3d30b0a0e7a025c0290095291e53a8a47147129d60c2818314e931de2738c7691b7236c123890289e313dc278836c927300a4771486b927221ac218886e927310ec21b89389e8f082c0ff81908c6b35cc31a8c329a5f3574697448d891a0be26cbc4751b2d3d160198d4b058d3d0e019819e9a93370c6a44f4181f2123c4eb4e658ada399279fc1bb02b5324664885369e5b09f413d88289e5717244394c6b9e5631ac796890a987300a40c18c38946328c4797c183148f062c5c24a31948e06145184f2b8b3a3cba791c5c91e55255601a89548aef093c2bb4ecb843a3682732c02b1d95395e15d8e568aeb09ec2ba4d138576344a1fac3f51e451ec601a87b084ef00d413b4ab58a1e2ad269cc3631a7134fe1888e648147028c69f49d580462752329c5250ca512ae18384aa8ac70bdc2b141218abe0be2079c36100660cec0798c6902421b7a6e0c46d060e129a198c3310c2615b41968cbf0d06370279ecf111e313c8e09f84231e453cee3348015033d3ce62608c9f04b50bd617a84989e6f13dc274833e990332042dc4f358b3a0ea2136c26d02c53cce25b829f0b6d13ee27d834e9e633cb46354f2f98d63cbc796c5c91e593cbe2e089089e5b173c4a54f2b8b82171c4814f29841213ec1a64e9b84563a6a793c4b902f60f7a078c36b01e134862c28d209a330cb468c44c5861e132c26285ad09b538d61b38e349abf314417c4a4187a2290224ec36306ca0bdc18785ad099e127424d84c10b02357a587cb0f1b313a161da8e849a9b14546a6465183be03a431386509bd701dc6f54ab5842e01ec0f04a97806207ac0b34a8b956a2a2c06c8a9697ff3c9c5ff83c517b53c9e1e383c917a13c966038bd307962fda791c47707c502d610780b49e43101c01a81629e3f161424e4f1d81ba01522a3c5150a8d35c66b882d09b0315b402b80071b013c6e0168d6d05da397278cc043061a0b6259ecb3d03453c5e0e981d7021a03ac0644f11881a399a700cd910d06397431c8df9800a30da687c30f1a1d2f362c78eb0931b045437141d583aa0744018816492e3060c62c496d83aa075c700495d81de394a4acc4751b31255610381fd032e09da1a8c02d1cb9008e01181d503ae008401b804313d226044b2835119ca05fc13b89a286a30b7417282c707f63c4213bc1d503a2101c0b2419f87f60b9c163414b85ca310a011c19f12da00d44ad8953004600cc4aa8d950c2631040fe82070322081410481d1026e30dc4b88277034e25740a581db07ca205c5e6818512d509de23a831305f20d4c4a9803512b60054019895503fa081c0c88205041207444bc89590d5a09dc06a810102b606c4670896b07f61334787826f06a109de4bc847506260be400a803512a6256c27a8207040a07f427d820904ee0db475581b119c235f44b5497983a6075c08680ed019109de0e981d10b1e03ec13b419f8066067c4c6463b85ca0c620cfc9e90c7600d44ba820703fa3c5c4c381910306067c4ba81d1034e25e40ed8816833f005423a831305f213d427d81d303a2067c0d88eab02b62fcc086812304e6163c1b6419f806a25d40c181370046005478c8c4f033e0bb40e18df9199225ec343866906320b944c24f198c7e070a78bc97513cf04dc0c189e5986e06dc31b81c28c7700d401180570c1e181c78b89e5136e18ec4d1c1831345279678b802300ae15b434180151e320b9c4f38c57063206c417f8eab13c93c6600a84fb0412378c1a68eab03623c6462b89e69e33005410382050cd206f278bc02300ae184c6648035002a0b7417089a31e2a060c5f18eaa9e2b13ec10489b7069a378a789c3e5030635ca788c207040a07f410489bd05c225aa787c3fb09313c3612988349e17009c784c18b1bf1234612a824b11a13c1e17783849a931a045e347b183aa07446a446b785ce1ada068c36701a11e8e3d8824f0f4515de28585769ca70d847294c2b9856351a737c2e515b137f61728bf885af010c18682d71bfa39ba244c3e509120e52782c3e5065a0b22078c069047203c2781c56919b93c061738e2c9dff2f3c1ce43df87be10a277ec9c309f939fe0128ebe87f339fc34043ed87f20fb277dc0fd0b1e331c19d89d7091e3be6179839c9c77331c4eb840105d1363617886831b1d120e34c803505960f941fb84830c423632643c35d1c751ade1fd82c28cf3)))) (q (q (ReplayFast.packedGroup 6 0xa1e55980250b4e2e741438f09171d0a1e02185a7173a129c01280570ada1a0c31d828705fe2e845cd8d991d5612ec0e045a78b4e2e3c2ecc2e1004a3aca2ebc2e10125169e25389d31e022c2c5b5818318b206c41868043131a1b8c66c8b9b0202273459b44a7973200942538b9b1ad637ba253c5a705c22e3c18482e5173a0b745cc80251352269c0218f190da226342068ba10362129c02a8f1d153e034c59b8cf11615129e18086130ada1a3c34184a71d4e0a0c2358b9f1746134c62d45a79d1e0bfc18082fd17362e845c780430cd22e742bbcccb1319154e1e28cb683db00d420481ec8aa313f40378ecc866b01ac19a454f868a0b6a19ac03101fa07ac19a8090884f109c3ea85cb0f79109e2e485d30f81056644f815910b1011e023842705b1103e20781b70cf114f61b88e888a73146c191833e8a6f11bc12b439187220e2c1c98ac48a2f37e402b450580660b2c69c8bfe89f30cdc04544dd80ee02b42ff85388887175c6cd421f843e14146cf8c851949102e116854487d7145471b4373956a3214695431f8a2e3832114c517045207da182c5030a75029e0538dd8850f0b946c84283860238f213bc471060a19fa138c0231385074e0e981d706ce379a112c355078a137210ac3b1179d08162a4886a83830c441e7811514ad02ee6158cec80a3270c10380bb03fa0144011848109aa1184716819083530f5c08ec6a10cfa0faa05dc0511386008c24084d501761ec44d189648177089402889c30046120426a842f017606a412281c1028606bc0e981d11032205c123824f10360c7c08e41c1840a034c011846d03821ec44ba41c1804601643098cbf1992121c13b81c8835307040d481b7040b1ec44d241a98382081415a80f70352008c24081d303a2050c0db8987042a2642137c1ab04e108560d5802b1dbe3372102c1b7136107060e082050f622672102c1c10b7e081c10282b5037a074c0e8882b102a3cb4413821504de0ab4418866f0a16193c0ee41c1804612041038205028606f40d58814835311bc01140bb885e008c0d4846f017506a60e981d1081631ec2f5811d0352093c12887648353074c0e8883504b21d9a05dc42f0b7e074c0e880bb035220fc41a87670bc217ac2f385ed109a212442588430a9e141c29b837b184d06a605d842f004616fc028837309f2110c29e81a905060a1c0e086410c72154442985e110f515465aa8b0c888716fc2b485e70bb2178c24386e710ae214c3558da70a6e396436e41a9817601441b984f9085e008c24085bf03a6074429e8443043214dc58686c50d8e19342a8881b10aa09cc0d445518b7e014415a85e11362154443e81a9104915467aa8e070c6e0702221c5bf00a2214c374844310f20ad42f086d50aa626c443d8cb11eaa32cc2d381c11d5e18fa29ec1d303a217ac2a844f9885e16fc0e981d10cbe198c36486db0a6e110c2f585e30aa1110e42985e70b7e214c3ba88790bda15dc1bd886286e7074441b82b5088626c205dc42f03a6074415180bb106a0dcc2a84443840e08140e881b7037a209a1b9c27b0b7e178c41d821f055a19bc364853c81770a8c21780230b7e085427c827b055a19bc335866d0c9e1b2432e8cb10d2e14dc05d85690bb2178c24386e910f61aac6d38e591c1d02ee01185bf00a2081c10281fd0412074c0e8827313620c041b984430aee394c3758777132602ec735437389020dcc2a98673035232cc06c876086e71bac3bb88791cd617a41b988648353142c0ee8143035113e615181d303a210bc27c855184e6269a27cc2150b7e17642f1884d109232446d1440b83a6074420582491e19102e0e981d10eca091c3b3431f8bd6178c42a411d8b7e074c0e885e10bce17b443e884b107a21e4432824d0a6e1ddc362811d1962382c3f4427783a6074412582551069089602884f5040e08140fe85b709ae120401189dd13c206f40db8277102a267c0d282b9044a2e5a13bc051040e08140db8e07037a20544198c4f092e18fc41885c503810896154882a83973bdc02b415f85ca3a3a028c31f040e07f40288481004627444be8197129e00940af8043198626ca0afc18b0902008c4be8475062609dc17c8cd5133e0d4c01989891d8a25f40ad8101021a1ab44cb4051863e27a426d85bf09f213b40af81cb07ca102c01a896d19aa00dc028897d12a625ec237869480a308944af89611866014432442258316329c4d982e519c9072e0af81fd040e065c0e580350449072e0fe8207032e072c0e981d10aa206ac40c881f102e0fa44cf895b12ea254462b82e5047e06d46728215048e38ca0afc1fd040e065c0e981d112d226144e8802519da11bc2b68cdd0d0615a432389bd12da00d4019855103562e144c7815f102e076c1518271135d253e01189608aa33cbc103820503fa08244b5818512b50c7e266831e89c700a40c18634863f275425186c3138610bc0e58ef312f6253c4a982bb05fa00f41708d710c8e11bc34186810d2a32d431c8d550cee055c1eb8c7f0aa20b3c3508509063e138a779c96519da15b43418647136d3a3e0128e5c9a5f0a2404a860297ff100c6974a89876a096a452c92f0b8224c242ec56b125d216e3dd8a890f991dae14a85b886fb158461e43799eae0de445288ac86f30df41bd88a086ef0de442d837b06ee1daa1bcc85d10ca) (ReplayFast.packedGroup 6 0xc161008c64857307f4276854482bb0c441b28f5282a305440ae802085132a6454680d915910a163d1824704aa1ea212cc3611a45088e07681fb821e36ca0f0c2ff0629077659383c7163d073e45888b30b8e22a20e6cc710d4605920b7c393177d05ae1ad839a81d3376c02c40b99c3a03a43138660815f02bc15980b90bc215840918f3302d5011602282da82d7178414a852f00a2041425a8dfe828b0f1c1e28b56820b34cc03040b9997a0a542f080b90b6d02be05785610abe041425a82f8820b178405785610173157c69d8e94815f0a542f08223135604a409681230dae0ae410981310bbe0a8c2dc8f330b6e0e846d984b1015e07840b583e5092a124c527810502de24ac46e87c90e92203c4a2837b028a142c05c80770ca105be0b781cd04a2093c3cd41cd97462e7c2b585cd1672201c05c87b882df1f2c40888c709ba1d2a0a2c24d049e1f2a082c85f107221c434e8524815f0a542f08223135604a409681230dae3ccc2db85b90572084c09885df0a5204140a284950926323c05788410fba1c444248835105210d40b781dc815f14a40b681cf03f6239c4698731117e01240e68095051202ba0fdc16d0a5210dc0fd88c90e42235402480950a021b3429d41fb83ba1cac37c850d0e6507760e680951b52077436280771a5e1e3a0eecda90bfe02b20e7c7ef0ffe1d5c3848801086e096430d4145894607740e787ef0ffe1fec3ab87090a560514350864d1bd5073e0e7816d0a52128c0fd88f111a61cc445f852b039a025418241fb894607ec466852b0a063a0a0fdc4a3039a07ec1424305851217ea142c16d0a52128c396871f0a560a2465e86a5076a185c04d872883f707340b685291b521b1434f8d2f0a5622f20eec5290fba1c444248845106a20a42838431039a05bc6978e80839f10dc21988f0820b0a542f08223135604a409681230dae3ccc2db84ad0962128c2dc8db307420ae410982030262177c297859d00a20a8c1828467035a133424b8495149e073c65e83b506fa04147468a46839f16e436b8f330b6e125c527849509460c141d085230cf6133425884a3148e04145448644820b05b40ee81050f8e10dc4a0837b124d041614281cf0a52113c2ea80950c2e07ec352868d0c5a104c08284e101720d0c3db467b9a5a056a322cd2313f117563a386ff0e761d14286c5cd04b22e8a227c725050a073c29480950c2e07ec352868d0c5a104c08284e101720d0c3cc41dd82da14a429586a5089e025404d87230a561a7c36286a10c9a10cc0a2850d03ba09346d4870288cf0a140e785290c8a17542338775105e1c640b78095186238a2233c3e5050a073c294843108ce1bd43b1809502de1b3a233c24d01722e8c59d81c908ce13343208cc905ba2e7c5cb8cb50d0e0c7418c85cd1da119163b2870f10761c0441345d58d3a2e8c0e486450e0e19ec3ba88630e32175405c837b0f791c1e292876d0e2620b4380c16f19311a76126824f0eee124c3b74525974617340e48641196a122c5cf8497092a21b2182c3050ea21f9c3ed87df0e0e09345d1861b0b9a10c43f484930fc10c1618285250d3a1c04406469d886e1a744028701892a06b234ec69d0eb2124c3af8dc512851a761268ba30b9a186c38584930e19186e2838077194636a2292c7f70fe21fcc3aa8493156e1fe2182c4330a561a8434f864d0d8a149418287f68a4b14340a281dd049a36a43ae416b8b6e12c42dc8db307423ccc0f0816b101e1f8c3fa875b101610ec0a2869c82d705ac3b888390e2a21a403b8e29012a32220b5c61b02d624ec3a188c309ba1f0a0b5c285039e149446287c90e9205ac12680b91c5202544ca8c308a4b051421d85250d3a1c02292c525050a073c04a869d0f2205ac367c6cf1b51186e45d88dd0f361c9c26ec16b193107863e088cf0e5e23cc3d2884711d20254283807709ba02b42e6861b11ea19342ab849303c2051447747c18dae1ff2111c22304ca0ae23dec0770a16096432846eb880e126a374c46f0c26182c6208f4b0cad1b1e2b583cb0d8d1b9e23a84cd09811b761548e868bdb093c3bd45eb8bda17aa36dc1a509411b664eb8c690d321b6219ac9d7066a102236ac35f0ab60e72364c1150265179e2bf858d17ea101c19b8a450bcd1b1e6748a248c6f24b449785cf11fd035631b80d514551aae1e98e108cf3348426986788d2f12c42f8469585fe0f24512467f8d8238bc165467d856a290233cc3ed1af519ce2b68e4c8c6f18dc3e2466f9c960e6a298c621072d0b56299853105a919b66438e4a8cbf353c1a646378c6e0384143866d01aa00ac32f8b5d1e12315c72e8b3f03620bfc4c68b5a8cbf0354069802b0cda197c1738eb3167d197e7168b311b2a15b4341866f0cbe175c59f465f9332266c16c865e8cdf0f0c1e7831705fe2d6a336c0d50056034c16e82e505c2266c4cc8b5d167e3c0459882d90cbe0f0c1e78b5b05fe198e6de8d948cbf0e6c2b4858f1c2a2d7a16cc35d06be199c161833905e60bdc310841d07c6007416c465d926a24dc2e789048c93108c746463f8d3210041f882cb0c77188455e463781aa038c5ac45ed8bda226c2e088988bdb17242e288b48bd722e444e85cf116d17a66ae8d968bcf069454b437f86aa15ac1bf45a7841607fc0cb43b7876e029225dc2e706660b0a253c24304e5)) (q (ReplayFast.packedGroup 6 0x2b605685d901e20b741128035144e3724078cde901e10bf6203840e81e3089405682fd05760b34078837500b2015c6b38005142a38ec2928a2b01ba28b2292c0d3163201a40868353019208cc2378b3c86eb03c405685e100ae359c0028245015a0bf415d8dd106ea1a0a213c0dd145503c605680f100b2109c5cf80e701c2036c53b8a1d01e628aa213c2cd044a02b407880590046015c6b38005084e34945338e5f0159109e069803512ae283c0738a171aea19e431f8a210dba287a078c023015a089417e82cd0bc2109c4b78e01150e359c50e8e3b14ee037451580f107e20fdc3324427804602b411282fd059a101c0d28d670a4a109c3328d7d0ba914961128c8b015a0bf41668e010a4a287a2f0c0590159175670089728173094405c45b7998e2fe2294c56d00ae001431c8cb518fe36ec128837481e303c45608e50884f2fd419e83371a3a101c2f34411884e1eb2207c58f0db50cd619d86211ade0be216fc0350c7d0b4619d86d5066906860d28ee4823b133c33040ad815a089401a81a1059a260c4c0863e815b27f405681a105a210bc25182250286047456a42d18342089401183f115b6260c23a84cd17ea0c4c16840ad881e2b54166822505d2322c56d81a10946050c08e82df05fa0b3411282e919162b6c32386810cee36e434286070d0e33243418d710a52062c78584110002025c055822505fa0aec0568a8f08de39a46b48a9a881f0b7c2db81a113fe0bf415d8319081e1a0a2dbc225059a35d450240ad85fa070c0e4827d043a02b430c86030bc225da207ccb508de1a7c2078b4106a619d450441a183422b72207c9ff05e228020d0c40f0baa08940d083f985ba38b20d0c1a115b6364434086770d0e1a3c34182fd057627f432685b71b7106860d082e113f9068638c82fd057606841fc82fd1b221a0c34086771b720d0418886870d1e1c7a1fcc65515ad08e60768239019906866c886830c7232d423689ff07f23a2c4f989f7021a03b47a681b706a61c3c0d0471995ca281417e82e10c8e1a0c34386810d1e19dc6dc83410e420aec6a28aec881f175456c89df081e281216fc2df15b11c461998bf48bab2b74388871913fa08942ea848100462fd456b898306221bfe1ad8d5e8c9b0b8417e8e9c8bab08941fe82e117ea17541128bf507fa1204011831d13060f24628864c8bab120401182fd0d0e1a3c4c18c510baa1bfa391c0171bb91c4656e89fd0e220b8417e86470d061a1c340868f0cee36e41a08ad70e430c4438fc1150e3d19ee23c867a8e3f11c40db8d1309520d4c2ce83c08e231c444fe471993fa2b644ef8adc8dff2b7c2d0868988e239b2112c6ff0e321a24112471993fa089438c80251e111c6651b822505fa0b7c1a8471585423cfa1ebc3d301de0d846c2839b09260f5a389c35f05f11c4617086558576195456a470f84660332386c3c506aa1b32385c3c518091c0e1788e488baf36543098c411c0d089638186ff1b2a184c6208e070e061bfc11285d714dd1c261f28e708a2f15b431c85168dff1bfc38146a18ae63c1c66d464d8baa2b7a1b8c521067d089638186ff044a175c016831305fa29ac4b389650e0e29b472e8a2505ba0f0c1b880170c9a29a41ad8d99158a11ac781464d8bae29b46ca860b0b361a842378e5686e30c4c16282c706720fbc31d42258dfe36542b686830c2632fc30585d7005a0bf415d8a6b14ce259471e8a7109a20dc453684751e1e15a42c3858114861934073822514d11bfe17e86ff146d0dc61b88a248e0f120401183ec8e072aa471889fc8e030d0479a437188de0dc463f46ff85c23a3a37ccd7d1e1e163c0d346f59be62c1a367cb471a1d1b361fd8f0f1a320b0a31fc3130af618fc174405386aa0f140298dee8d5711d457f8c3e8d4338c4515469f9d260c6234ec2dd198d1a5e1748cc68d1b3a8c6b1464d861e057432685950836354a33dc36505f1047608e86468cab3bc46c7464b85ba0c72168c2f9188a3c3a08ec68308de32d46198c7f0ae21a0433b86830c72047416845b7836e35541d3865487db0c4c23a84cd187e373c2db83ed0c95198623a8c5c86ff0cb41bf4657836e3542326c30f0ab61932329cadd1c0e2aa2326c30f1b9e30f417c433186620162325c58f0931179e0d285e7093d19162ad836c8c4f0d4c374461b88de39dc6828c2486eb18e465a8c7f1b0235546a88dbb06ea06d405c4609834e126a2dbc4cd187e0fb42db45e185be17821fcc3f91b2117fe79b82ca8bc30c643418cb50a6d177e2b38240881f0b7c20745d589a631722bdc69906260b1c16283f70c750f5e2bd8d270666007c02684fd02af199c4e4411d87ae04740ab45b7834e361a29ec2a9039114ee3048d8e8a5713ac1b645259afa0ba2291c16302c204fc29084fc8a1b01a401980208a1703ac7154501850e290a276c47705f1096e199839682fb05dc0be80208243096c09085b889c30b9418e44dd8a7a370a25aca85030a28fa11bc6970bed077e0ef864b046d0dc61b88656841f080c107819688630824218449381f61aaa233c217194909de15d8276889f0a8c7984231846231f21dbc325076d011e18580468313062432940138c62004a21ac02b1d8d10ce0158eb88863080c76b441388ba38ba1c9c1eb03550df62378d8a86e704c41cd4343812a0dca18ac12300c1) (q (ReplayFast.packedGroup 6 0xe4240802308ea35dc65c8c3f0c423c646f1840302961262061c039007609644ac8c3f06a60d7c1ae80c305fe0d42061ce630902008c5178a7d19c206c43718d4b0202275c3568a18807700ec33e80390902008c1f6803b1cde00e401d80c31cc612040118c3f06be0d747978ad9032a0d4c02182ff08ea352c08e8adf03c20f243438681199217f432c81c303620eb2061c03b0072256456b403b80721c1c01d80c701860b945d940c3818600ec01c84810046031c61f863f12b20d4c1af835d168626ec5e28d4b1b2a338467a86650c1606c401b8b11185a32740ad403b861600e4240802308ea398c01d80c305ba35dc78c8de3187e00a467686130c66052c7898cba829712cc1db86e281870bfc0148e5c807700e44ac848100460fb401d82e5180100ee01c848100460fb44ac8f2f1802010c185802919da00ec672861307ca002c66486331882051c0ec8e5d05da030c2c78ce10392068c0d882a304662fcc13940c38072120401183ed032a256412c8b9b187e0d7c0d3824110321aac12687608077338c6724039807228dc01c8b8100722aa401c80c716de009401c814b018600ea0a5c2dd05ca1b445c2403b9e7600ec4c681b118ae2e1201dcb8506163cbc01d40c385fe154a01dcccb00861b8c66c810103362cca01cc14b14ce030c01c803b05fe17a20c3c2ff0d960c5a01dc14b0a763cec5fc40398186052c06384a305e200e4061853b061e263201cc18705ca00b44f689ef1b2a338436e85af19ea184c11f800b007200ec31985fd043a09f461481471bca185c1f386c50d4a388420c844085e314ec061814b06ae26340d886c305e10d5e3618c1485e329d462c414b818619e4061853b0902008c178814b14d226340d883570796127420f8b2514e10d5e0168a6b0da20b746ca8613196e31041768b5482970bc429d80c30902008c0a583cb06ae1b0c24ece63022a303424e869a86af0d5c1e586e3139e046c08681951e5e30643258b68829714ec061814b131a0d5e0d88970829714ec06182f106ae06c460086d105ba052a1abc6e3139e049408d810d032a3cbc5b480dd0ed90bc6061853b085e0bc40ca830f06ae1b8c4c6811b021a29ec51781850c97133c06e877286af0d5c4c681b1005a015c309856d18821a0c5aa82ed06350d5e0c28ce103621b8c092811b021a1db406e8a2e85e314ec06182f1061f06c467042f1830e0b94371898d020204345ad819b81ba0d5c040414b805a04dc6768cb70c96184a061cad50a76030c0cd814b06aa0f1417f80c30a76010c1858d8f0d02196456c841f0ce61b9a0cdc2dd0da22b620a5c53b0186010c1858ad9083e1b9c16d8ad7076a30fa061c9fd0a7610bc1728187032a0c3c1e2814b1b1e002400686830d0e18341788cc917c60d54021830b0dc633646f8882d02022a6c0cd80c28ce71c0416d460986820ea2270c5c510c90c3e29d8e630902008c27083cb15ae2b7c304830e89c314ec4fe818715ae26340d88ceb09c1192e1768bbc8c8f0394774453b8a76031c5d745e985ca0d4229dc67d0902008c063853b0db6192c1e585e91afa2ec45dc86098c8e069a2f4c475137e2f145e585e9099e191c304464b862611d432584cd1b2a1844625867305ba0be41a986cc8ce719cc6ca464b8902008c0638475137e2f1417c8d950bd20d4c2b686650d062c4c626832d0c960b0a36dc53b0cfa1b6c18980c705ca061c670835119ca06c4175803719b23aac0ad8b4302020374040449d8c8e069c24e46dd9b2a198664984e08a7719f436d80c708ea19845d984cd0a760b746ca861118961c32330c3c505fe00b41728cb689970b7461d8eaa875b0e84189815b1be204040898123075a048442784cb0b92198236dc0c7149914ee1e282ff1935052e0a582e50a751a7e2c682728cfb031c55d46799c9e3652330c40d088112860d384a08cab0f245d8464d818e2e92058c03103d603dc0588dca8bb31764501430f88ea0c3c24e82f885c727ec1718acc8c8f133c2c3867c8c331864323437581be2a62063c0c706e918fe1b08c3e8c07035406d8afa80b72dd45ea8b1b17b600b40c280e100b514f667e83ec844b069c78f40c7815a031c52c405b80b6314c29e40c7844a02b401e80c719ea15f61718bd4818f08940a180c70c7e11d426686f8844b031c31f80ad059a08946ba8b74844b02b423a84cd1afa3c3c2c781a708ea1334787857d0b161c441f88224870b262c4c484fc844b271477e40c7844a0dbc1c28603015a3654307860714b2060c01e862505ba00cc06345398a72298a112c0ad06de180c1fd838516ea0dbc30184cd08ea0c4c6e783f10c9a3c3c53182f9044a18642ad8bbf066e3c5c592836c8c9b322c30c84530f61142e086850a8c333c3c5fa85398ab62b021c2c61906ea2a7c3088c4b0c1e181c0718603099a11d40568313070a0c4c26684750a710e161fd8f0f05f215a41a98385065a0b0c52c82dd187114e678782f90a722dd2323c2f91e1e14e629c8bf48c7f02b45e8440f88ea2f0c24d849f099e103a30cc0ad1635180e0568bd506ea179e0568ca714b117863c081291125176e1128bbf17e91766797818513e9175627882f88b2b176c6cd452b8ab614ac2ca45259e5e297c79781851469103e2ad859486530ca40384375815a2b1a112c475034a1baa078c3d50265) (ReplayFast.packedGroup 6 0x133423a819d0071035e0948372813b2a6c06b8a8e803300e404e8019023a11d40d08259090203940fe820700a2008c4be81d50572065c24c8b9713a2180c61f838d03c1039601c80191cc61a6401c801907ea188461f40cf914a24b200cc039003206941fa8475019e027424d849f00a216342bf80e506c61a42072ce6309f9033e07280390032069423a809d093e15fc0678d2281cb00e400c81a507ea11d46918e6306d20dac4aa8ccf080a066a067c36d06462fd2062c10d0195030e498892f0b8a23fa04ec4070071006601c8407003101a60728b96803301a40618019018a049c185803908ea04f4096812f023e010c37184b3096e0b6c1188c7d17ea089c63c8c6f16a62efc11e887302a20272062c1670616030c0678038818701a409680c30af216041858475099e373c01c83f512aa04bc08f80430dc613f462f85f50d2212f419282da818711d46e94069861600e403480c3018a156c0b78bf4819f156c2ed40c58032030c03485810af204ac09484cf1d9e046c07f803907ea11d40628d9d12aa1542061c069019e030c267830b18ce077461f8133022a043429540c380d2033c0618019007211d41078043029a169c2ae8c671cc204341b380f082c31ebc3d382470f39030e034830b08ea033c00c803907ea169c10780430aba030c0a6c6eb050a0532061c0c3021a075c06440cf80d20c2c01c829d099e125c0b0855b0d7d030e23a8dcf0b0215e466780c3019d0a76034830b0ab611d4348803907ea373c2ed858112aa31245fa4215991600e206fc71b110a1fac1a188a0818b0c2c06f40af8f5e1dcc0df879280d3006401c83f5061611d40218e6302ce014426781dd17ea0be47178c6f064613f429080af01fe04a45f98d29018a12dc03440af80722fd40b380511cc60c2c23a82f906460fd400c8c6f09fa14842678e2f006a103c0ee82150246319c057828f0dc61c8c25980c910e61f1c06d8c0c850b0ca461f421582660454089810d10e608ec0a88ba3154204846d841dd899e010c18584751be212cc16d83d507620be20b3c4750931054614287950f42092c3cb413d823e39ca075c8ad1156173c44b407f80fe3d64431403186160d141b182db09620f0200cc019007200c4185804317ea103c042815081b72a4457c87d70fa502765cb8ba318420fb2034c375153a0fb45d1401981b600e42d38d2d07ea0a7426780311cc601a40b28161092e03ac69185df013a006206dc06901d600e40188c75053a0c2c2078043099e398c01c83f5092e2fd404ec051061604a40958bf3096612dc78c84131582057454e83ed04aa2e8a034c0691ce601a401c80311cc60a742678051013a05941078c6700a20c2c0218c3f0dc612cc0dc82db1396023410a8132813b00c400f813d1c8101a60898039013a00c4731829d099e01440348c750806059c0b2849718ce389401c8051013a01a4267830b0902036c092811502420fb40ee82a107920a920eec35103b9100e00f8d8880d300c40348ae10d4d0fb632e8f231266171448043e78a66396a0eec1dd172d0e1660683cb17f10dd654e816f04ab095446d88ec84ab0dd412a824f11c50dd6465824b11ad0a7601c829d03ab081c0ea435791a2237c12388f686a717dc2d58c6283ab07f40cb81d481bf037c7394317923621bc5ce42a1862e2e5a14ec30b08ea373c1fa808081b72e8c06d835081bf0a8414e84c681b7036c06f8ae881b7039c06d8b6686a30a143cf87970f4215d43ca40e586a22b240728a8c86a3039c0708b1c862f3b841ba8ac8861f1e2c2f6877c849b16b41e885f4844b24c449685c911fd037e06f8aa483c31dcc75a87cc83bb2e6c5d183c90821066e2c6849e81871b5c70c823c80c7030c427403b8542366a01cc03916ea00ec01c864c807700e4563803b139e06c401c802d14b2015c3098cc91c05016e2df83d4807700ec01680570072018c12c802d00b614945a5858f08ea184c6648633033601441a8419b987e0d741af83531cc6010c2c780391df6070c0d886e3020204941db86ad1d62375c19c8384828b1ddc2e8876c80b700e40318525032a30fc1ae835f1cc600e45cb8225028a01446a589d700b505160d3882080c700e40318ac6818721942e28866810314e424c4063832a00e4292806314be296c0618a2901ba010c1858145099e338453281b10dc62634092811b010229720a2c19b19c1030e01c80630186297a040c3c70ed9018e01c8bd1061e093461f8353005a065401c85250616015c3058c2d00c607842678ce1047e06c4371898d0202044c092811b02420c5c0a280dd010232343b0876d05ba077424a8d10828b05145ab881d10ce125c2704317969e2fb406e876d0b961de20f0c043061615dc1ab831703c205146708861075b06c46f84317805a015c309863308ea161c18b849886af2d3c0f0c0dd03c10d4669a849880c700b402b8c3f00860c2c01c8b9701ce0d44670823f03621b8c5f980630ece1d8412584970eed0d46309863308ea069c24d831787ca24e2187c0c304990bc60218cd88187010c061424d80722f520f0cc5703371dcc0a5c1b117e5030e185830f19b100ee563803980762aa4240802300720fb401d8a37007600e45c2895905ca009472e82ff170500ee063803b149a030c01d89fc818700e4240802307da0c2c06182dd05aa))))) (q (q (q (ReplayFast.packedGroup 6 0x12ec5f98df10ac5012e676860b0cb2184c3478cbf05ce378c78c86c3068210345ec8043061a0c1c2368e891b8212942b481b10b3a1b8c17883151be2040411385f3153a0eaa009cac700a6004c52c804b174a33b43058613197e0aec5ed83d3042e11b47448eaf0ad239145a542179386271416f8bd880972964676860b174a085c029401380a6004c0258221174a2b1c676860b042f085c5e8404b93f6292c51a8d950c16085c52d827113ad004e52c8ac7174a33b43078607057600f45ba8b1b0306004c025406586b22d1403242719b2a1c243094221998e0b745ba8ac714b2024c5d2421788de388a029cc0315ae2f4c0298221042e02b401a82e112da398c186827106160c94540832307a61b6417a4325806a25b4731818b004a33b40f9823f18ae397430983c3054606c41768cf3197e17f437185690906301c08882fd0bed0c8e540804507a611bc5cd81ad0db228646b380e10c261e1c65f839109050c2e1388a690316009467681f3047e315c72e861307860a8c0d882ed19e632fc2fe86e30ad2121408883e511020bf42fb8a9c85fb0c34021853508822f3c68f42f584e20bd473f8c0485eb29fc50c802b1d7d0b861388a5105d2062c0ac82c685b318ec152c04d0c91094e0568a5105ca094a110c053032a3004110829d83562082138c2e514d1094e0568abf1e362dc2110c18b030a28ea10bc053180107ce3308cec829737dc44340798b06124c15a8ecf02cd014e5e98053015a2ec4173830d0086398c78089d31bc63ca428981670b36301c2498b9b035e2b5c5348b8315fa060c3c3814b18b1014e601805317a60b9c18680430d86378c73181f315ae01e460241f39e5210041df81df864206fe1a68203041a04440c9cd4f020901e6236830100f22fdc5348b83004a33b40c18cdd0c26182c62c837b197e13740d88bf30dc901e63318a25004a28ea029cbd3015a2ec2022c5890d3200d415a84931bbe0f4c1af835d0c4217dc204813f185e31b40b2403987d206140168634805f16fc0228053005e006464b80ad007216840958131025e1f44485874d00b6163c6bf858b071e2fd435b892103f201e44708253161100e6056804500a600bc17f83c90032064c1c78bf50d6e00e20c9c5bf07aa014e1e480190b7e011464b89310b4200bc02980ad0902008c00c8271176e01de0b386b7061a357a029c019079224c42d080ad0b3e15a42df8077194205b45618b9500a62f020b6cf43079a1ada03bc5bf00ee179461a88ff040207fc1178861037e06f4460403996e6198c561402f805e00642df8045192e00e42d08131025604bc092890b0fa21d34409821d012a0b841ea4039805e04c400c85bf008a325c1ea858b071e150c5fa819503ba083a017c019079200e42d085a30b3e149c05685bf008a325c0c985bf1c3e05b4496811d07e6048c0968c67124a202439e8861087602544f8802f150905b62df8e1f125a0474091812d060a319c404873d0852218404a8221125210dc0b6841713e217ea0c9c5bf0b1a150c03bc245125a0474135826704be048c09687bb11b223ac404873d00ee085c28381de808b011478780190b7e0a741fd84810046064c15c83d50a5a31445fa8ee701f612820c9c0ad1e1e11ac1e485bf00321bcc06180cf12621c0c2d0822d1e1e0bdc06b8bc10a8e1ada022c01907920a942d08039015a0bf42df801900b60b6415c85bb17d63d2474a85b5041607fc24c85610d4607cc203812b04b20e740c98045061a0af421c8b92854b00641e482fd054a02b42df82f5057216ec5f58f491d2a07fc24c81f304b204ac022830d17290bf618582fd0792120401185bf00320a9407d82f5057214bc2dd8beb1e923a540ff849904e63bec30f430b879216fc00c83d5054b16fc4978039054a170435d892c861316fc2a141f3880e07ca17ac5bf003238bc3608f4f0a96150c33f82f50586080c10084eb002a0ba41a683df05b500e62df89311d2a325c01c42e186de0e3c49080790d160cba16cce2f1e9e04ac77342b9826231aa152c5bf018600e601c8636853b3d2464b8f0e818f0a740638a94853b035457380d915450a160db85171a0109c673189c084b33d242da856105f1089618680430b420bfc1e48681044a12ac32c81b1081a1b8c1d782da84a339645b042478a2e1ad2113ce5506b22d32060c0c116a10896186804307920c1c2d086870d0212ac3478659081a196c16d82ef0c11014e0738052842b06dc2388e070c7a12a2107c8511e5621da103ca9d07aa030a0fec0ad0ca90476112811d0ba6172c4a4411d844a242c2e38906819b03b406640f1953a0f5411240c7965a0374580404586ae03c201cc5bb0b6a07fc2738544803300e402284cd08ea0fc418980190902031c08e8dcf0a7a18620f0c2f31e71077679784b483ab0b842be419d861210c20cdc50f08cd062621f8540805f140c0c44013805e004a0c7c045098905be0228d0a82cf0b9c16c414d8456065a09ec0251ad5047601189b2810b1c8c042837081e324243d7825111c903963918dcc808b00641748214803300e4240801901ca09c4185841f0dce155c2668475193e373c1fe83f5008a10c42d6816908ca340c2888d2d0a9e13f2022c4cd061611d420f8c9f0dce373c1fe89cf07ea366c2ca84430bba3aa41a9818f02d20d1c02240e58032) (ReplayFast.packedGroup 6 0x18441778ed882b30e4c139415586aa0df20a5c7cf025624ba087c10f1d79052615982af042104f60568bb88207122416540f585a61302072c0ad176d02fe0568bb28137391406a409785fe0f146f98663160502561398275034a07da048c56704e5014e16e840d1e31009e0d58c2304e9004e0298027002601e60568bb480e730241728a6c80a701cc04889d31e02009c0298a0515ee2abc54983d300f2060c5cf81af017d014e03980910026009c4ea805313a63c0417382ff1cc60c343688de302ce0be4289846b0b360254331831b166a2c1c7328682812b274c78083c318222cac6078b5f00f210d40d786ee8123009c56d8013004e014c17f8a6d02be3022044c26b019101ce0098053004e03d403982ff15b6198c0448f011479022609e831a80e7009c009807301ea014c17f831b0d061a1c2b68cc902b2010c1868b9f1c122814578818b035a070c1d688a880e7010c1868e63048a03d4009802713aa014c17f831b0d061a1c2b68cc9012201cc01980f7012a07ac04481591bc60b6c1aa82dd012e06c404d817f0385026e0bd8033039a06ec4e5868d057a039204ac19502aa2184097812502621c5c3f28851012a087430e8eca8123004c02982ff01ea0c6c34086590d0e1a3c66486830c7215b4122802715b6198c081803502b2024416e809a82071bd45c6409b86aa0bfc18d86810cb21a1c3478cc90d0618e42b68043061a052c16d840d1cce025c0d881c5043605241d48187013609fc6d0866b0c52040c0b0805915b5058671380dd1525052614081491b45025e17f831b0d0e1a3c021830d05b6103473382f5062a37c437188ff12462304080827d043a0ab404b81b3030e137c335414b86aa010c1a085131c860ea40108101026a1b8c61b814a81230bfc78c8f11012105665728ced14ed02466f1834105fe0d540488e430752052e0d8814a82ab3cbc6ea8a8282970a340e2821b1b4205263358cb10b4a155423940f58026009c02980c1878a2fea04ec0ad1575011616e8cc71429009e013804515bd012e1f48149188501160098027015a014c5388bb905fe33b401280450c26289465f868f153a27ac17382170da2304a022c0251cba0b9460640278026014c013804513fa02b455d804b05ce2aa404e818307a601e44e981af0a022a3c05fc82103b6052a04ec2ff15522b540c183c51bde1a1c3408cc90cb2070c0d880919bc63a94371404b832a012c14e4045815a011404880bf07a6293451b82e71b2a184c3058cbf0d1e027205fc0ad05fe00ac3318a25146628e400383551a921b0c51f4091808a02b417f8ced004a184c3058e5d144a32fc664868f05ba0f0c048809d16de3814151853f017e279c5db40bf936e26e41eb81ab167e1bbc73d409d80f206bc3778e630d863c541868de3042e059c28982f90b3611ac128409185fe009451283c50786397416e8ced0c26332465f80ad175e2e040c181c30362278c3618f190dc62ff4210811302223a242b48188808b01145358039146d01160ca82ff1e5e00944108e5d144a06bc16e82e507860f1404885b701f6162407a8b2901aa1dca013c0270026014c0568f01157602b452682ff004a0fe472e402b878a299a013c01300a6009c0568abb015a0bfc52680251cba371c5d940278026014c05f802b13fa00ac02283d305fe39bc18c86850c0e1a1c66486830c1a14044c1898115b21b640c58a8f0386009c0d8804f00120c3437182f10202027469b8a9a80570bfc0aa83d312ca259c36c8a151ace00ac060415599da0094060c6131cba32fc16e8e79073102fe009805305fe02fc1e1831b018205644ff8ae303161a1c66481550385056617f83c306361a0c1aa86391aaa00446a88155824a2c5a060c2ff06361a0c2b68d6700b2030402b40bf802602fc02940c1800e14a205fc2ff018202fc56a40c185fe024405fc3c506aa37bc3798e9281230bfc53380251bfa3972032cd951ace2c12025cf2f0bb1004e5eb8271009602440098acd157227ec171818b05d205641cc4013809609c40098091017e014c0608e3b00c90306676860f0c0e03045d682a717e103061e980c119520cec174822112260e6448a81590746062c401810d17cd03066768613197e00d473c82ca817f02fc0228bad17e2329c53240458b060ad41e98ecf008902465638053009609c40098091018229944b1896107a61b64032ca13172e03840d6878701de019451440c1809609c4009809117b600d44b68e63004a2e5c1e986d902aa0b8459081b101c22e5c0d680c101de1e1a0aac043061a2e5c62b81b105e22fcc3018d0c817f25f4569897f0089024601a8e6312da01145ed401394b22b1c029804b04e22f540c5801301222e5c11f8ced18ae0a8c30581b1185a0c2c5cb830d00861b8c1788bf30202089c1508b4d0f0e1dcc05f815504660582185cced0c2632fc29b409194b22f540488ac685eb010c1868df10dc6047c39e409180860c3411f8ced18ae0a8c30981b1197e37c437182f117e6044c5ed8c7f0ad217dc2f98091185e2fac13940918bee17cc61785ab094d0226289808901210b86566830d0dc60bc40808be684e3012c2928195053908866e38bd480972b1c009805314b2012c67686130d1e32fc1738de30d863ca45ec8217861a398c0b382f905ce3c6420e840d0086351c6e083e50362)) (q (ReplayFast.packedGroup 6 0x399c57a402f800e010c0178669131a06c409b8c08827f09441b282a4826f315c56d402f931a06c40038043061a00bc1a0835b038201cc14684d5018e0be44d6855f01663c9c0de847f040213a41ed8204805f001c4c681b1005e3c0403980c7060202cc0c58e7c818f2bd462b8c1c816739fc578402f931a001c0d5802f051a13547978820805f001c0d5898d05ce3c6421081bd1e8e02cc01782e71bc60d1478c84d7089a11141e88293079a0b0a059c2a7005f2e1c4104007841a0064021830d1cc6008c00380a117ea3c04006c00d066e0cf40408d1d18e204fc17c82db199e067a006c019006a3c045fa84070142010c1868e631e6e00340ef82da801b31c40b9842902ca058c1008521034a07d2003c20d00460bd4003801900860c34731800d0166076c01740b385e6305c7478ae6801b0064021830d1cc60c04006802f805e314419c833305f218841c3838907160fcc16a8499034e37b403882db0d5e0edc0994071861a398c62882f906c20ce4310835107c2025421280710dc6080c662402f832a3cbc021830d012e3c6416d802f0dc62fcc6f883b7072d00be28980191a9e0d34275835d05f202cc16080c707860f4c19184d90a8621ac01740c7872a1234248882081670b2c6ad8020812f398c18683510032010c1f08097002e02543718bf31be20d0c2c286d5073e2f341ae83b709b2162c0d38d4b1a35025600c8f271b6a1ac40bd84e902de06f414b81a703fe0a442c780fb0129025e021830d1cc60b5c165848f0d622fca006c3011bfa3a3c1af81371555001e17a820d0046001c1b781951e5e0064006870b012e06c41ab409780860c345f982f11be2031c3b6400d86de0064021830d001a0cdc0408c7105b6197c1704081867a0cdc00c803305ae0af4021850d010100360198043061a398c53183f3001a0b6c289817905c10036531803307c21ac40108bf31be201ac006400785ea08340118006801b352c2ad8376800f0c0479780190166025c6c8800d0d0611c470080070c72363410b409785ca39bc04b8c00801b0c047978d910d061a0434286390c0e013c0068e011a8a085a059c36f003200cc16b82dd1b221a1c342868f0c0e37ec00c803305ae0c04021830d06d20af419b833d010202cc1784081861a398c68e82f90032010c047819f06da13c42a482db0ab615840408db709b237c418a85f086d300cc021830d0dbe067c78882da833f067c17042f5841a008c0dfc6b705ce378c19080191cc60c340df428397ea101c186867b0086398c17a420d8032008c4c681b1050602842038bf519163c0416e828d04190d7e1808e8f15c6062c4f2420d86be083456e429d806a010c7318251053a2b021afc03500860c341808d910d061a1c31c868f1cce103416d8345010a350c010428380460a0c4c681b100320d5e56e8971171109c61738f431e32378c0bd82711e8e06f2141c3470506279c5c043478032398c03b83468507263400c82830d0618e428b865285070dbc18081b1061a19ec00c80431cc60a0c6c88bc705ba0f0c78c8de3081a05ec1a281bd17fe3d144d68291058635341e685f10d7a2e2a1a9c30106a63802060c0c118050d4e16e8f3c845302b400c8bb6841b315c605402b845200aa0c9cced0ada1a0c3098cbf198e275c16e83e51b250286731830d00861a6401a8d2517ea1c446288d1505f23adc5b28203041a02840c943519e82331a1a3c043061a26341ad82f91e4e0b6c1a28e6318a22ffc68e83810b16391c26c84a086870c3417886e30222049408d8071072d0d064c682e71e3210840de829f03810cbe0d88052865703ec71f43299436186c506402b805629ca192c5df1d221a42081c35b02ba0c4c0ad8ce7003600540208b0f058a0b2c67682e90892115c333861309860cac65f83b302050afe1808c1a80e3010c1998071069a008415f8de286470b740128cb6861739dc55642f59e42148c638854e80a7184c2b6868f0d063a9c0298d9085e70b94605402f95d600bc57942d585aa19ba177c39d1df20f9c31042d587360e7c179866d057a0b52152c88f08120cf41528ac085c7146453142e1861a010c3718bf30222047c13e409183ca023419b833d158228442ad8090854f00cc1738445058d05d66a7830d0086398c0de820102f605d214ec0851d6d0a362d38a5283df11e468e824303de1a7a13ec0330a2613e41a6419f861a010c7318d4f033e0be42788db51dde0b6a0cfc03308f211dc7938ac105b62fd428981799ab200820bac2db0a2605e2087c3d1021d032e186804319b204340768d4f0166032c6da86b102f60a5c06480170bfd032e186804305b6144c1a68369019502ce285850d02ea0a5a047c0b30066067c1008203011e09f2140cd81145508a61e28a6882831594114408f8066144c1a6802109ee0cdc0a081e9011d09f616d842907be1752138c2e70d6e0fec6a6846884d719ec28284ed1581094619b8d3884670bfc0af42298ace0be2113c5bf09a2004a10ec48b090e0f941778b910591085e5778e071559009e15a80fb0b120f4c7228b15004d08566ab8c1e804f009c0d585f1045209e20fbc0e700b2184c3088cbf1896039c74f8f050d41076e17f8c04839b2a2c2898ae0838b168410a41b389b6006426c41af815a2dba0c4cb630c25061e1e4831a82c3038c2b58a9f0866) (q (ReplayFast.packedGroup 6 0x1a64440896d06660b64605400999da183c303860b185a184c31980251cba0bfc17580031e5e2e1462c8ce5000206c400580090dc626340a3810116d201d459740858006001c040c48109aa035a035c04700ca01ac01a896d000e33b42b68683063a009472e8ce90ad2184c66482ff1d7e000c1c28c0b010230544c68cef006102060038003008e01940128ebf19da15b43418c0b063a0e14035803512da3974674856905fe0bb466d8b9d180201c615a803080d733b430786070c1630b40128e5d05fe0c340018f2f170a316431281b100121b8c4c682f10202305405e8b688063398c021898d022a29042d683d10cea333401883bb027e0d946a6888e808f398c16e804700d6020401a896d0af601c2040c043008e01ac16e8de3061a000c7978b8518b206c4371898d00f32fcc6f8811100ef0d341db825a80e3001c67682dd00060b5c179832f1319011e0358047006a001c6768613197e0b745a48c3280d7000c737404785ba000c00384811e5e065478c8e63061a010c06b81ab00a213540d984b30962209425180470b7e1b8c178881517e60c541458113198a1d8440d8213062e0914156866b19623d546d788190a9a090a032c00315b1012e34286070d0618bc0c58029009500b605f8003815a000c01686c3157500b600180ad15763c04001802c80a705ec43f402d95ba279c554400d986631fc28486571cce04e403240038006001c01280570ada1a0c016842f015a120400681fd002604f42688bb7036e014a006c0ad19a20c6a001c06b001a100401a802d022a000c1e78699077236641658ea113f20c84104804c800701ac0068401006a001c01280570ada1a0c01680ad09020b1c16e831900060c7467483c30ad23b0c5d780070d8e2ee2035c00d080200d4016802500ae15b434180e51b220b74163400d801a00b4003811501ca01ac1ad81c10772366425f846b1d56040c01f84fa80d7045401280ad035e25c40d88baf0d8e2ee426886ce801b00b4006405392e201aa006c00701760f94006402d9e0200b403882e71bc63c64361800719da15b4341802509020d5c60281b10d2a37bc371801317fa111425d80a4805b01c41738f19081a1b0c0038ced0ada1a0c309868f197e1204180846d00a63a245e384a5036215a41e1859d0b861b8c0098123005901c6003898d0362014c780898d03621b0c1ab406b817633b43098cbf1d1214243478cc9015a3a9c0e1818100c9014e0298cec80cb06a420a402d9d92135a011c301044a061a003c0ad0046001c526400380063a3a011c00700f2001c1148301015a001c0118c8b05ba3a3c55d4023815a279c5b7400d815a2dbc18089710362132c74740078046001c536802d00ca0c3402180191e022fd40508e63001901961868043005a322c16e80191e0200d45fa84070142398c4c6867b051a0a741418f37034a36d416d834509fa0f34042852115c20a5c74c805f01a227f443980ff02ea05441808a48805b00b4032834700d6163c731807700860c3407d80810dc637c41cd8bcd076e01c416d40818032010c1868d4f012a0b6c49e834c80d7398c0168077068e010c186806b05e20d8417c8f2705b6144c2cd406b834e00b40328e6300ee0d1c021830d00d63c64038809680d7006416e806b03622fcc6f8848f02de31446c1406b82c605e2032c30d1cc60d42016c0f102da02d4016802b0032032c4fe80650ada1a0c18d82ff14d1019602c842700c900b605a80f102da006401982d705ba032c03581b1005901ae00c8043061a032c04780f7006600ac73186e305c20c546f88113023e331416d817702fa02040358a63011a07bc6a58c2f05f2156c2b085f107da29c2016c163005902d6078801902da26340d88163026e059c16e802d131a0064021830d1cc60d9c71a81171e4e38e411182db002e0c9c14b8bff1a3a02d4165858d021e145426c829b14e20ae41de4137803205b44c681b102c60c3433d80f11cc609446fa8f4505ba00b60168a0313ea061473e402d81d239740168a2281e305b400c830d034e04dc01580f102e61b8c1788125023621cc3c240f18056069c0ca801900860c3401982d705ba03c40d886e31be2048c0bdcd3d112d04de0b68019131a04dc0b9c1b102ce0b7407841679e321ac40b340f182c605cc078800514f2291c4f24137803205b44c681b102c60c3433d8e6304d609447a2836705ba04da0b6c01905ce3c642108de31e861adc6a68321008606fc0b6833f131a14840de82971d3209c44d684d314e205ec139812b1dd60fb20bdc1a70bd505e64fe8175941603a20b9c0f11cba27fa0b3c2c31e6e36d20b1c301140e28fc0ee8c58826f03c44ff8a2d01d103c618c8e7d0d0628c42b68e090bb101ce1238352805f3a1425f4007800e00bc03980430cd203c4604411d806a1a64021830d1cc612cc25782db05f2144c75b862081e32b6c1198c028183004c2df83d501e2366c31b40b38026016c4304073800e00bc021830d0182135400985bf04b2035c01a867f00e6031c14680b2818f37c418a811c816713540098023036205d406382910166062c10740d783563cbc0ca88208183001c1868e6300460b9c78c841d0182331c716816705f206ac23f856509ce156406b8891173e07e444540c1800e00bc1738f19081a0afc060831b0d061a1c2b6868f19da) (ReplayFast.packedGroup 6 0x26c06b80110622068402c8bf50dfe001c0258025036e2fd41968c8b05ba101c01a851700ae1814309860b0c1e310452a8c370016003c09a804f02fe3c840b281a503b205340738ec1010604e44ed809c8343175c04d40e199da012a008c0b301ae045c087809b0096070c2038bf5036e00440038d2518a2068404e814d01c22764309860b18823b040df4011804a0c1c1aa8d1700ae00442fc41c38136175c02c41c181f2275c6638d7f05d20c3424741bf82723aec6d541bd87d200ba0dac01901ad06be1e3892e8353384c34941a389d613ca0cfc19d08f605ea0cec36105f103d61da80f48327191417c409f8696027c48e418784ba0a3a0c2c47d08f62b04165411d80a204720c0c019044d05f617b81e082f70ce431d4179806a15ea0bbce2f0d8222020bacead029905ce1b5823882df06741084001800208820b6c001054101a6000806882cf00042924163800239520afc0010511054600089d0829b00045cb4147800225f209fc00115a104f60008ace827300045a54137800226ca08cc00113c1045e00089c282230004569410f80022712081c00117dd03f60008b7a81e300045d540e980022fa2072c0011645035e0008bd681a3000456440cb80022f82060c001138d02fe0008bde817b00045f240b980022f7205ac001159502ce0008bd2815b000458f40ab80022c72052c001151902860008b26813b000458d409b80022f6204bc00117b502560008afa812300044cb408f80022d32042c00117a902060008b6c80ef00045d4407580022ae2039c001174d01c60008ba480d700044da406580022eb202cc00116e9012e0008a58808f00045bc404580022dfa018c00116ed00be0008aa6805b00045be402b8002267a013c0011341008e0008acc801300044bf400780022f42002c001158d000e07e82d0800300040568a4d000a0bfc0008a690006019400440038002299c00080230056001408a83c30086002417d8003131a00bc1dd8349077a0d8c0dc86c31cc60574176800719b60f2c4b28a4314d629c40a48d6d146e04fc44783cd0061008e00282ff000229a40008a67000a0bb40048003000e0004361898d0362008c0718d6719823154535856d087a3932011c0030002009c76e8022804f00040038033006a0ca2011c00505da0bac0018331000d00160568001149a000c0008007005a0f0c0138023000a184c2b68cbf0d0631fc18c856901360112002c36f0006001c0008d6700ae011400283190d0618e465a8d6708de3604023402380060024016802700ca001c240802300260144361800101d2016416e86131e3232fc2598a6b1866012c1f48699146d019608a835b0da612fc4c64027805a00040158a67000626340d88009005a001c00083cb004e29c402c86270ce9011e0e581a318fe06d405c402d800e000c18d86830ada18e4004800105020c4c17881b1039500260568001149a00240398002804f000406e80e31db5008e00083c914d100260008a6e800727f4000c0010006001c174802d03160b940048ced02be315c672861305da0bec17f81b1006e32fc242806107ca0454163803504a5002604e8001800200240238023004e00d434c896d009606c462b82e5031639d473e404b9cc60c3402186e3024a044408d80771bae188431d8396804f011c00482e50316001c01381b118ae070c73e864105fe18e41854027800e12040008003004606ac0ca80090316035c0d98027061a010c178831517e60c9440d8761103209241434023808e0c34021800905ca062c00180070902135400985bf04b2008c01a867f018e06c402581c70c8233242b6868719da3bd418c404b80860c3406382a3051a083a011c0070902000c26a8013061a010c0c5819500ca06c462b80070902000c26a801305ca3bd418c804b155a008c558406590ee0c546f888510b962182023c001061a010c0048003000e2634023802f0381011e1868043131a0d6c17c8f2705b60d14731848109aa020401a869912da0a340e0829f0abe06f4204820104090006186804300120b940c58003000e1204000802518ae33b411f815f1e3607cc0d8861305460bb417f8ce907861b8c4c68cbf0bfa12142b485d102222a741f2801309aa2e0c44082fd046e17c416d83b71979000600482e500ca011c038806b063a1a0c34386850c1a33243038ad50012062c0e181c9054600d44b681cd1cc606c43718cc50222044c0808043061a2fcc178800905ca062c00080ab000e120403a8a8f17762a6a03ac035039a25b4731830d008609f4201868d03d2378c6eb82bd0122385a038cad5131a06c40238065006a25b400482e50316001c73e81c305da190465a8257090e2d042b48adf00e22aca023c30d008600240c58003000e120426a804700d6004c05985bf0b4e31842dd80c1029a05c40634047931a00240d8804680cb0024042806500ea01ae0358ad480eb00241728007063a012c554406b878a2b5a032c4a30006065473182e50316001c24083a1131a04640d881b901ae06ac02f8051036612dc2598e7d03861f642df8825033a0bb432085a90562084465a86e11036084c61284870c022aac2b98da4808f0b940c58e7d06022b72004c003000e0c34731804700d601940128ced0326397475f86130ada0bb46748cbf0d0615a4242831d07ca0f0c7228009006a)))) (q (q (ReplayFast.packedGroup 6 0x1ac4eb833b01e600ac0e080f918ee055c3b08ddf03920904073814c8057002403581ab1df6069a004c0090096003c0058019044e021465380048013002400782bb0016024400380b301f60c0c0aa402799be012a004c009059a38ea004c045009600f41668cc705ba009c004807b198e00cc07c800f05d2027c0154009809633d4004402b93ae0ffc1f7833b01f218841ce8cff01ae0172013c091008a275c1f2803301f2012c00782cd004e00ac0178ca701762e1401683ef07fe0c4c04f8334808b00140228167009600f40ea8ce4808b024400584810066003c113804507ca001c02c804b007a003c6ca8611189633d416e809701660dfc16440458096022c0188045031233b2045c04b030636543098633009600946b940638116018a046c08d01ea1d3c2e8873881eb170c2e5873681cf092440c40dd87da03742e685c70ba6244206ec0dd0b9617444a640dd921a170c48740d58ec21e0402486f6818b22dc45c85cd115d03060b180b906b2023a053c5bd0abe1c4a050c0e5014202b47a880aa814718dc05185d10b9a241a051c9090ba6251a049c56f0ad62e7a044c25f011102460da800a811b1d0439f85c50e6901ee0eb81d11bc101960a0824280bb156c62340378ad60df200fc07500e607dc078400f8016007c007801b006e017403280d306ce04ac062406580ca16cc08a800f003616c403d805d006e007c069407b86ce3bb2032c115001e00fc0218cfb17910176007803f0086045434d8cf9014500de188805d05f211ec00c8d3f009605740078043002a01ec01b813d028e06141f2840109c600ba01bc00f002a010c00f815d0032017469f831105f211ec03d86750096276c01b8025011a06141f28401012601946768cf50c26001c5b180fc811b02444ea80c102320374046407b80960ba41628ac1028e04dc653815080bb0d8c17b815d001e007400a805d021e045c33382cb058e2b0403d83e281470f446bc405d801e01040218665085601740c7408d88de334a00fc3b9079e25641ad800f007e010c08a834f13f213ac19586b90729003e08a8eab001e0d6c25f86d2801f003c00f89db0146021e002800701ba04e203dc42308360ba200fc00f006633544ed815d022a006475581b9031a0c4434d83d10b5a0d8c75083bb139636fc0b6801f00f62b0405382c7010e10b406a85ee810f00cc08a869b06c60f442d683bb1d4233540ae8ac1014e00640c68eab0372272c6df81ad029a0bdc18889db011a2c94746819502ce20643b08823049e092c09480871105029e15e83dd07b2029c6b2407b94c6223c3338038803f31cc1718598801f045400c8311003e01ec069869b07a216b417b83bb1a9a003c2f184c101aa0b0c1628035088d035617b845101ea0ba2007c07b022a0c440ae801f011a034c1e885ad07763534118869b06c614b4007801901aa03fc0948a4100a213444478c2f04dd03561e886c9056a05340d6831f061d034e00780a2817b14442c8407b803e003c03d80a38146025a03dc0bd003e003c0ae811500321a6c1e883631d420f3403d824d00a21344447803880f70ad40968129192a06b43bd86f70f0601ec04e40bd803e003c08a80191d5606e40c680bd07a216b46668ea10bde0a8c15b82b500a212cc268816f035a0ba400085e0817b025c00f800f014706d400280070ad6039a00fc15d00323aac0dc8115031a074c1b38a611dda01b469f8017003e01bc6a0813501aa034c03481fb014606ac13084c9081205941178169036602f425f8c6a817b02f405080e30221028e0c681151d5606e40ae81d306ce3bb40368d3f026a035403480d31a8201bc00f8a61003204ec13c859109d2146428881ed0146055e0d9819502ce2082051c115031a05741b38eed1d5606c418886c301460f04754817f00b23164002413b83ce078c27e804d02ae00e209ac129029208f40fd40d586ce34fc0e98eab022a06340ae8eed00da3504530801901aa04ac25f8bc881ab084c1b38eed00de007c00b806d016e0e840fd823d01aa06ac13084c9081205941178169012e041e0d98ed50f9d0356122877f0ea609fc083862b0c5a193c3388da101aa164428e83cd0a221dec3c187890336174c37b812f0f0903563bf82790f16340c2e78788801f057c06a800f01550486002802500ae18446258007070604e2049c2dd021e025c02c8005022e060c6768c590c2618440d88cbf1992312c75581c900360054154814d1c7204e40498007161e0caa049c1b501f6037410e406580ca0444049804481f7025c2b581b48117022c2e885cb10f9039e66b8c7e81af0c4c005409b808e0204016835504ed025614f8120811b386c121829900c101fe03f840b00c5022e42b85c310a901ae731806a81070c1c0e24039801606d402c800500720212033c0190015013e2e889188053022c04680671da5004626a8012801f038c06e8094801b060c01486070c623582005c0050136003c005800d08da0f3c025802519da33743098569188205ac72280fb02ea04e2006c00f0386026c003814308da012c0128ced19ba08d430985710ad632fc6648c411a8e06dc32b82851b56086c62b813b04f632ba005c09b01660c1c0e18143001e012c67686130c1632fc3478c410cee351c1f2839905ba06dc32b868918ae1ba400583a7059e0032007c117021e) (ReplayFast.packedGroup 6 0xb0c003822f0b7e151a011c01b010e030402a86111896017401180cb1dc603a2011c003010e03040b0807301720aec18182148043001c2df80210046118c230801d0145008e00380210b7e066401e4021800e16fc02481b3007a116c6568515004204f401183bf037a24fa01ec5bf036600f422780a30786013a018c0310145013e00180090b7e00840a5801b010d01262df8021002a00fc00e892e807f000c068800f016a0d5409e80210b7e135c368807505760c0c1be403d800e05fc018802d0042005448140318b7e0072016c1c90c8215b4070401d8006003c1ea4009801e00b40044011845e32b40cb84e7041616e2004c0070b7e003c0048c8301ba38940084009800601140a68009002a012c154800702fe02644ec40158006003c05a83c701a10026001814d0552011400080070f5a09540f8831f01d5001e00185bf0012003c025800b07aa2a7400c801501ba028c25b8053000e06b400dc10d001e03b400d40078006002c00385bf01f6048200ac003001e16fc54e83d50012048c094801d036600540678045010e006e019801a803b000c09481230b7e002c00c8001003a001c018826504ba06ac03280c908021c8a018c0030016006400785bf153a0f5402280930f7d00760018129001e16fc54e83d5003a01143c2401d800604a4091800f0b7e2a741ea80010012019445588ad00661704062801b990616d42dc80c900361c5200ac5bf0366002400a812b0262041a00ac009014604a442d40138026041a004c0090246000c004805f0b7e012c08f81250236043404380af0366117400a801d009205143b4401d8e0a1bec2e886fc802b1ed43d585d10f650026033800900160054189800f0b7e025200ac00b0b7e003c004815b002a00c4020803f045a0a5464040158006056c00e80150036320c000852d00a206cc22e84b1095a11541f182c90a2a3b3403240318016056c00d85bf0012003c641803d025600c4027403d8006032404380ae8063000c0078031004202d40d780d08063000c02581830316002c0ad801d002a003c6768611189600c401580fd019603a408180e30c8e1004057826d029900c600185bf001e2a7442e80068013003c004800a805f000c0178ced0c2618546648e05013600c2004c0030b7e002410380030012012c18980010a5a08b40988129025a01640228087055e25e401981051a82042c036803d019235340c38d3110420de40c1803080b304a409880590013006402585bf00a206cc22e8455001204a4096822d00c203540d5854719ed0186001822d062600042968045010e0abc0828d4100da00f46a682c28013000c2df801907aa000c2df81b308ba0024099806307d6060c67b803103560de2004c1270256018c004808c80b716fc26b80598f761f3c2e187d080130124004404f80d22182004c04f11f6002447e404f809e245c2e5891e809f17140274057800613942778590807304f405a81a91a1100b6001805a804f00040324021800603442b5813c802704ac05140118022030c2e885cb12950046061890b0b862422004c5c311f1000e00580030012010c02c400980060164001803519aa0c4c0088699001e012c0338e631e0204740bc80130b7e05dc04a80090a260b4c75b80210072015c23582cb029e054c45888b3104200142e0818b004e040a004ce630626002401684b9195500460018699006a01dc021830d1cc625b45f980611be2004401680570a61004603b86e30226000c780830d00861a64007806709aa00440538309018d01de00180598016045c08782de8007012c007809100160034059810f000a01640018ced0306316409c860b0362273408086e308de395c0384061801e01e4030402f822202d409f8083005d01be0b8819680d7114c22582c680d321442e8887480cb034c005405d8002028202bc31302f5000e4ae8002809b04340664045800201a201ec03f015100e618984c0806704340b9402d8086375a015c00101c900a600080ac803f0004055401780020292006c00101390026021830d05b5000e189859b01de0d840cf819d002e01bc165839d08f60172000c00900e20004361800a8003002c189800900d600cc000896d003e00340dd81b91396000c0328e690071000e004806b000200cc4b68003001600340dc81bb1396007c07b8029066e0cf4508804d0626003c033850b0326188c2b0802b056a0acc0a481b3153a0f540cb80b10026059c03f402b82b209d2006c01f01ee00cc000896d0086000c0058313001e002403582e105e21b8c18a8a8b0226047c662802903ca003200fc0330002010c005831300ce0024035814d035a007c17886e3062a2fcc11d8109007225b400781cd03d2331200fc04b000a06c462b8084800300cc033800500960094001800900ee03c417480010316015c11f801f0d663854309860f0546053404085691882181c07b81eb0c4a3a5c139400d867a0cdc0268065032609ca001c0670d2e0034004806b0006059a006c00900d60034019896d00562e140e08002805700cc4b6800d001201ac0e08003005600ba001c30d067603e436a803312da275c021869900061b641fb83d30b260bba015c04b006625b4021830d001201ac6768c570c2606c46648df10db200aa006c04b00661a7400683e513ad00360a1896d001a190c015c1950012)) (q (ReplayFast.packedGroup 4 0x25e400d810d0b2202f427f851b0a3a002400982b301120abc082806d1a81004e00987ed113a22dc453888d0ba6087c354812f0e39004e00780070ad2005415585c90de2228c0098888802b003c00385690dda220c44c88950432004e03e86510056005c014835519e600da004c78d00121e2409885c90efd004600185bf004d0026004878d0ea61e1400a83a50b96011c0c1802c8013001c2df8123024a046c01d877f0f0a172c3c640078b7e001c00482a30456003c025812300220644020817102b61b8c01740118012048c003822b0022065c037804102b6002a008c0350026002c0018011001204a4098801d01b6021c01985bf001e001c01081cf030e0134035817c8043019c00482a3000e05fc230802d007d0076001800900220abc09481310246003c003822b0b7e14bc74a876b00360c4c27a8087020a12dc42d40138802001c01a8463058d004600185bf00ce000400481290262048c003822b060a3a6c68380450322065c14a805b01b610040ad831f035a36b2004c067000600842df801d03660024003800f003600440438012804316fc00e81b3000e3184635401d8b7e008400480070062135c230845f0da200f41968023003a0372011c0030096009400785bf004500f6003803108b2118416140318b7e001c018845b08c6) (q (ReplayFast.packedGroup 3 0x342f38072801b1b8c0d88c5700950026001801f001e02e4080810d139a023a003c04b000e02146538070800f010c005831319da182c616800d010a315c0d886e319b204045dd81388003000c00385bf0002019c2cb40018006001c2b485bf048a002403380570002003c0258011028e034400b8039010e0364019801b021a02f42c884ff0a361474698801304c60132008c04b000e15a40128e150006019c00780070ad2032c01580e901c6147c54f400180060004003826904ce16fc03381a30012050c0078123026204b454e83cd01bd0026001800b00960c4c12280070b7e003c00c80570356004405b80ed0066) (ReplayFast.packedGroup 0 0x14000800f0006002c0c080968007000c00380bf0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20225 : (runProg 6 (evenMask 217) (s20225,get4 s20225 0) p20225).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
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
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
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
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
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
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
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
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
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
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h22 h24 h38 h44 h56 h71 h72 h80 h85 h98 h102 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u70 := (R u80 (R u72 (R u71 Z381 71) 72) 80)
  have u68 := (R u80 (R u72 (R u71 Z384 71) 72) 80)
  have u88 := (R u80 (R u72 (R u71 Z387 71) 72) 80)
  have u104 := (R u80 (R u72 (R u71 Z388 71) 72) 80)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s20225 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5256,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z1380 91),(R (R Z6726 u68 68) u70 70),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u98 Z2583 98),(R (R Z7823 u44 44) u108 108),(R u98 Z2583 98),(R u98 Z2583 98)⟩,Z3339⟩,⟨⟨Z481,(R Z5431 u22 22),Z481,Z481⟩,⟨(R u27 Z1560 27),(R Z6877 u68 68),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2753,Z3689⟩,⟨⟨Z724,Z5735,Z724,Z724⟩,⟨(R u37 Z1961 37),Z7186,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 Z2947 57),Z4916⟩,⟨⟨(R u24 Z995 24),(R (R (R Z6074 u44 44) u70 70) u108 108),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z2351 u38 38),(R (R Z7546 u44 44) u108 108),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3195,(R Z5092 u22 22)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z5323 u22 22) u56 56),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u27 Z1404 27),(R Z6763 u68 68),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2630,Z3441⟩,⟨⟨(R u91 Z550 91),(R Z5474 u22 22),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1598 91),(R Z6928 u70 70),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2805 u102 102),Z3786⟩,⟨⟨(R u80 Z810 80),(R Z5813 u56 56),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u121 Z2093 121),(R Z7268 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2982 121),Z4979⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R Z6372 u104 104),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨Z2382,(R (R Z7716 u44 44) u108 108),Z2382,Z2382⟩,Z3219,Z5125⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5353,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1498 u85 85),(R Z6830 u68 68),(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R Z2672 u56 56),Z3546⟩,⟨⟨(R Z643 u5 5),(R Z5568 u56 56),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u98 Z1754 98),(R Z7006 u70 70),(R u98 Z1754 98),(R u98 Z1754 98)⟩,Z2853,Z3835⟩,⟨⟨(R Z878 u85 85),Z5860,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z2170,Z7364,Z2170,Z2170⟩,Z3096,Z5041⟩,⟨⟨(R (R u24 (R Z1223 u22 22) 24) u56 56),Z6596,(R (R u24 (R Z1223 u22 22) 24) u56 56),(R (R u24 (R Z1223 u22 22) 24) u56 56)⟩,⟨Z2434,Z7785,Z2434,Z2434⟩,Z3265,Z5177⟩⟩,⟨⟨⟨(R u71 (R Z352 u69 69) 71),(R Z5399 u56 56),(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨Z1531,(R (R Z6860 u68 68) u104 104),Z1531,Z1531⟩,Z2692,Z3595⟩,⟨⟨Z688,(R Z5649 u56 56),Z688,Z688⟩,⟨Z1825,(R Z7022 u70 70),Z1825,Z1825⟩,(R u57 Z2926 57),Z3886⟩,⟨⟨Z931,(R (R Z5998 u68 68) u104 104),Z931,Z931⟩,⟨(R u101 Z2311 101),(R (R Z7381 u44 44) u108 108),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z3143 121),(R Z5073 u22 22)⟩,⟨⟨Z1331,(R Z6626 u104 104),Z1331,Z1331⟩,⟨(R u121 Z2529 121),(R Z7805 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3299,Z5202⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5294 u56 56),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z1385 91),(R (R Z6730 u68 68) u70 70),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u98 Z2587 98),(R (R Z7827 u44 44) u108 108),(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3359⟩,⟨⟨Z506,(R Z5440 u22 22),Z506,Z506⟩,⟨(R u27 Z1570 27),(R Z6901 u70 70),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R (R Z2778 u22 22) u38 38),Z3696⟩,⟨⟨(R (R Z749 u7 7) u16 16),(R Z5748 u56 56),(R (R Z749 u7 7) u16 16),(R (R Z749 u7 7) u16 16)⟩,⟨(R u101 Z1995 101),Z7239,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 Z2951 57),Z4925⟩,⟨⟨(R u24 Z1006 24),(R Z6202 u104 104),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z2361,(R (R Z7550 u44 44) u108 108),Z2361,Z2361⟩,Z3200,(R Z5099 u22 22)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5328,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z1424 91),(R (R Z6771 u68 68) u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2642,Z3460⟩,⟨⟨Z560,(R (R Z5490 u22 22) u56 56),Z560,Z560⟩,⟨(R u24 Z1621 24),(R (R (R Z6952 u44 44) u70 70) u108 108),(R u24 Z1621 24),(R u24 Z1621 24)⟩,(R Z2830 u56 56),Z3799⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z5843 u56 56),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u121 Z2109 121),(R (R Z7274 u44 44) u108 108),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 (R u27 Z3014 27) 57),Z4994⟩,⟨⟨(R (R Z1143 u85 85) u88 88),(R (R Z6508 u44 44) u108 108),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨Z2403,(R Z7772 u104 104),Z2403,Z2403⟩,Z3236,Z5136⟩⟩,⟨⟨⟨Z161,Z5360,Z161,Z161⟩,⟨Z1503,(R Z6837 u68 68),Z1503,Z1503⟩,Z2676,Z3551⟩,⟨⟨(R Z665 u69 69),Z5588,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u98 (R Z1762 u97 97) 98),(R (R Z7010 u70 70) u104 104),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,Z2857,Z3860⟩,⟨⟨(R Z906 u22 22),(R Z5870 u56 56),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z2214,Z7369,Z2214,Z2214⟩,(R Z3102 u108 108),Z5048⟩,⟨⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R Z6609 u104 104),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56)⟩,⟨Z2443,Z7791,Z2443,Z2443⟩,Z3271,Z5184⟩⟩,⟨⟨⟨(R u65 Z437 65),Z5403,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1541,(R (R (R Z6864 u44 44) u68 68) u108 108),Z1541,Z1541⟩,Z2699,Z3613⟩,⟨⟨(R Z694 u16 16),Z5688,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),(R Z7026 u70 70),(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,(R u121 Z2932 121),Z4303⟩,⟨⟨Z935,(R Z6014 u68 68),Z935,Z935⟩,⟨(R u101 Z2320 101),Z7388,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3158,Z5077⟩,⟨⟨Z1347,(R (R Z6642 u44 44) u108 108),Z1347,Z1347⟩,⟨Z2554,(R Z7809 u104 104),Z2554,Z2554⟩,Z3307,Z5206⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5305,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z1393 91),(R Z6755 u68 68),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2604,(R (R Z7831 u44 44) u108 108),Z2604,Z2604⟩,Z3376⟩,⟨⟨Z510,(R Z5452 u22 22),Z510,Z510⟩,⟨(R u91 Z1584 91),(R Z6911 u70 70),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2788,Z3746⟩,⟨⟨(R u80 (R u71 Z755 71) 80),Z5752,(R u80 (R u71 Z755 71) 80),(R u80 (R u71 Z755 71) 80)⟩,⟨(R u101 (R u71 Z1999 71) 101),Z7260,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,(R u121 Z2973 121),Z4940⟩,⟨⟨(R (R Z1036 u68 68) u88 88),Z6226,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨Z2368,Z7700,Z2368,Z2368⟩,Z3205,Z5110⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5338,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z1430 91),(R Z6795 u68 68),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2649,Z3491⟩,⟨⟨(R u80 Z592 80),(R (R Z5503 u22 22) u56 56),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u80 Z1642 80),(R Z6957 u70 70),(R u80 Z1642 80),(R u80 Z1642 80)⟩,Z2837,Z3816⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z5849 u56 56),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R (R Z2143 u34 34) u44 44),(R (R Z7313 u44 44) u108 108),(R (R Z2143 u34 34) u44 44),(R (R Z2143 u34 34) u44 44)⟩,(R u121 (R u91 Z3040 91) 121),Z4999⟩,⟨⟨Z1148,Z6526,Z1148,Z1148⟩,⟨Z2409,(R (R Z7777 u44 44) u108 108),Z2409,Z2409⟩,Z3251,Z5146⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z5369 u56 56),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1510,(R Z6851 u68 68),Z1510,Z1510⟩,Z2681,Z3569⟩,⟨⟨(R Z670 u69 69),(R Z5594 u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1788,(R (R Z7014 u70 70) u104 104),Z1788,Z1788⟩,Z2890,Z3866⟩,⟨⟨Z914,Z5899,Z914,Z914⟩,⟨(R Z2221 u108 108),(R Z7373 u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u57 Z3111 57),Z5057⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R Z6614 u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u80 Z2471 80),(R (R (R Z7797 u44 44) u104 104) u108 108),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3280,(R Z5189 u56 56)⟩⟩,⟨⟨⟨Z455,Z5409,Z455,Z455⟩,⟨Z1548,(R (R (R Z6868 u44 44) u68 68) u108 108),Z1548,Z1548⟩,(R u37 (R u21 Z2716 21) 37),Z3618⟩,⟨⟨Z703,Z5695,Z703,Z703⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z7031 u70 70),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u121 Z2939 121),(R Z4359 u22 22)⟩,⟨⟨(R u91 Z967 91),(R Z6022 u68 68),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z2332,Z7534,Z2332,Z2332⟩,Z3175,Z5083⟩,⟨⟨Z1354,Z6693,Z1354,Z1354⟩,⟨Z2571,(R Z7814 u104 104),Z2571,Z2571⟩,Z3313,Z5240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5315 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z1398 27),(R Z6759 u68 68),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2620,Z7845,Z2620,Z2620⟩,Z3432⟩,⟨⟨(R u27 Z524 27),(R Z5461 u22 22),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1591 91),(R (R Z6924 u70 70) u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2800 u102 102),Z3756⟩,⟨⟨(R u71 Z770 71),Z5773,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z7264,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,(R u121 Z2977 121),Z4949⟩,⟨⟨(R (R Z1041 u68 68) u88 88),(R (R Z6266 u44 44) u108 108),(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨Z2378,(R (R Z7712 u44 44) u108 108),Z2378,Z2378⟩,Z3209,Z5119⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5347,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1483,(R Z6800 u68 68),Z1483,Z1483⟩,Z2657,Z3519⟩,⟨⟨Z621,(R Z5508 u22 22),Z621,Z621⟩,⟨(R Z1654 u88 88),(R (R Z7001 u70 70) u104 104),(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2845,Z3823⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z5853 u56 56),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u98 Z2160 98),Z7347,(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R Z3075 u44 44),Z5011⟩,⟨⟨(R u71 Z1193 71),(R (R Z6576 u44 44) u108 108),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z2430,(R (R Z7781 u44 44) u108 108),Z2430,Z2430⟩,Z3260,Z5173⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R Z5378 u56 56),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1519,(R (R (R (R Z6856 u44 44) u68 68) u104 104) u108 108),Z1519,Z1519⟩,Z2686,Z3578⟩,⟨⟨Z678,(R Z5634 u56 56),Z678,Z678⟩,⟨(R Z1814 u97 97),(R (R (R Z7018 u44 44) u70 70) u108 108),(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R (R Z2910 u88 88) u104 104),Z3875⟩,⟨⟨Z922,(R Z5966 u68 68),Z922,Z922⟩,⟨(R u37 Z2291 37),(R (R Z7377 u44 44) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3136 121),Z5067⟩,⟨⟨Z1307,(R Z6620 u104 104),Z1307,Z1307⟩,⟨(R u121 Z2516 121),(R (R (R Z7801 u44 44) u104 104) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3292,(R Z5193 u22 22)⟩⟩,⟨⟨⟨Z472,Z5415,Z472,Z472⟩,⟨Z1552,(R Z6872 u68 68),Z1552,Z1552⟩,(R u101 Z2734 101),Z3645⟩,⟨⟨(R u80 Z710 80),Z5710,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),Z7177,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102)⟩,(R u121 Z2943 121),Z4909⟩,⟨⟨(R u91 Z979 91),(R Z6058 u70 70),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z2342,(R Z7541 u104 104),Z2342,Z2342⟩,Z3186,Z5087⟩,⟨⟨Z1358,(R (R Z6722 u68 68) u70 70),Z1358,Z1358⟩,⟨Z2578,(R (R Z7819 u44 44) u108 108),Z2578,Z2578⟩,Z3318,Z5245⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5273 u56 56),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z1381 91),(R (R Z6727 u68 68) u70 70),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u98 Z2584 98),(R (R Z7824 u44 44) u108 108),(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3341⟩,⟨⟨Z484,(R Z5432 u22 22),Z484,Z484⟩,⟨(R u27 Z1564 27),(R Z6878 u68 68),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R (R Z2774 u38 38) u56 56),Z3690⟩,⟨⟨(R (R Z745 u7 7) u16 16),Z5736,(R (R Z745 u7 7) u16 16),(R (R Z745 u7 7) u16 16)⟩,⟨(R u37 Z1969 37),(R (R Z7208 u44 44) u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2948 57),Z4918⟩,⟨⟨(R u24 Z1001 24),(R (R (R Z6076 u44 44) u70 70) u108 108),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z2353 u38 38),(R (R Z7547 u44 44) u108 108),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3196,(R Z5093 u22 22)⟩⟩,⟨⟨⟨Z35,(R Z5325 u22 22),Z35,Z35⟩,⟨(R u91 Z1421 91),(R Z6765 u68 68),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2632,Z3443⟩,⟨⟨(R u91 Z554 91),(R Z5478 u22 22),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1606,(R Z6930 u70 70),Z1606,Z1606⟩,Z2806,Z3789⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z5819 u56 56),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u121 Z2096 121),(R Z7269 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2998,Z4983⟩,⟨⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R Z6374 u44 44) u108 108),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨Z2389,(R (R Z7717 u44 44) u108 108),Z2389,Z2389⟩,Z3221,Z5127⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5356,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1499 u85 85),(R (R (R Z6832 u44 44) u68 68) u108 108),(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R Z2673 u56 56),Z3547⟩,⟨⟨(R Z644 u5 5),Z5572,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),(R Z7007 u70 70),(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,Z2854,Z3854⟩,⟨⟨Z883,(R Z5863 u56 56),Z883,Z883⟩,⟨(R Z2193 u44 44),Z7365,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R Z3099 u108 108),Z5042⟩,⟨⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R (R Z6602 u44 44) u104 104) u108 108),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56)⟩,⟨Z2435,Z7786,Z2435,Z2435⟩,Z3267,Z5178⟩⟩,⟨⟨⟨Z406,Z5400,Z406,Z406⟩,⟨Z1535,(R (R Z6861 u68 68) u104 104),Z1535,Z1535⟩,Z2693,Z3596⟩,⟨⟨Z689,Z5656,Z689,Z689⟩,⟨Z1828,(R Z7023 u70 70),Z1828,Z1828⟩,(R u57 Z2929 57),Z3890⟩,⟨⟨Z932,(R (R Z6000 u68 68) u104 104),Z932,Z932⟩,⟨(R u101 Z2313 101),Z7383,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z3144 121),Z5074⟩,⟨⟨Z1344,(R (R Z6630 u44 44) u108 108),Z1344,Z1344⟩,⟨(R Z2537 u97 97),(R Z7806 u104 104),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3301,Z5203⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5298,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z1387 91),(R Z6748 u68 68),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2589,(R (R Z7828 u44 44) u108 108),Z2589,Z2589⟩,Z3372⟩,⟨⟨Z507,(R Z5441 u22 22),Z507,Z507⟩,⟨(R u27 Z1571 27),(R Z6906 u70 70),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R (R (R Z2779 u22 22) u38 38) u56 56),Z3708⟩,⟨⟨(R u80 Z751 80),(R Z5749 u56 56),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u101 Z1996 101),(R (R Z7241 u44 44) u108 108),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u57 Z2953 57),Z4931⟩,⟨⟨(R u24 Z1008 24),(R Z6204 u104 104),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z2362,(R (R Z7551 u44 44) u108 108),Z2362,Z2362⟩,Z3201,(R Z5100 u22 22)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5329,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z1425 91),(R (R (R Z6772 u44 44) u68 68) u108 108),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2644,Z3463⟩,⟨⟨Z565,(R Z5491 u22 22),Z565,Z565⟩,⟨(R u24 Z1624 24),(R Z6953 u70 70),(R u24 Z1624 24),(R u24 Z1624 24)⟩,(R Z2831 u56 56),Z3810⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5844,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R Z2112 u97 97),(R (R Z7275 u44 44) u108 108),(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u57 (R u27 Z3015 27) 57),Z4995⟩,⟨⟨(R (R (R Z1144 u70 70) u85 85) u88 88),Z6510,(R (R (R Z1144 u70 70) u85 85) u88 88),(R (R (R Z1144 u70 70) u85 85) u88 88)⟩,⟨Z2404,(R Z7773 u104 104),Z2404,Z2404⟩,Z3239,Z5138⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5361,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1504,(R (R Z6848 u68 68) u104 104),Z1504,Z1504⟩,Z2677,Z3563⟩,⟨⟨(R Z666 u69 69),Z5591,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R Z7011 u70 70) u104 104),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,Z2858,Z3861⟩,⟨⟨(R Z908 u22 22),(R Z5871 u56 56),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R Z2217 u108 108),(R (R (R Z7370 u44 44) u104 104) u108 108),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R Z3103 u108 108),Z5049⟩,⟨⟨Z1254,(R Z6610 u104 104),Z1254,Z1254⟩,⟨Z2449,Z7793,Z2449,Z2449⟩,Z3274,Z5185⟩⟩,⟨⟨⟨(R u65 Z441 65),(R Z5404 u56 56),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1542,(R (R (R Z6865 u44 44) u68 68) u108 108),Z1542,Z1542⟩,Z2700,Z3614⟩,⟨⟨(R u80 Z698 80),(R Z5689 u56 56),(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u37 Z1879 37),(R Z7027 u70 70),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2933 121),Z4307⟩,⟨⟨(R u27 Z941 27),(R Z6016 u68 68),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z2322 101),(R (R Z7515 u44 44) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3172,Z5079⟩,⟨⟨Z1350,(R (R Z6650 u44 44) u108 108),Z1350,Z1350⟩,⟨(R Z2565 u34 34),(R Z7810 u104 104),(R Z2565 u34 34),(R Z2565 u34 34)⟩,Z3308,(R Z5215 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z5309 u56 56),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1394,(R (R Z6756 u68 68) u104 104),Z1394,Z1394⟩,⟨Z2616,(R (R Z7832 u44 44) u108 108),Z2616,Z2616⟩,Z3378⟩,⟨⟨Z511,(R Z5454 u22 22),Z511,Z511⟩,⟨(R u91 Z1585 91),(R Z6914 u70 70),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2790,Z3747⟩,⟨⟨(R u80 (R u71 Z758 71) 80),(R Z5764 u56 56),(R u80 (R u71 Z758 71) 80),(R u80 (R u71 Z758 71) 80)⟩,⟨(R u101 (R u71 Z2000 71) 101),Z7261,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,(R u121 Z2974 121),Z4945⟩,⟨⟨(R Z1037 u88 88),Z6250,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2374,Z7701,Z2374,Z2374⟩,Z3206,(R Z5111 u56 56)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z5339,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1447,(R Z6797 u68 68),Z1447,Z1447⟩,Z2651,Z3495⟩,⟨⟨(R u80 Z603 80),(R (R Z5505 u22 22) u56 56),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u80 Z1644 80),(R (R (R Z6985 u44 44) u70 70) u108 108),(R u80 Z1644 80),(R u80 Z1644 80)⟩,Z2839,Z3817⟩,⟨⟨(R u80 Z826 80),Z5850,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u98 Z2148 98),Z7315,(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u121 (R u91 Z3041 91) 121),Z5000⟩,⟨⟨(R u24 (R u21 Z1149 21) 24),(R Z6570 u104 104),(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨Z2414,(R (R Z7778 u44 44) u108 108),Z2414,Z2414⟩,Z3257,Z5150⟩⟩,⟨⟨⟨(R Z167 u8 8),Z5370,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1512,(R Z6853 u68 68),Z1512,Z1512⟩,Z2683,Z3572⟩,⟨⟨Z671,Z5595,Z671,Z671⟩,⟨Z1799,(R (R Z7015 u70 70) u104 104),Z1799,Z1799⟩,Z2896,Z3868⟩,⟨⟨Z916,(R (R Z5954 u68 68) u70 70),Z916,Z916⟩,⟨Z2276,(R Z7374 u104 104),Z2276,Z2276⟩,(R u57 Z3112 57),(R Z5058 u22 22)⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R Z6617 u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u80 Z2477 80),(R (R (R Z7798 u44 44) u104 104) u108 108),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3283,Z5190⟩⟩,⟨⟨⟨Z459,(R Z5412 u56 56),Z459,Z459⟩,⟨Z1549,(R Z6869 u68 68),Z1549,Z1549⟩,(R u37 (R u21 Z2720 21) 37),Z3619⟩,⟨⟨Z704,Z5699,Z704,Z704⟩,⟨(R u101 Z1895 101),(R Z7033 u70 70),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2940 121),(R Z4659 u56 56)⟩,⟨⟨(R u91 Z971 91),(R Z6024 u68 68),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2333,Z7537,Z2333,Z2333⟩,Z3178,(R Z5084 u56 56)⟩,⟨⟨Z1355,(R (R Z6715 u68 68) u70 70),Z1355,Z1355⟩,⟨(R u98 Z2573 98),(R Z7815 u104 104),(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3314,Z5241⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5316 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z1399 27),(R Z6760 u68 68),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2621,Z7846,Z2621,Z2621⟩,Z3433⟩,⟨⟨(R u27 Z531 27),(R Z5462 u22 22),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1592 91),(R (R (R Z6925 u44 44) u70 70) u108 108),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2802 u102 102),Z3763⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z5779 u56 56),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z7265 u44 44) u104 104) u108 108),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u121 Z2978 121),(R Z4959 u22 22)⟩,⟨⟨(R u21 Z1057 21),(R (R Z6268 u44 44) u108 108),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R Z2379 u102 102),(R (R Z7713 u44 44) u108 108),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3210,Z5122⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5349,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1494 u85 85),(R Z6801 u68 68),(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2662,Z3524⟩,⟨⟨Z628,Z5516,Z628,Z628⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R (R Z7002 u44 44) u70 70) u108 108),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2847,Z3824⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5854,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u98 Z2161 98),Z7349,(R u98 Z2161 98),(R u98 Z2161 98)⟩,(R Z3076 u44 44),Z5036⟩,⟨⟨(R u71 Z1194 71),Z6584,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨Z2431,Z7782,Z2431,Z2431⟩,Z3262,(R Z5174 u56 56)⟩⟩,⟨⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z5383,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R Z1526 u22 22),(R (R Z6857 u68 68) u104 104),(R Z1526 u22 22),(R Z1526 u22 22)⟩,Z2688,Z3579⟩,⟨⟨Z679,Z5636,Z679,Z679⟩,⟨(R Z1817 u97 97),(R (R (R Z7019 u44 44) u70 70) u108 108),(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R (R Z2911 u88 88) u104 104),Z3879⟩,⟨⟨Z925,(R Z5974 u68 68),Z925,Z925⟩,⟨(R u101 Z2304 101),(R (R Z7378 u44 44) u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3137 121),Z5068⟩,⟨⟨Z1324,(R Z6621 u104 104),Z1324,Z1324⟩,⟨(R u121 Z2519 121),(R (R (R Z7802 u44 44) u104 104) u108 108),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3293,Z5195⟩⟩,⟨⟨⟨Z475,Z5416,Z475,Z475⟩,⟨(R u27 Z1554 27),(R Z6873 u68 68),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u101 Z2738 101),Z3661⟩,⟨⟨(R u80 Z713 80),Z5715,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1958,(R Z7180 u104 104),Z1958,Z1958⟩,(R u121 Z2944 121),Z4910⟩,⟨⟨(R u91 Z980 91),(R Z6066 u70 70),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2345,(R Z7543 u104 104),Z2345,Z2345⟩,Z3187,(R Z5089 u22 22)⟩,⟨⟨(R u27 Z1377 27),(R (R (R Z6723 u68 68) u70 70) u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u98 Z2579 98),(R (R Z7820 u44 44) u108 108),(R u98 Z2579 98),(R u98 Z2579 98)⟩,Z3321,Z5252⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5292,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z1383 91),(R (R Z6728 u68 68) u70 70),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2585,(R (R Z7825 u44 44) u108 108),Z2585,Z2585⟩,Z3352⟩,⟨⟨Z495,(R Z5436 u22 22),Z495,Z495⟩,⟨(R u27 Z1565 27),(R Z6879 u68 68),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R (R (R Z2776 u22 22) u38 38) u56 56),Z3691⟩,⟨⟨(R Z747 u16 16),Z5737,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u37 Z1970 37),Z7209,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2949 57),Z4919⟩,⟨⟨(R u24 Z1002 24),(R Z6086 u70 70),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z2354 u38 38),(R (R Z7548 u44 44) u108 108),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3198,(R Z5095 u22 22)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5326 u22 22),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z1422 91),(R Z6768 u68 68),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2636,Z3446⟩,⟨⟨(R u91 Z557 91),(R Z5479 u22 22),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u24 Z1608 24),(R Z6931 u70 70),(R u24 Z1608 24),(R u24 Z1608 24)⟩,(R Z2827 u56 56),Z3792⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z5839 u56 56),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u121 Z2102 121),(R Z7270 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 (R u27 Z3003 27) 57),Z4985⟩,⟨⟨Z1139,Z6394,Z1139,Z1139⟩,⟨Z2392,(R (R (R Z7769 u44 44) u104 104) u108 108),Z2392,Z2392⟩,Z3233,Z5133⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5357,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1500,(R Z6833 u68 68),Z1500,Z1500⟩,Z2674,Z3548⟩,⟨⟨Z654,Z5578,Z654,Z654⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),(R Z7008 u70 70),(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,Z2855,Z3858⟩,⟨⟨Z898,Z5866,Z898,Z898⟩,⟨Z2207,Z7367,Z2207,Z2207⟩,Z3100,Z5044⟩,⟨⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R (R Z6604 u44 44) u104 104) u108 108),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56)⟩,⟨Z2437,Z7787,Z2437,Z2437⟩,Z3268,(R Z5179 u56 56)⟩⟩,⟨⟨⟨(R u1 Z411 1),Z5401,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1537,(R (R Z6862 u68 68) u104 104),Z1537,Z1537⟩,Z2695,Z3602⟩,⟨⟨Z690,(R Z5659 u56 56),Z690,Z690⟩,⟨Z1837,(R Z7024 u70 70),Z1837,Z1837⟩,(R u121 Z2930 121),(R Z4175 u56 56)⟩,⟨⟨Z933,(R (R (R Z6002 u44 44) u68 68) u108 108),Z933,Z933⟩,⟨(R u101 Z2316 101),Z7384,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3149 121),Z5075⟩,⟨⟨Z1345,(R (R Z6634 u44 44) u108 108),Z1345,Z1345⟩,⟨Z2541,(R Z7807 u104 104),Z2541,Z2541⟩,Z3303,(R Z5204 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5300,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z1388 91),(R Z6750 u68 68),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2594,(R (R Z7829 u44 44) u108 108),Z2594,Z2594⟩,Z3373⟩,⟨⟨Z508,(R Z5442 u22 22),Z508,Z508⟩,⟨(R u27 Z1572 27),(R (R Z6909 u70 70) u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2781,Z3724⟩,⟨⟨(R u80 (R u71 Z752 71) 80),Z5750,(R u80 (R u71 Z752 71) 80),(R u80 (R u71 Z752 71) 80)⟩,⟨(R u101 (R u71 Z1997 71) 101),Z7242,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,(R u57 Z2955 57),Z4935⟩,⟨⟨Z1019,(R (R Z6206 u44 44) u108 108),Z1019,Z1019⟩,⟨Z2365,Z7554,Z2365,Z2365⟩,Z3202,(R Z5101 u22 22)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5333,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z1427 91),(R Z6773 u68 68),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2645,Z3465⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z5492 u22 22),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R Z1629 u16 16),(R Z6954 u70 70),(R Z1629 u16 16),(R Z1629 u16 16)⟩,Z2834,Z3811⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R Z5847 u56 56),(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨Z2117,Z7281,Z2117,Z2117⟩,(R u121 (R u91 Z3029 91) 121),Z4996⟩,⟨⟨(R (R (R Z1145 u70 70) u85 85) u88 88),Z6512,(R (R (R Z1145 u70 70) u85 85) u88 88),(R (R (R Z1145 u70 70) u85 85) u88 88)⟩,⟨Z2406,(R Z7775 u104 104),Z2406,Z2406⟩,Z3245,Z5141⟩⟩,⟨⟨⟨(R Z163 u8 8),Z5362,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1506,(R (R (R Z6849 u44 44) u68 68) u108 108),Z1506,Z1506⟩,Z2678,Z3564⟩,⟨⟨(R Z668 u69 69),Z5592,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1765,(R (R Z7012 u70 70) u104 104),Z1765,Z1765⟩,Z2886,Z3863⟩,⟨⟨Z910,Z5872,Z910,Z910⟩,⟨(R Z2219 u108 108),(R Z7371 u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3105,(R Z5053 u56 56)⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R Z6611 u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2464,Z7794,Z2464,Z2464⟩,Z3276,(R Z5187 u56 56)⟩⟩,⟨⟨⟨(R u65 Z443 65),Z5406,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1543,(R (R (R Z6866 u44 44) u68 68) u108 108),Z1543,Z1543⟩,(R u37 Z2703 37),Z3615⟩,⟨⟨(R u80 Z700 80),Z5691,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u37 Z1880 37),(R Z7028 u70 70),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2934 121),(R Z4327 u22 22)⟩,⟨⟨(R u27 Z945 27),(R Z6018 u68 68),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z2325,(R Z7531 u104 104),Z2325,Z2325⟩,Z3173,Z5081⟩,⟨⟨Z1351,Z6653,Z1351,Z1351⟩,⟨Z2568,(R Z7811 u104 104),Z2568,Z2568⟩,Z3310,(R Z5221 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5313 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z1395 27),(R (R (R Z6757 u44 44) u68 68) u108 108),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2618,Z7833,Z2618,Z2618⟩,Z3380⟩,⟨⟨(R u27 Z518 27),(R Z5455 u22 22),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1586 91),(R Z6915 u70 70),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2792,Z3749⟩,⟨⟨(R u80 (R u71 Z759 71) 80),(R Z5770 u56 56),(R u80 (R u71 Z759 71) 80),(R u80 (R u71 Z759 71) 80)⟩,⟨(R (R Z2032 u38 38) u56 56),Z7262,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,(R u121 Z2975 121),Z4947⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z6251,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R Z2376 u102 102),Z7703,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3207,Z5115⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z5340,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u21 Z1455 21),(R (R Z6798 u68 68) u104 104),(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2655,Z3496⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R Z5506 u22 22),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u80 Z1648 80),(R Z6986 u70 70),(R u80 Z1648 80),(R u80 Z1648 80)⟩,Z2840,Z3820⟩,⟨⟨Z830,Z5851,Z830,Z830⟩,⟨Z2150,Z7317,Z2150,Z2150⟩,Z3052,Z5005⟩,⟨⟨(R u24 (R u21 Z1150 21) 24),(R Z6572 u104 104),(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨Z2420,(R (R Z7779 u44 44) u108 108),Z2420,Z2420⟩,Z3258,Z5155⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z5371,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1513,(R Z6854 u68 68),Z1513,Z1513⟩,Z2684,Z3575⟩,⟨⟨Z676,Z5596,Z676,Z676⟩,⟨(R Z1812 u97 97),(R (R (R Z7016 u44 44) u70 70) u108 108),(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R (R Z2908 u88 88) u104 104),Z3873⟩,⟨⟨Z920,(R Z5962 u68 68),Z920,Z920⟩,⟨(R u37 Z2278 37),(R Z7375 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 Z3118 57),Z5060⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),(R Z6618 u104 104),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R (R Z7799 u44 44) u104 104) u108 108),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,(R Z3286 u56 56),Z5191⟩⟩,⟨⟨⟨Z462,(R Z5413 u56 56),Z462,Z462⟩,⟨Z1550,(R Z6870 u68 68),Z1550,Z1550⟩,(R u101 Z2729 101),Z3620⟩,⟨⟨Z707,Z5700,Z707,Z707⟩,⟨(R u101 Z1896 101),(R Z7034 u70 70),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2941 121),Z4905⟩,⟨⟨(R u91 Z973 91),(R Z6046 u70 70),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z2339,(R (R (R Z7539 u44 44) u104 104) u108 108),Z2339,Z2339⟩,Z3180,Z5085⟩,⟨⟨Z1356,(R (R Z6717 u68 68) u70 70),Z1356,Z1356⟩,⟨Z2574,(R Z7816 u104 104),Z2574,Z2574⟩,Z3315,Z5242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5320 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z1400 27),(R Z6761 u68 68),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2623,Z7849,Z2623,Z2623⟩,Z3434⟩,⟨⟨(R u91 Z544 91),(R Z5463 u22 22),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1596 91),(R Z6926 u70 70),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R Z2803 u102 102),Z3776⟩,⟨⟨(R u80 Z806 80),(R Z5783 u56 56),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z7266 u104 104),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,(R u121 Z2979 121),(R Z4965 u22 22)⟩,⟨⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z6358,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R Z2380 u102 102),(R (R Z7714 u44 44) u108 108),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3211,(R Z5123 u56 56)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5350,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1495 u85 85),(R Z6803 u68 68),(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2663,Z3525⟩,⟨⟨(R Z640 u5 5),Z5526,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u98 Z1752 98),(R Z7003 u70 70),(R u98 Z1752 98),(R u98 Z1752 98)⟩,Z2850,Z3825⟩,⟨⟨(R u65 Z859 65),(R Z5857 u56 56),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u98 Z2163 98),(R Z7362 u104 104),(R u98 Z2163 98),(R u98 Z2163 98)⟩,(R Z3077 u44 44),(R Z5038 u56 56)⟩,⟨⟨(R (R Z1196 u85 85) u88 88),Z6586,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2432,Z7783,Z2432,Z2432⟩,Z3263,Z5175⟩⟩,⟨⟨⟨(R u72 (R u71 Z332 71) 72),Z5388,(R u72 (R u71 Z332 71) 72),(R u72 (R u71 Z332 71) 72)⟩,⟨Z1528,(R (R Z6858 u68 68) u104 104),Z1528,Z1528⟩,Z2690,Z3589⟩,⟨⟨Z680,Z5644,Z680,Z680⟩,⟨Z1818,(R (R (R Z7020 u44 44) u70 70) u108 108),Z1818,Z1818⟩,(R u57 Z2917 57),Z3880⟩,⟨⟨Z926,(R Z5986 u68 68),Z926,Z926⟩,⟨(R u101 Z2307 101),(R (R Z7379 u44 44) u108 108),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3138 121),Z5070⟩,⟨⟨Z1329,(R Z6622 u104 104),Z1329,Z1329⟩,⟨(R u121 Z2523 121),(R Z7803 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3294,Z5196⟩⟩,⟨⟨⟨Z478,Z5417,Z478,Z478⟩,⟨(R u27 Z1558 27),(R Z6874 u68 68),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u101 Z2740 101),Z3663⟩,⟨⟨Z716,Z5716,Z716,Z716⟩,⟨(R u37 Z1959 37),(R (R Z7181 u44 44) u108 108),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2945 121),Z4914⟩,⟨⟨(R u91 Z982 91),(R (R Z6070 u70 70) u104 104),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2348,(R Z7544 u104 104),Z2348,Z2348⟩,Z3192,(R Z5090 u22 22)⟩,⟨⟨(R u91 Z1378 91),(R (R (R (R Z6724 u44 44) u68 68) u70 70) u108 108),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2580,(R (R Z7821 u44 44) u108 108),Z2580,Z2580⟩,Z3326,Z5253⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5293,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z1384 91),(R (R Z6729 u68 68) u70 70),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u98 Z2586 98),(R (R Z7826 u44 44) u108 108),(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3353⟩,⟨⟨Z504,(R (R Z5439 u22 22) u56 56),Z504,Z504⟩,⟨(R u27 Z1566 27),(R Z6881 u68 68),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R (R (R Z2777 u22 22) u38 38) u56 56),Z3694⟩,⟨⟨(R (R Z748 u7 7) u16 16),(R Z5747 u56 56),(R (R Z748 u7 7) u16 16),(R (R Z748 u7 7) u16 16)⟩,⟨(R u37 Z1972 37),Z7212,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2950 57),Z4921⟩,⟨⟨Z1005,(R Z6094 u70 70),Z1005,Z1005⟩,⟨Z2356,(R (R Z7549 u44 44) u108 108),Z2356,Z2356⟩,Z3199,(R (R Z5098 u22 22) u56 56)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5327,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z1423 91),(R Z6770 u68 68),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2639,Z3456⟩,⟨⟨(R u91 Z558 91),(R Z5480 u22 22),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u24 Z1617 24),(R (R Z6951 u70 70) u104 104),(R u24 Z1617 24),(R u24 Z1617 24)⟩,(R Z2829 u56 56),Z3794⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z5840,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u121 Z2106 121),(R Z7271 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 (R u27 Z3012 27) 57),Z4986⟩,⟨⟨(R (R (R Z1142 u70 70) u85 85) u88 88),(R (R Z6506 u44 44) u108 108),(R (R (R Z1142 u70 70) u85 85) u88 88),(R (R (R Z1142 u70 70) u85 85) u88 88)⟩,⟨Z2394,(R Z7770 u104 104),Z2394,Z2394⟩,Z3234,(R Z5134 u56 56)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5358,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1501,(R Z6835 u68 68),Z1501,Z1501⟩,Z2675,Z3550⟩,⟨⟨Z660,Z5579,Z660,Z660⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R (R (R Z7009 u44 44) u70 70) u104 104) u108 108),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,Z2856,Z3859⟩,⟨⟨(R Z904 u22 22),(R Z5869 u56 56),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z2211,Z7368,Z2211,Z2211⟩,(R Z3101 u108 108),Z5045⟩,⟨⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),(R Z6606 u104 104),(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨Z2438,Z7788,Z2438,Z2438⟩,Z3270,Z5180⟩⟩,⟨⟨⟨(R u65 Z434 65),Z5402,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1539,(R (R (R Z6863 u44 44) u68 68) u108 108),Z1539,Z1539⟩,Z2697,Z3603⟩,⟨⟨Z691,Z5669,Z691,Z691⟩,⟨(R u98 Z1847 98),(R Z7025 u70 70),(R u98 Z1847 98),(R u98 Z1847 98)⟩,(R u121 Z2931 121),Z4271⟩,⟨⟨Z934,(R (R (R Z6004 u44 44) u68 68) u108 108),Z934,Z934⟩,⟨(R u101 Z2317 101),Z7387,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3150 121),Z5076⟩,⟨⟨Z1346,(R (R Z6638 u44 44) u108 108),Z1346,Z1346⟩,⟨Z2545,(R Z7808 u104 104),Z2545,Z2545⟩,Z3305,Z5205⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5304,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z1390 91),(R Z6753 u68 68),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2600,(R (R Z7830 u44 44) u108 108),Z2600,Z2600⟩,Z3375⟩,⟨⟨Z509,(R Z5443 u22 22),Z509,Z509⟩,⟨(R u91 Z1580 91),(R (R (R Z6910 u44 44) u70 70) u108 108),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2784,Z3743⟩,⟨⟨(R u80 Z754 80),Z5751,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u101 Z1998 101),(R Z7257 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u57 Z2956 57),Z4939⟩,⟨⟨Z1030,Z6218,Z1030,Z1030⟩,⟨Z2367,(R (R Z7698 u44 44) u108 108),Z2367,Z2367⟩,Z3204,Z5103⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5337,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z1429 91),(R Z6774 u68 68),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2647,Z3489⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z5493 u22 22),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u80 Z1635 80),(R Z6956 u70 70),(R u80 Z1635 80),(R u80 Z1635 80)⟩,Z2836,Z3814⟩,⟨⟨(R u80 (R u72 Z821 72) 80),(R Z5848 u56 56),(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R (R Z2139 u34 34) u44 44),Z7283,(R (R Z2139 u34 34) u44 44),(R (R Z2139 u34 34) u44 44)⟩,(R u121 (R u91 Z3038 91) 121),Z4997⟩,⟨⟨(R (R Z1147 u70 70) u88 88),Z6518,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2407,(R (R Z7776 u44 44) u108 108),Z2407,Z2407⟩,Z3246,(R Z5144 u56 56)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5366,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1507,(R Z6850 u68 68),Z1507,Z1507⟩,Z2679,Z3566⟩,⟨⟨(R Z669 u69 69),Z5593,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1787,(R (R Z7013 u70 70) u104 104),Z1787,Z1787⟩,Z2887,Z3864⟩,⟨⟨Z913,(R Z5879 u70 70),Z913,Z913⟩,⟨(R Z2220 u108 108),(R Z7372 u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u57 Z3106 57),Z5056⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R Z6612 u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u80 Z2465 80),Z7795,(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3277,(R Z5188 u56 56)⟩⟩,⟨⟨⟨(R u65 Z450 65),(R Z5408 u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1546,(R (R (R Z6867 u44 44) u68 68) u108 108),Z1546,Z1546⟩,(R u37 (R u21 Z2710 21) 37),Z3616⟩,⟨⟨(R u80 Z701 80),Z5693,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u37 Z1885 37),(R Z7029 u70 70),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2935 121),(R (R Z4355 u22 22) u56 56)⟩,⟨⟨(R u27 Z954 27),(R Z6020 u68 68),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z2329,(R (R Z7532 u44 44) u108 108),Z2329,Z2329⟩,Z3174,Z5082⟩,⟨⟨Z1352,Z6655,Z1352,Z1352⟩,⟨(R u98 Z2570 98),(R Z7812 u104 104),(R u98 Z2570 98),(R u98 Z2570 98)⟩,Z3311,Z5235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5314 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z1397 27),(R Z6758 u68 68),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2619,Z7835,Z2619,Z2619⟩,Z3415⟩,⟨⟨(R u27 Z522 27),(R Z5457 u22 22),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1590 91),(R Z6921 u70 70),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2794,Z3750⟩,⟨⟨(R u71 Z765 71),Z5772,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R (R Z2033 u8 8) u38 38),Z7263,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 Z2976 121),(R Z4948 u56 56)⟩,⟨⟨(R (R Z1040 u68 68) u88 88),(R Z6262 u104 104),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨(R Z2377 u102 102),(R (R (R Z7705 u44 44) u104 104) u108 108),(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3208,Z5116⟩⟩,⟨⟨⟨Z88,Z5341,Z88,Z88⟩,⟨Z1470,(R (R (R Z6799 u44 44) u68 68) u108 108),Z1470,Z1470⟩,Z2656,Z3517⟩,⟨⟨Z618,(R Z5507 u22 22),Z618,Z618⟩,⟨(R u80 Z1651 80),(R Z6988 u70 70),(R u80 Z1651 80),(R u80 Z1651 80)⟩,Z2841,Z3821⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5852,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u98 Z2152 98),(R (R Z7346 u44 44) u108 108),(R u98 Z2152 98),(R u98 Z2152 98)⟩,Z3074,Z5010⟩,⟨⟨(R u24 (R u21 Z1152 21) 24),(R (R Z6574 u44 44) u108 108),(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨Z2421,(R (R Z7780 u44 44) u108 108),Z2421,Z2421⟩,Z3259,Z5166⟩⟩,⟨⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z5372,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1516,(R Z6855 u68 68),Z1516,Z1516⟩,Z2685,Z3577⟩,⟨⟨Z677,Z5601,Z677,Z677⟩,⟨(R Z1813 u97 97),(R (R (R Z7017 u44 44) u70 70) u108 108),(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R (R Z2909 u88 88) u104 104),Z3874⟩,⟨⟨Z921,(R Z5964 u68 68),Z921,Z921⟩,⟨(R u37 Z2285 37),(R Z7376 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z3132 121),Z5061⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),(R Z6619 u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u57 Z2490 57),(R (R (R Z7800 u44 44) u104 104) u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3291,Z5192⟩⟩,⟨⟨⟨Z471,(R Z5414 u56 56),Z471,Z471⟩,⟨Z1551,(R Z6871 u68 68),Z1551,Z1551⟩,(R u101 Z2732 101),Z3642⟩,⟨⟨(R u80 Z709 80),(R Z5703 u56 56),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u101 Z1901 101),(R Z7035 u70 70),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2942 121),(R Z4906 u22 22)⟩,⟨⟨(R u91 Z977 91),(R Z6057 u70 70),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z2341,(R Z7540 u104 104),Z2341,Z2341⟩,Z3181,Z5086⟩,⟨⟨Z1357,(R (R Z6720 u68 68) u70 70),Z1357,Z1357⟩,⟨(R u98 Z2577 98),(R (R Z7818 u44 44) u108 108),(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3316,Z5244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5321 u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z1401 27),(R Z6762 u68 68),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2626,Z3437⟩,⟨⟨(R u91 Z548 91),(R (R Z5469 u22 22) u56 56),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1597 91),(R Z6927 u70 70),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R Z2804 u102 102),Z3784⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z5788,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u57 Z2076 57),(R Z7267 u104 104),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u121 Z2981 121),Z4967⟩,⟨⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R Z6370 u104 104),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R Z2381 u102 102),(R (R Z7715 u44 44) u108 108),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3214,Z5124⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5352,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1496,(R Z6804 u68 68),Z1496,Z1496⟩,Z2667,Z3545⟩,⟨⟨(R Z642 u5 5),Z5529,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u98 Z1753 98),(R Z7004 u70 70),(R u98 Z1753 98),(R u98 Z1753 98)⟩,Z2852,Z3830⟩,⟨⟨(R u65 Z866 65),(R Z5858 u56 56),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z2166 u108 108),(R (R Z7363 u44 44) u108 108),(R Z2166 u108 108),(R Z2166 u108 108)⟩,Z3089,Z5040⟩,⟨⟨(R u24 Z1206 24),Z6588,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2433,Z7784,Z2433,Z2433⟩,Z3264,Z5176⟩⟩,⟨⟨⟨(R u72 (R u71 Z334 71) 72),Z5398,(R u72 (R u71 Z334 71) 72),(R u72 (R u71 Z334 71) 72)⟩,⟨Z1530,(R (R Z6859 u68 68) u104 104),Z1530,Z1530⟩,Z2691,Z3593⟩,⟨⟨Z681,(R Z5648 u56 56),Z681,Z681⟩,⟨Z1824,(R (R (R Z7021 u44 44) u70 70) u108 108),Z1824,Z1824⟩,(R u57 Z2925 57),Z3881⟩,⟨⟨Z930,(R Z5994 u68 68),Z930,Z930⟩,⟨(R u101 Z2310 101),(R (R Z7380 u44 44) u108 108),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3142 121),Z5071⟩,⟨⟨Z1330,(R Z6623 u104 104),Z1330,Z1330⟩,⟨(R u121 Z2525 121),(R Z7804 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3297,Z5201⟩⟩,⟨⟨⟨Z480,(R Z5424 u22 22),Z480,Z480⟩,⟨(R u27 Z1559 27),(R Z6876 u68 68),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R Z2748 u85 85),Z3670⟩,⟨⟨(R Z722 u70 70),(R Z5734 u56 56),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u37 Z1960 37),Z7182,(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2946,Z4915⟩,⟨⟨Z989,(R (R Z6072 u70 70) u104 104),Z989,Z989⟩,⟨(R Z2350 u38 38),(R Z7545 u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3193,(R Z5091 u22 22)⟩,⟨⟨(R u91 Z1379 91),(R (R Z6725 u68 68) u70 70),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u98 Z2581 98),(R (R Z7822 u44 44) u108 108),(R u98 Z2581 98),(R u98 Z2581 98)⟩,Z3337,Z5255⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20225 ok20225)
