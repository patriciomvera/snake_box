import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s27891 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3383707) (lf 155655) (lf 155655)) (node (lf 11745419399) (lf 1144030867007455316) (lf 11745419399) (lf 11745419399)) (node (lf 128107132035271) (lf 9445669799132769419290) (lf 128107132035271) (lf 128107132035271)) (lf 1056873)) (node (node (lf 10738581640) (lf 8486258964412544385052) (lf 10738581640) (lf 10738581640)) (node (lf 4362461229) (lf 891816092325429308) (lf 4362461229) (lf 4362461229)) (node (lf 118211661586583) (lf 936838887815594020) (lf 118211661586583) (lf 118211661586583)) (lf 70926889558109)) (node (node (lf 2214830107) (lf 7084324435803647606824) (lf 2214830107) (lf 2214830107)) (node (lf 34638576050203) (lf 8707583853505326350344) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690051105) (lf 1062971565098647594) (lf 53332690051105) (lf 53332690051105)) (lf 141304358969569)) (node (node (lf 10625612834976808796184) (lf 8265105209906579554348) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4362592315) (lf 9445579720543152078862) (lf 4362592315) (lf 4362592315)) (node (lf 131407277777095) (lf 8191291226307494019142) (lf 131407277777095) (lf 131407277777095)) (lf 3522875))) (node (node (node (lf 1105927) (lf 6346391613663047041048) (lf 1105927) (lf 1105927)) (node (lf 128104447385737) (lf 9150548947436481200212) (lf 128104447385737) (lf 128104447385737)) (node (lf 876635) (lf 891800691847544864) (lf 876635) (lf 876635)) (lf 1728691)) (node (node (lf 1243022086335823890) (lf 6862999529118679597084) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 1482805) (lf 1112518863486812228) (lf 1482805) (lf 1482805)) (node (lf 8120967193) (lf 8117459195324550135844) (lf 8120967193) (lf 8120967193)) (lf 141304224522429)) (node (node (lf 761885) (lf 1035937876733116456) (lf 761885) (lf 761885)) (node (lf 68723839311931) (lf 8117414143935113560072) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010214945) (lf 8707755018878469062716) (lf 70925010214945) (lf 70925010214945)) (lf 3547567)) (node (node (lf 15100813469) (lf 1135017068938100782) (lf 15100813469) (lf 15100813469)) (node (lf 17114325151) (lf 8560226076996030562318) (lf 17114325151) (lf 17114325151)) (node (lf 66527500738601) (lf 9445777909713082318918) (lf 66527500738601) (lf 66527500738601)) (lf 3211591))) (node (node (node (lf 22541666164743) (lf 900818891721572376) (lf 22541666164743) (lf 22541666164743)) (node (lf 3020251173) (lf 1062947927477813256) (lf 3020251173) (lf 3020251173)) (node (lf 7449862223) (lf 8707745996286051516448) (lf 7449862223) (lf 7449862223)) (lf 16443547829)) (node (node (lf 14429642887) (lf 1008916278163537948) (lf 14429642887) (lf 14429642887)) (node (lf 1515671) (lf 1044949469739221043) (lf 1515671) (lf 1515671)) (node (lf 12839366271999406669852) (lf 8781713118765142343716) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304358887615)) (node (node (lf 86441664369572614550798350) (lf 9298275998224501112872) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 68723570745373) (lf 8707800026287440527368) (lf 68723570745373) (lf 68723570745373)) (node (lf 15504007331) (lf 8781713131959281877052) (lf 15504007331) (lf 15504007331)) (lf 3326223)) (node (node (lf 55528894341157) (lf 1135017069340753972) (lf 55528894341157) (lf 55528894341157)) (node (lf 1153027620231119008) (lf 9445795893325266255886) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8255283307) (lf 8781713142954398154832) (lf 8255283307) (lf 8255283307)) (lf 3277145))) (node (node (node (lf 2195484) (lf 9298167903037351002136) (lf 2195484) (lf 2195484)) (node (lf 129754989961380) (lf 98417296883748) (lf 129754989961380) (lf 129754989961380)) (node (lf 51132995625029) (lf 8560280130087163756576) (lf 51132995625029) (lf 51132995625029)) (lf 141303956185273)) (node (node (lf 50031738724379) (lf 9372080982320913285148) (lf 50031738724379) (lf 50031738724379)) (node (lf 3825541145) (lf 1153051255569834092) (lf 3825541145) (lf 3825541145)) (node (lf 69825364418591) (lf 1153029265336860714) (lf 69825364418591) (lf 69825364418591)) (lf 70927023808577)) (node (node (lf 122608365592719) (lf 7822284272944942678060) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557138589) (lf 7674566188674247294990) (lf 106115557138589) (lf 106115557138589)) (node (lf 128108474179749) (lf 8191345268403510935620) (lf 128108474179749) (lf 128108474179749)) (lf 3309861)) (node (node (lf 125906229502117) (lf 1135017070146060352) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276696404100) (lf 7674692296060883664922) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7449927727) (lf 9445795937305731367006) (lf 7449927727) (lf 7449927727)) (lf 3424627)))) (node (node (node (node (lf 548899) (lf 774704902311346204) (lf 548899) (lf 548899)) (node (lf 1384489) (lf 1026943873765376096) (lf 1384489) (lf 1384489)) (node (lf 128106595131529) (lf 8781641055673546145818) (lf 128106595131529) (lf 128106595131529)) (lf 111830139851395718072385586)) (node (node (lf 13959954568) (lf 6862963500321660567580) (lf 13959954568) (lf 13959954568)) (node (lf 532527) (lf 1112503469786923068) (lf 532527) (lf 532527)) (node (lf 1108003719927611542) (lf 7674692301558441803812) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 68726792364093)) (node (node (lf 4093878299) (lf 9150359772062875484200) (lf 4093878299) (lf 4093878299)) (node (lf 138001528627387) (lf 7231862342004387381256) (lf 138001528627387) (lf 138001528627387)) (node (lf 70925010329681) (lf 1153051255569743914) (lf 70925010329681) (lf 70925010329681)) (lf 141304224751809)) (node (node (lf 88521357631641) (lf 9298167914032467279916) (lf 88521357631641) (lf 88521357631641)) (node (lf 8523341883) (lf 8191237152325639897102) (lf 8523341883) (lf 8523341883)) (node (lf 131407143297191) (lf 9445669823322025230406) (lf 131407143297191) (lf 131407143297191)) (lf 3375425))) (node (node (node (lf 4764917767) (lf 6346436649659320827928) (lf 4764917767) (lf 4764917767)) (node (lf 1044928033423917192) (lf 9150593984532266614870) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1941713) (lf 1062937480237760544) (lf 1941713) (lf 1941713)) (lf 8121131061)) (node (node (lf 1243039680132513816) (lf 9150395794262824747036) (lf 1243039680132513816) (lf 1243039680132513816)) (node (lf 103916265447589) (lf 990900781685899334) (lf 103916265447589) (lf 103916265447589)) (node (lf 1549304248956256280) (lf 8560226089090658467876) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 9445872513900345131196)) (node (node (lf 121506840682651) (lf 7896161319033439420456) (lf 121506840682651) (lf 121506840682651)) (node (lf 33539064438813) (lf 7674728314962298044424) (lf 33539064438813) (lf 33539064438813)) (node (lf 141302345490593) (lf 8560226102284798001212) (lf 141302345490593) (lf 141302345490593)) (lf 3227913)) (node (node (lf 123708011454617) (lf 9150593962542034059310) (lf 123708011454617) (lf 123708011454617)) (node (lf 4362543137) (lf 8191345238716696985614) (lf 4362543137) (lf 4362543137)) (node (lf 136904835915977) (lf 8191345275000580702288) (lf 136904835915977) (lf 136904835915977)) (lf 3195211))) (node (node (node (lf 145138219417609) (lf 954873082366558232) (lf 145138219417609) (lf 145138219417609)) (node (lf 7315234859) (lf 936826793187762190) (lf 7315234859) (lf 7315234859)) (node (lf 6510223439) (lf 8117459193125526880288) (lf 6510223439) (lf 6510223439)) (lf 1040503)) (node (node (lf 270361) (lf 1144024266984898588) (lf 270361) (lf 270361)) (node (lf 1466519) (lf 1062963869255565392) (lf 1466519) (lf 1466519)) (node (lf 15101305045) (lf 990895278289027114) (lf 15101305045) (lf 15101305045)) (lf 9445881521099734106334)) (node (node (lf 88521357615247) (lf 900815594528817196) (lf 88521357615247) (lf 88521357615247)) (node (lf 95509714830349899516968988) (lf 8560280116893024223240) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 59930430971941) (lf 8117459212916736180292) (lf 59930430971941) (lf 59930430971941)) (lf 3326229)) (node (node (lf 95119098552483) (lf 900825491073138746) (lf 95119098552483) (lf 95119098552483)) (node (lf 680003) (lf 6936696432321592819738) (lf 680003) (lf 680003)) (node (lf 8255266859) (lf 8707863122861712195676) (lf 8255266859) (lf 8255266859)) (lf 3162463))) (node (node (node (lf 1171471) (lf 7822131141761518780444) (lf 1171471) (lf 1171471)) (node (lf 3154468879) (lf 1062947929356861476) (lf 3154468879) (lf 3154468879)) (node (lf 761941) (lf 8560289137286418513952) (lf 761941) (lf 761941)) (lf 1121531563521933496)) (node (node (lf 10404369013426501156891) (lf 900814494077648926) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12416622761) (lf 7674485120582419595272) (lf 12416622761) (lf 12416622761)) (node (lf 123710025162911) (lf 1153030364848504874) (lf 123710025162911) (lf 123710025162911)) (lf 8658067577)) (node (node (lf 8191210140077751713934) (lf 9150449846254446313516) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139101174472861) (lf 7305649321597894688782) (lf 139101174472861) (lf 139101174472861)) (node (lf 9003074085041039229124) (lf 9445723865418042146884) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3309867)) (node (node (lf 8412490009117514285188) (lf 8412724209487914467392) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12027736546106338197510) (lf 8117450182627737239578) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16040902830) (lf 3375481)))) (node (node (node (node (lf 1335429) (lf 6346382606463792283672) (lf 1335429) (lf 1335429)) (node (lf 7046766629) (lf 1035953272043389028) (lf 7046766629) (lf 7046766629)) (node (lf 8560226109437932765320) (lf 8781713113267584204826) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 2007251)) (node (node (lf 1812127763) (lf 8264916049926136627228) (lf 1812127763) (lf 1812127763)) (node (lf 532521) (lf 891820486345408580) (lf 532521) (lf 532521)) (node (lf 8120885333) (lf 7674728330355460833316) (lf 8120885333) (lf 8120885333)) (lf 114852675792886373586534460)) (node (node (lf 51131384569883) (lf 8264952085320225423400) (lf 51131384569883) (lf 51131384569883)) (node (lf 1126004373065261234) (lf 846751500763217928) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8657838173) (lf 8117450201319434911804) (lf 8657838173) (lf 8657838173)) (lf 1157564759124410560)) (node (node (lf 10805829785) (lf 900818893197967406) (lf 10805829785) (lf 10805829785)) (node (lf 12953575599) (lf 9445615749340171108366) (lf 12953575599) (lf 12953575599)) (node (lf 7047274597) (lf 8781641079862801956934) (lf 7047274597) (lf 7047274597)) (lf 3547567))) (node (node (node (lf 11208302727) (lf 900814493674995736) (lf 11208302727) (lf 11208302727)) (node (lf 10994736874783114616866) (lf 9150621013826612281444) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 129757137731780) (lf 8560136014899087638560) (lf 129757137731780) (lf 129757137731780)) (lf 7852564533)) (node (node (lf 10268893331) (lf 8264979100320919928860) (lf 10268893331) (lf 10268893331)) (node (lf 846777897163571364) (lf 1062958375723958342) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 6241869851) (lf 8191345250811324891172) (lf 6241869851) (lf 6241869851)) (lf 9445872510601273245884)) (node (node (lf 990895282853224602) (lf 9150548923247225389096) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 35738221977629) (lf 8707745983091911983112) (lf 35738221977629) (lf 35738221977629)) (node (lf 9445746397716005126304) (lf 8191345264005464424508) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3244301)) (node (node (lf 2885984291) (lf 900822192135553076) (lf 2885984291) (lf 2885984291)) (node (lf 141300197744801) (lf 9445723835731228196878) (lf 141300197744801) (lf 141300197744801)) (node (lf 136904835670185) (lf 9445723872015111913552) (lf 136904835670185) (lf 136904835670185)) (lf 3178833))) (node (node (node (lf 10268778629) (lf 1144024266716463128) (lf 10268778629) (lf 10268778629)) (node (lf 7315365933) (lf 806234503990509600) (lf 7315365933) (lf 7315365933)) (node (lf 15101206729) (lf 9445624766435030515744) (lf 15101206729) (lf 15101206729)) (lf 2089207)) (node (node (lf 101715631349897) (lf 9150593952646429409308) (lf 101715631349897) (lf 101715631349897)) (node (lf 2023575) (lf 1071977669606621276) (lf 2023575) (lf 2023575)) (node (lf 1135030266232471708) (lf 1153024867290284074) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 9408965512754617893054)) (node (node (lf 122606352326807) (lf 8264952087519248678956) (lf 122606352326807) (lf 122606352326807)) (node (lf 139101174472891) (lf 8707863076682223829000) (lf 139101174472891) (lf 139101174472891)) (node (lf 107598678076773038304280612) (lf 8781541999571487998020) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3293467)) (node (node (lf 125905692565667) (lf 1144024268998164538) (lf 125905692565667) (lf 125905692565667)) (node (lf 178127595151426) (lf 8117288053041151606810) (lf 178127595151426) (lf 178127595151426)) (node (lf 7315693613) (lf 8781695135152958406748) (lf 7315693613) (lf 7315693613)) (lf 3457381))) (node (node (node (lf 1216014783430770703) (lf 9371657643955939688476) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 131403384938639) (lf 107764152565802) (lf 131403384938639) (lf 131403384938639)) (node (lf 120960574963908) (lf 8707908125872637149216) (lf 120960574963908) (lf 120960574963908)) (lf 8523833403)) (node (node (lf 102814874558611) (lf 9371720695450234617886) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953526425) (lf 8117261021547782684680) (lf 12953526425) (lf 12953526425)) (node (lf 123160269340830) (lf 1062963868517138474) (lf 123160269340830) (lf 123160269340830)) (lf 8658067521)) (node (node (lf 53328528793629) (lf 1026930677746794540) (lf 53328528793629) (lf 53328528793629)) (node (lf 139100905906333) (lf 8707601871202370748430) (lf 139100905906333) (lf 139100905906333)) (node (lf 9003074083391570215076) (lf 9445732872617296904260) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391797)) (node (node (lf 2751782947) (lf 9371954901322555981888) (lf 2751782947) (lf 2751782947)) (node (lf 127008023044231) (lf 7674737332057157451802) (lf 127008023044231) (lf 127008023044231)) (lf 909421) (lf 3187075)))) (node (node (node (node (lf 89070240841860) (lf 7822122132363240767512) (lf 89070240841860) (lf 89070240841860)) (node (lf 128104447402149) (lf 1135043458961997944) (lf 128104447402149) (lf 128104447402149)) (node (lf 745551) (lf 8117306070738196004896) (lf 745551) (lf 745551)) (lf 2056403)) (node (node (lf 945853788618670227) (lf 7084333436405832597532) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1482931) (lf 1044942872669356083) (lf 1482931) (lf 1482931)) (node (lf 8120885273) (lf 8707745998485074772004) (lf 8120885273) (lf 8120885273)) (lf 141304224719085)) (node (node (lf 4093911069) (lf 954873083440300072) (lf 4093911069) (lf 4093911069)) (node (lf 1548349) (lf 1062924286098227208) (lf 1548349) (lf 1548349)) (node (lf 70925010313249) (lf 9445615774628938547260) (lf 70925010313249) (lf 70925010313249)) (lf 1157563659344150720)) (node (node (lf 123708011454623) (lf 1008916279371497518) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819325087) (lf 8707754993589701623822) (lf 12819325087) (lf 12819325087)) (node (lf 7047274537) (lf 8781650087062056714310) (lf 7047274537) (lf 7047274537)) (lf 3260741))) (node (node (node (lf 13355835527) (lf 9150359763266782461976) (lf 13355835527) (lf 13355835527)) (node (lf 3020251173) (lf 891811141637423112) (lf 3020251173) (lf 3020251173)) (node (lf 5436465167) (lf 7674728328156437577760) (lf 5436465167) (lf 5436465167)) (lf 16712114357)) (node (node (lf 10671546515) (lf 8265006121918684200988) (lf 10671546515) (lf 10671546515)) (node (lf 93696104730989123072213014) (lf 999913472794427443) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 53332555767837) (lf 8560289139485441769508) (lf 53332555767837) (lf 53332555767837)) (lf 115457138711701987074490430)) (node (node (lf 18144022454287) (lf 9371954888128416448552) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723839311901) (lf 8707754990291166740488) (lf 68723839311901) (lf 68723839311901)) (node (lf 6913040483) (lf 8707863105269526151228) (lf 6913040483) (lf 6913040483)) (lf 3162383)) (node (node (lf 1017911383462019235) (lf 8265006135112823734324) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 141300197695649) (lf 8707908115977032499214) (lf 141300197695649) (lf 141300197695649)) (node (lf 1117020816129196200) (lf 9445732879214366670928) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3342673))) (node (node (node (lf 13490135177) (lf 8265105198911463276568) (lf 13490135177) (lf 13490135177)) (node (lf 130304812884133) (lf 936836688792412192) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430134419) (lf 8707800039481580060704) (lf 14430134419) (lf 14430134419)) (lf 8658034793)) (node (node (lf 828750302635278472) (lf 9150611967044938924060) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3825639449) (lf 1153049059969204328) (lf 3825639449) (lf 3825639449)) (node (lf 69825498701903) (lf 999906875724562474) (lf 69825498701903) (lf 69825498701903)) (lf 70927023841377)) (node (node (lf 87421577519247) (lf 900822191598682156) (lf 87421577519247) (lf 87421577519247)) (node (lf 103916399599773) (lf 5903651735997144842254) (lf 103916399599773) (lf 103916399599773)) (node (lf 125909316706469) (lf 8560226106682844512324) (lf 125909316706469) (lf 125909316706469)) (lf 3178785)) (node (node (lf 125905692598437) (lf 1008916280579457088) (lf 125905692598437) (lf 125905692598437)) (node (lf 13490495621) (lf 7674584209669826576410) (lf 13490495621) (lf 13490495621)) (node (lf 15906676909) (lf 9445804943405474496604) (lf 15906676909) (lf 15906676909)) (lf 3285391))) (node (node (node (lf 10805698697) (lf 7084306414808068325404) (lf 10805698697) (lf 10805698697)) (node (lf 130853629116558) (lf 129754385449002) (lf 130853629116558) (lf 130853629116558)) (node (lf 1761367) (lf 9445795903220870905888) (lf 1761367) (lf 1761367)) (lf 17114816699)) (node (node (lf 102265051635858) (lf 1144024267119116318) (lf 102265051635858) (lf 102265051635858)) (node (lf 16711622809) (lf 7674566185375712411656) (lf 16711622809) (lf 16711622809)) (node (lf 1843297) (lf 1044956066809085994) (lf 1843297) (lf 1843297)) (lf 8657838145)) (node (node (lf 35736342732825) (lf 7896161321232462676012) (lf 35736342732825) (lf 35736342732825)) (node (lf 9298023808194401632412) (lf 1062927584633110542) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 108203214782563847118798918) (lf 8781713136357328388164) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359031)) (node (node (lf 11745435815) (lf 963886881912307796) (lf 11745435815) (lf 11745435815)) (node (lf 126458200121478) (lf 8191291202118238208026) (lf 126458200121478) (lf 126458200121478)) (lf 8657936489) (lf 3416479))))) (node (node (node (node (node (lf 286727) (lf 3441023) (lf 286727) (lf 286727)) (node (lf 15503581351) (lf 1008923977697722454) (lf 15503581351) (lf 15503581351)) (node (lf 114912455614601) (lf 8191345245313766752282) (lf 114912455614601) (lf 114912455614601)) (lf 860241)) (node (node (lf 13959807112) (lf 9150341751067296202780) (lf 13959807112) (lf 13959807112)) (node (lf 385069) (lf 936852081955274803) (lf 385069) (lf 385069)) (node (lf 122609976533143) (lf 990882084149346340) (lf 122609976533143) (lf 122609976533143)) (lf 70926889492573)) (node (node (lf 33537319477275) (lf 900814494748737576) (lf 33537319477275) (lf 33537319477275)) (node (lf 94905178124558541550665770) (lf 8781370829800298774536) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510338129) (lf 1062977062656868394) (lf 6510338129) (lf 6510338129)) (lf 141304358969537)) (node (node (lf 10625756950164884652056) (lf 9150548925446248644652) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4362592303) (lf 7305793436785970806798) (lf 4362592303) (lf 4362592303)) (node (lf 131407277777063) (lf 8560226107782356140102) (lf 131407277777063) (lf 131407277777063)) (lf 3178813))) (node (node (node (lf 1006706695) (lf 7084261376612771282968) (lf 1006706695) (lf 1006706695)) (node (lf 128105521160329) (lf 8486511196778003169364) (lf 128105521160329) (lf 128105521160329)) (node (lf 1486246157188972610) (lf 936836688792338464) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 9224480056518695862450)) (node (node (lf 1243039678521868306) (lf 7084360458003596869660) (lf 1243039678521868306) (lf 1243039678521868306)) (node (lf 4094074917) (lf 1071964475467087940) (lf 4094074917) (lf 4094074917)) (node (lf 1549304248956272724) (lf 8707755005684329529380) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 139104664527037)) (node (node (lf 6241624093) (lf 1117002670025932840) (lf 6241624093) (lf 6241624093)) (node (lf 33539064504365) (lf 8707709954294892953608) (lf 33539064504365) (lf 33539064504365)) (node (lf 141302345490653) (lf 9445624781828193304636) (lf 141302345490653) (lf 141302345490653)) (lf 3383707)) (node (node (lf 123708011454621) (lf 1144024268192858158) (lf 123708011454621) (lf 123708011454621)) (node (lf 1581121) (lf 8707800029585975410702) (lf 1581121) (lf 1581121)) (node (lf 8121032745) (lf 8781713137456840015942) (lf 8121032745) (lf 8121032745)) (lf 3227975))) (node (node (node (lf 1188972293469052934) (lf 900825488791437336) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 59926403964965) (lf 1071955126732570632) (lf 59926403964965) (lf 59926403964965)) (node (lf 6375989263) (lf 8781532972581023940640) (lf 6375989263) (lf 6375989263)) (lf 16443416757)) (node (node (lf 7895918115861830975622) (lf 1026930676673052700) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023609) (lf 1044949470746050640) (lf 2023609) (lf 2023609)) (node (lf 12839492374438441861148) (lf 882808885621522474) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304358756543)) (node (node (lf 86441664369572614550765582) (lf 9372062974519473537064) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 95507501207548606221221916) (lf 8781587002582412951560) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 126459139874978) (lf 9445795918614033694780) (lf 126459139874978) (lf 126459139874978)) (lf 3195157)) (node (node (lf 10773132750418941878306) (lf 1144024268595511348) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1153027620096901280) (lf 9445804900524521013262) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 7315742763) (lf 9445795929609149972560) (lf 7315742763) (lf 7315742763)) (lf 3178845))) (node (node (node (lf 2195500) (lf 9298275989428408090648) (lf 2195500) (lf 2195500)) (node (lf 1433647) (lf 891811143516471332) (lf 1433647) (lf 1433647)) (node (lf 6241820755) (lf 8707854082677108604960) (lf 6241820755) (lf 6241820755)) (lf 1153058410315284712)) (node (node (lf 50031738740763) (lf 900812295054360606) (lf 50031738740763) (lf 50031738740763)) (node (lf 8120639529) (lf 1153052358504087662) (lf 8120639529) (lf 8120639529)) (node (lf 105785658228184424664186958) (lf 936857579513495594) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 8658083937)) (node (node (lf 7010483411371519295630) (lf 7896071249239915102252) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139101174472885) (lf 8117288046444081840142) (lf 139101174472885) (lf 139101174472885)) (node (lf 134706081079461) (lf 8560280149878373056580) (lf 134706081079461) (lf 134706081079461)) (lf 3162407)) (node (node (lf 125906229436549) (lf 1144024269400817728) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630279) (lf 8117414153830718210074) (lf 1630279) (lf 1630279)) (node (lf 110621361574202983892762670) (lf 8781713156148537688168) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3473779)))) (node (node (node (node (lf 1161964990027153414) (lf 1144000075715338268) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 2751782949) (lf 1117015866312949856) (lf 2751782949) (lf 2751782949)) (node (lf 128107132035209) (lf 9445723842328297963546) (lf 128107132035209) (lf 128107132035209)) (lf 2023669)) (node (node (lf 1204243) (lf 7084324429206577840156) (lf 1204243) (lf 1204243)) (node (lf 4362444841) (lf 1071960077420576828) (lf 4362444841) (lf 4362444841)) (node (lf 1108007568553853078) (lf 8117414159328276348964) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 114852675792889672658419772)) (node (node (lf 6241361947) (lf 9297933724652820332584) (lf 6241361947) (lf 6241361947)) (node (lf 138001394393243) (lf 7674584199774221926408) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332689952801) (lf 1153052355081388074) (lf 53332689952801) (lf 53332689952801)) (lf 141304224555201)) (node (node (lf 10805829789) (lf 9371954890327439704108) (lf 10805829789) (lf 10805829789)) (node (lf 8523341871) (lf 8560172033800502018062) (lf 8523341871) (lf 8523341871)) (node (lf 9076843046387410583718) (lf 8191345269503022563398) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408193))) (node (node (node (lf 4765048839) (lf 7084306412609045069848) (lf 4765048839) (lf 4765048839)) (node (lf 1044936279962468488) (lf 9298276029010826690656) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1810629) (lf 7231970441589584003104) (lf 1810629) (lf 1810629)) (lf 8389566549)) (node (node (lf 2080579607) (lf 9297969746852769595420) (lf 2080579607) (lf 2080579607)) (node (lf 134702859493557) (lf 999907980940656710) (lf 134702859493557) (lf 134702859493557)) (node (lf 6376104027) (lf 8707800041680603316260) (lf 6376104027) (lf 6376104027)) (lf 9445872513900345000124)) (node (node (lf 121508719730843) (lf 8265096200508301541416) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570860077) (lf 8117450172732132589576) (lf 68723570860077) (lf 68723570860077)) (node (lf 141302345474209) (lf 8707800054874742849596) (lf 141302345474209) (lf 141302345474209)) (lf 3326217)) (node (node (lf 15101075617) (lf 9298167915131978907694) (lf 15101075617) (lf 15101075617)) (node (lf 8657575969) (lf 8560280120191559106574) (lf 8657575969) (lf 8657575969)) (node (lf 136904835915945) (lf 8560280156475442823248) (lf 136904835915945) (lf 136904835915945)) (lf 3260747))) (node (node (node (lf 10268778631) (lf 963880281621315608) (lf 10268778631) (lf 10268778631)) (node (lf 4094009381) (lf 936826795805245454) (lf 4094009381) (lf 4094009381)) (node (lf 184724396580942) (lf 8560181050895361425440) (lf 184724396580942) (lf 184724396580942)) (lf 974951)) (node (node (lf 204809) (lf 8265096193911231774748) (lf 204809) (lf 204809)) (node (lf 1564839) (lf 1071971072536854608) (lf 1564839) (lf 1564839)) (node (lf 14832803997) (lf 999902477677985834) (lf 14832803997) (lf 14832803997)) (lf 9445881521099734106302)) (node (node (lf 105014166282395) (lf 6862999537914772619308) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115557187765) (lf 8707854069482969071624) (lf 106115557187765) (lf 106115557187765)) (node (lf 57731139018789) (lf 8191246189211708604484) (lf 57731139018789) (lf 57731139018789)) (lf 3162395)) (node (node (lf 99517145063587) (lf 8265006138411358617658) (lf 99517145063587) (lf 99517145063587)) (node (lf 1613893) (lf 7231844337501482516506) (lf 1613893) (lf 1613893)) (node (lf 1941613) (lf 8781650099156684619868) (lf 1941613) (lf 1941613)) (lf 3318163))) (node (node (node (lf 1215997190170861574) (lf 7895918118056491204636) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 7449468971) (lf 1071955128611618852) (lf 7449468971) (lf 7449468971)) (node (lf 696389) (lf 8707863089876363362336) (lf 696389) (lf 696389)) (lf 1153058410315186360)) (node (node (lf 10404369013426366930962) (lf 7895981169550786134046) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12416622745) (lf 8707502788712033533960) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862815) (lf 990906273405468714) (lf 140202833862815) (lf 140202833862815)) (lf 70926889590881)) (node (node (lf 1318945) (lf 9298023798844391161900) (lf 1318945) (lf 1318945)) (node (lf 103915996946589) (lf 7674584203072756809742) (lf 103915996946589) (lf 103915996946589)) (node (lf 9003074085041039229092) (lf 8560289157077627813956) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3211569)) (node (node (lf 8412526037914533249156) (lf 8486511185782886891584) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12027736550504384708614) (lf 8560172040397571784730) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 17047609518) (lf 3408249)))) (node (node (node (node (lf 1204359) (lf 6420169582758764707864) (lf 1204359) (lf 1204359)) (node (lf 3825541129) (lf 1117018065336205412) (lf 3825541129) (lf 3825541129)) (node (lf 1044949476249747592) (lf 9445795899922336022554) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 2007219)) (node (node (lf 10403111059) (lf 9150359765465805717532) (lf 10403111059) (lf 10403111059)) (node (lf 1369129474180087848) (lf 936856486645727300) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 5839167513) (lf 8117450188125295378468) (lf 5839167513) (lf 5839167513)) (lf 141304224768237)) (node (node (lf 270365) (lf 900822191330246696) (lf 270365) (lf 270365)) (node (lf 9224227824150620029082) (lf 882780298319052808) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510321697) (lf 8191237177614407335996) (lf 6510321697) (lf 6510321697)) (lf 9482770506747171569856)) (node (node (lf 106113677910169) (lf 900822191732899886) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575583) (lf 7674737325460087685134) (lf 12953575583) (lf 12953575583)) (node (lf 66527500755045) (lf 9445723866517553774662) (lf 66527500755045) (lf 66527500755045)) (lf 3178821))) (node (node (node (lf 13355786375) (lf 7822194189957278826520) (lf 13355786375) (lf 13355786375)) (node (lf 10994736881380318609451) (lf 9372081032898448162936) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 5436465223) (lf 8707709967489032486944) (lf 5436465223) (lf 5436465223)) (lf 16980582645)) (node (node (lf 10671562903) (lf 9150422815860589019164) (lf 10671562903) (lf 10671562903)) (node (lf 9002857885867424759972) (lf 1112518863621029958) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6376087579) (lf 8560280132286187012132) (lf 6376087579) (lf 6376087579)) (lf 2089087)) (node (node (lf 120958896808090) (lf 8412724196293774934056) (lf 120958896808090) (lf 120958896808090)) (node (lf 68723839311925) (lf 8781532959386884407304) (lf 68723839311925) (lf 68723839311925)) (node (lf 1153045214564843680) (lf 8560280145480326545468) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3260685)) (node (node (lf 2886000675) (lf 8264979113515059462196) (lf 2886000675) (lf 2886000675)) (node (lf 106115557171361) (lf 8707863079980758712334) (lf 106115557171361) (lf 106115557171361)) (node (lf 1117020816129425608) (lf 8560289163674697580624) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3211601))) (node (node (node (lf 13490004101) (lf 7896161310237346398232) (lf 13490004101) (lf 13490004101)) (node (lf 892973) (lf 98417028448288) (lf 892973) (lf 892973)) (node (lf 102157552558725185994768402) (lf 8117504229121800667168) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 2023655)) (node (node (lf 87971199107208) (lf 9298167905236374257692) (lf 87971199107208) (lf 87971199107208)) (node (lf 9076653869361316282518) (lf 1153042462899437660) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1826911) (lf 891820483057057834) (lf 1826911) (lf 1826911)) (lf 2105473)) (node (node (lf 105014166282383) (lf 9150395803058917769260) (lf 105014166282383) (lf 105014166282383)) (node (lf 103916399665325) (lf 8707908112678497615880) (lf 103916399665325) (lf 103916399665325)) (node (lf 128108474425541) (lf 9445624786226239815748) (lf 128108474425541) (lf 128108474425541)) (lf 3440927)) (node (node (lf 125906229436579) (lf 8265096210403906191418) (lf 125906229436579) (lf 125906229436579)) (node (lf 1459221260487139394) (lf 8560009910810986151962) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 68726792429613) (lf 9445777921807710224476) (lf 68726792429613) (lf 68726792429613)) (lf 3359079))) (node (node (node (lf 11745222791) (lf 6346436651858344083484) (lf 11745222791) (lf 11745222791)) (node (lf 131404458745999) (lf 114361222430762) (lf 131404458745999) (lf 131404458745999)) (node (lf 134155184283858) (lf 8781695102167609573408) (lf 134155184283858) (lf 134155184283858)) (lf 8255266875)) (node (node (lf 837756402579759250) (lf 900825489194090526) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711688377) (lf 720650709988802568) (lf 16711688377) (lf 16711688377)) (node (lf 139653010940062) (lf 1071971067906097194) (lf 139653010940062) (lf 139653010940062)) (lf 8658034785)) (node (node (lf 35736342749209) (lf 1117002670294368300) (lf 35736342749209) (lf 35736342749209)) (node (lf 7084401006900703232156) (lf 882783596853936142) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9003074085041038983332) (lf 8707908145663846449220) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3424565)) (node (node (lf 2751782919) (lf 9298276011418640646208) (lf 2751782919) (lf 2751782919)) (node (lf 126458200129735) (lf 8117459189826991996954) (lf 126458200129735) (lf 126458200129735)) (lf 909417) (lf 3219847)))) (node (node (node (node (lf 11074084997) (lf 8264843990133075312664) (lf 11074084997) (lf 11074084997)) (node (lf 128104447402121) (lf 1144050658216755320) (lf 128104447402121) (lf 128104447402121)) (node (lf 876623) (lf 8560027928508030550048) (lf 876623) (lf 876623)) (lf 2056371)) (node (node (lf 3557007385) (lf 900815593455075356) (lf 3557007385) (lf 3557007385)) (node (lf 1532083) (lf 1044942877702815812) (lf 1532083) (lf 1532083)) (node (lf 8120967253) (lf 8781532974780047196196) (lf 8120967253) (lf 8120967253)) (lf 141304224719037)) (node (node (lf 6241394717) (lf 963880282695057448) (lf 6241394717) (lf 6241394717)) (node (lf 35738222026805) (lf 7231970428395444469768) (lf 35738222026805) (lf 35738222026805)) (node (lf 8657838161) (lf 7674737350748855124028) (lf 8657838161) (lf 8657838161)) (lf 3162371)) (node (node (lf 10805813401) (lf 1026930677881012270) (lf 10805813401) (lf 10805813401)) (node (lf 17114325179) (lf 8781541969884674048014) (lf 17114325179) (lf 17114325179)) (node (lf 66527500754985) (lf 9445732873716808532038) (lf 66527500754985) (lf 66527500754985)) (lf 3293509))) (node (node (node (lf 13355901063) (lf 9371720692151699734552) (lf 13355901063) (lf 13355901063)) (node (lf 4094009387) (lf 990890333439754248) (lf 4094009387) (lf 4094009387)) (node (lf 6375989319) (lf 8117450185926272122912) (lf 6375989319) (lf 6375989319)) (lf 16980549861)) (node (node (lf 14429642899) (lf 9150449837458353291292) (lf 14429642899) (lf 14429642899)) (node (lf 1515699) (lf 999913478498795600) (lf 1515699) (lf 1515699)) (node (lf 68725987057693) (lf 8707908128071660404772) (lf 68725987057693) (lf 68725987057693)) (lf 141304358985967)) (node (node (lf 52229017165851) (lf 8486529186987256873000) (lf 52229017165851) (lf 52229017165851)) (node (lf 33538661785629) (lf 8117504215927661133832) (lf 33538661785629) (lf 33538661785629)) (node (lf 7181492323) (lf 9445732868219250393148) (lf 7181492323) (lf 7181492323)) (lf 3211535)) (node (node (lf 1351717) (lf 9298023803242437673012) (lf 1351717) (lf 1351717)) (node (lf 869299194305118368) (lf 8781695092272004923406) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1117020815994978472) (lf 8707908152260916215888) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3162451))) (node (node (node (lf 13490266249) (lf 9150548914451132366872) (lf 13490266249) (lf 13490266249)) (node (lf 12617883812) (lf 936836691409895456) (lf 12617883812) (lf 12617883812)) (node (lf 117661972979858) (lf 8781587015776552484896) (lf 117661972979858) (lf 117661972979858)) (lf 113643749955258445950943288)) (node (node (lf 101165808427144) (lf 9150620974244193681436) (lf 101165808427144) (lf 101165808427144)) (node (lf 8120639541) (lf 1071986465699643500) (lf 8120639541) (lf 8120639541)) (node (lf 53332689936415) (lf 1044942872669356074) (lf 53332689936415) (lf 53332689936415)) (lf 70927023841345)) (node (node (lf 105014032031887) (lf 8264979109117012951084) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100906021037) (lf 7674539167076483022862) (lf 139100906021037) (lf 139100906021037)) (node (lf 130307766132901) (lf 8707800059272789360708) (lf 130307766132901) (lf 130307766132901)) (lf 3211553)) (node (node (lf 125906229469349) (lf 1026930679088971840) (lf 125906229469349) (lf 125906229469349)) (node (lf 125908377215173) (lf 936833390257455130) (lf 125908377215173) (lf 125908377215173)) (node (lf 16980484269) (lf 8707908159957497610334) (lf 16980484269) (lf 16980484269)) (lf 3309935))) (node (node (node (lf 14026924169) (lf 900812294920142876) (lf 14026924169) (lf 14026924169)) (node (lf 130854635823246) (lf 130853897093162) (lf 130854635823246) (lf 130854635823246)) (node (lf 6376054855) (lf 9445804910420125663264) (lf 6376054855) (lf 6376054855)) (lf 139654890217658)) (node (node (lf 102265185853586) (lf 6420241649148895789096) (lf 102265185853586) (lf 102265185853586)) (node (lf 9150449853405299277976) (lf 8117288043145546956808) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6510338141) (lf 1062970465587003434) (lf 6510338141) (lf 6510338141)) (lf 141304359002361)) (node (node (lf 53328528777241) (lf 8265096202707324796972) (lf 53328528777241) (lf 53328528777241)) (node (lf 9298010295745849426076) (lf 7231970431693979353102) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 108203214782563847118798886) (lf 9445795923012080205892) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424567)) (node (node (lf 15503532199) (lf 1008922878186094676) (lf 15503532199) (lf 15503532199)) (node (lf 114912455614661) (lf 8560226083593100328986) (lf 114912455614661) (lf 114912455614661)) (lf 893033) (lf 3441021))))) (node (node (node (node (node (lf 286739) (lf 3473791) (lf 286739) (lf 286739)) (node (lf 15503515783) (lf 1117010368754810966) (lf 15503515783) (lf 15503515783)) (node (lf 128106595147913) (lf 8560280126788628873242) (lf 128106595147913) (lf 128106595147913)) (lf 1056849)) (node (node (lf 13959954574) (lf 6420241642551826022428) (lf 13959954574) (lf 13959954574)) (node (lf 4362461225) (lf 936852088599216188) (lf 4362461225) (lf 4362461225)) (node (lf 1108007568553951430) (lf 1062939679261016100) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 70926889492541)) (node (node (lf 51129505521691) (lf 7822194198753371848744) (lf 51129505521691) (lf 51129505521691)) (node (lf 94905178124558541550665754) (lf 9445453616455050592264) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8657838175) (lf 1153049056546455594) (lf 8657838175) (lf 8657838175)) (lf 141304358772929)) (node (node (lf 10625756967207516225564) (lf 9371909854331165917228) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4362592287) (lf 7674728318260832927758) (lf 4362592287) (lf 4362592287)) (node (lf 128108608413863) (lf 8707800060372300988486) (lf 128108608413863) (lf 128108608413863)) (lf 3309885))) (node (node (node (lf 4764803079) (lf 900806797093486616) (lf 4764803079) (lf 4764803079)) (node (lf 828755251310133384) (lf 9150593983432754987092) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1712325) (lf 990879885126090784) (lf 1712325) (lf 1712325)) (lf 8389599349)) (node (node (lf 1243039680132481042) (lf 900818891990007836) (lf 1243039680132481042) (lf 1243039680132481042)) (node (lf 7852171301) (lf 936857586157355078) (lf 7852171301) (lf 7852171301)) (node (lf 1549291054145634328) (lf 8117504231320823922724) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 139104127525053)) (node (node (lf 6241624093) (lf 1135017068535447592) (lf 6241624093) (lf 6241624093)) (node (lf 33539064504349) (lf 9445579717244617195528) (lf 33539064504349) (lf 33539064504349)) (node (lf 123710025212065) (lf 8117504244514963456060) (lf 123710025212065) (lf 123710025212065)) (lf 3178761)) (node (node (lf 12953329817) (lf 8265096203806836424750) (lf 12953329817) (lf 12953329817)) (node (lf 4362575905) (lf 8781587005880947834894) (lf 4362575905) (lf 4362575905)) (node (lf 136904835916005) (lf 9445795924111591833670) (lf 136904835916005) (lf 136904835916005)) (lf 3342663))) (node (node (node (lf 145137145552902) (lf 7822284261949826400280) (lf 145137145552902) (lf 145137145552902)) (node (lf 4094009387) (lf 1153019920025387016) (lf 4094009387) (lf 4094009387)) (node (lf 7449731087) (lf 9445615759235775758368) (lf 7449731087) (lf 7449731087)) (lf 9298276040562678857908)) (node (node (lf 1253401) (lf 1117002669220626460) (lf 1253401) (lf 1253401)) (node (lf 1564851) (lf 1062963868517138483) (lf 1564851) (lf 1564851)) (node (lf 12839492372788973043740) (lf 891816085010481194) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 140204578824415)) (node (node (lf 86441664369572064459407374) (lf 9372080988917983051816) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 95509714830349899919622172) (lf 9445669789237164769288) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1876069) (lf 9445804925813288452156) (lf 1876069) (lf 1876069)) (lf 3227925)) (node (node (lf 10773348923201055662114) (lf 8486511179185817124916) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 565315) (lf 6051252716781923729434) (lf 565315) (lf 565315)) (node (lf 7449960491) (lf 9445804936808404729936) (lf 7449960491) (lf 7449960491)) (lf 3277149))) (node (node (node (lf 17985536028) (lf 6346391615862070296604) (lf 17985536028) (lf 17985536028)) (node (lf 3154468903) (lf 990890335318802468) (lf 3154468903) (lf 3154468903)) (node (lf 6241820741) (lf 8781641058972081029152) (lf 6241820741) (lf 6241820741)) (lf 9445854497302812360888)) (node (node (lf 10404224882845128286226) (lf 6641602572536254922782) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 8120639513) (lf 5903597689503081414664) (lf 8120639513) (lf 8120639513)) (node (lf 105784551419033653416149022) (lf 990900775847247914) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 8658083905)) (node (node (lf 8191210140627843104918) (lf 8265006130714777223212) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557073053) (lf 8707583856803861233678) (lf 106115557073053) (lf 106115557073053)) (node (lf 130307497435301) (lf 8707854102468317904964) (lf 130307497435301) (lf 130307497435301)) (lf 3162411)) (node (node (lf 6641602578041397330052) (lf 8265096213702441074752) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027736550504854511682) (lf 7305793443383040573466) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 140203773452463) (lf 9445795942803289505896) (lf 140203773452463) (lf 140203773452463)) (lf 3539315)))) (node (node (node (node (lf 1106053) (lf 5829873772398985314328) (lf 1106053) (lf 1106053)) (node (lf 2751782921) (lf 1135030264822464608) (lf 2751782921) (lf 2751782921)) (node (lf 1044949476249747652) (lf 8707863086577828479002) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 2056437)) (node (node (lf 188435) (lf 900814493943431196) (lf 188435) (lf 188435)) (node (lf 368681) (lf 891820483057057843) (lf 368681) (lf 368681)) (node (lf 9076798001593970114710) (lf 8707709969688055742500) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 114852675792889672658288700)) (node (node (lf 4093878299) (lf 900815594260381736) (lf 4093878299) (lf 4093878299)) (node (lf 138001528610971) (lf 8117306057544056471560) (lf 138001528610971) (lf 138001528610971)) (node (lf 70925010329633) (lf 7305793462074738245692) (lf 70925010329633) (lf 70925010329633)) (lf 141303956119745)) (node (node (lf 106113677910173) (lf 9372062976718496792620) (lf 106113677910173) (lf 106113677910173)) (node (lf 8523341855) (lf 8707745986390446866446) (lf 8523341855) (lf 8523341855)) (node (lf 9076870067985174806694) (lf 8560280150977884684358) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506497))) (node (node (node (lf 9597689991) (lf 8264898033328603856920) (lf 9597689991) (lf 9597689991)) (node (lf 1044936279962452104) (lf 9372063005305799114848) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1941701) (lf 7674692299359418548256) (lf 1941701) (lf 1941701)) (lf 8389566517)) (node (node (lf 2080563219) (lf 7084387479601361141788) (lf 2080563219) (lf 2080563219)) (node (lf 134702591025317) (lf 1044943977214443590) (lf 134702591025317) (lf 134702591025317)) (node (lf 6241869907) (lf 8781587017975575740452) (lf 6241869907) (lf 6241869907)) (lf 9445872513899808129212)) (node (node (lf 121508719763613) (lf 9150539916047970631720) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570860061) (lf 8191237149027105013768) (lf 68723570860061) (lf 68723570860061)) (node (lf 1153045214564942032) (lf 8781587031169715273788) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3178765)) (node (node (lf 8265006124671624773784) (lf 9371954891426951331886) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 96718788228421268288241696) (lf 8707854072781503954958) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 128108608430249) (lf 8707854109065387671632) (lf 128108608430249) (lf 128108608430249)) (lf 3293515))) (node (node (node (lf 13490004103) (lf 1008916277895102488) (lf 13490004103) (lf 13490004103)) (node (lf 368677) (lf 1062947927880466446) (lf 368677) (lf 368677)) (node (lf 1712329) (lf 8707755003485306273824) (lf 1712329) (lf 1712329)) (lf 974935)) (node (node (lf 2214797321) (lf 8265105201110486532124) (lf 2214797321) (lf 2214797321)) (node (lf 1564823) (lf 999920075568562268) (lf 1564823) (lf 1564823)) (node (lf 139103053717661) (lf 1062952873400696874) (lf 139103053717661) (lf 139103053717661)) (lf 9445881521099733975230)) (node (node (lf 122606352326811) (lf 7084360466799689891884) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115557187757) (lf 8781641045777941495816) (lf 106115557187757) (lf 106115557187757)) (node (lf 59930162274341) (lf 8560181070686570725444) (lf 59930162274341) (lf 59930162274341)) (lf 3195163)) (node (node (lf 125905424130211) (lf 9298023806540972556346) (lf 125905424130211) (lf 125905424130211)) (node (lf 1459221260487139394) (lf 7305631313796454940698) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 8389501035) (lf 9445732885811436437596) (lf 8389501035) (lf 8389501035)) (lf 3514795))) (node (node (node (lf 1216014782356905990) (lf 8264852999531353325596) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 7449468943) (lf 1153019921904435236) (lf 7449468943) (lf 7449468943)) (node (lf 6241820741) (lf 8781650066171335786528) (lf 6241820741) (lf 6241820741)) (lf 8523849851)) (node (node (lf 10404369013426501148690) (lf 8264916051025648255006) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 16711622837) (lf 5903651732698609958920) (lf 16711622837) (lf 16711622837)) (node (lf 140202699579551) (lf 999913472794427434) (lf 140202699579551) (lf 140202699579551)) (lf 70926889590849)) (node (node (lf 18144022470681) (lf 9371810775139363586092) (lf 18144022470681) (lf 18144022470681)) (node (lf 139100905971885) (lf 8117306060842591354894) (lf 139100905971885) (lf 139100905971885)) (node (lf 8707908163813707907236) (lf 8707863109667572662340) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3309873)) (node (node (lf 8412526040113556504708) (lf 9150593972437638709312) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768159698950) (lf 8707745992987516633114) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 139654017630382) (lf 3449251)))) (node (node (node (node (lf 1335431) (lf 7084252369413516525592) (lf 1335431) (lf 1335431)) (node (lf 7046766601) (lf 1144039663100477540) (lf 7046766601) (lf 7046766601)) (node (lf 1044949476249731208) (lf 738678302637850656) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 2056439)) (node (node (lf 14161207443) (lf 9297933718055750565916) (lf 14161207443) (lf 14161207443)) (node (lf 434227) (lf 1112503470323793988) (lf 434227) (lf 434227)) (node (lf 8120967255) (lf 8191237164420267802660) (lf 8120967255) (lf 8120967255)) (lf 141304224768221)) (node (node (lf 4093911069) (lf 900825489865179176) (lf 4093911069) (lf 4093911069)) (node (lf 1126003273486450842) (lf 936823494652805128) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 70925010313297) (lf 8560172059089269456956) (lf 70925010313297) (lf 70925010313297)) (lf 1157564759124213952)) (node (node (lf 12953329823) (lf 900825490267832366) (lf 12953329823) (lf 12953329823)) (node (lf 17114341567) (lf 8117459183229922230286) (lf 17114341567) (lf 17114341567)) (node (lf 57731273498665) (lf 8560289158177139441734) (lf 57731273498665) (lf 57731273498665)) (lf 3195205))) (node (node (node (lf 10134610055) (lf 7895981166252251250712) (lf 10134610055) (lf 10134610055)) (node (lf 10994736881380184383522) (lf 720650710592782344) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 6376005711) (lf 9445579730438756728864) (lf 6376005711) (lf 6376005711)) (lf 16712114405)) (node (node (lf 10268893319) (lf 9297996768450533867548) (lf 10268893319) (lf 10268893319)) (node (lf 1098981675520925874) (lf 1153030368271532102) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1810525) (lf 8707854084876131860516) (lf 1810525) (lf 1810525)) (lf 115457138711704186634747966)) (node (node (lf 120958896832669) (lf 9150593959243499175976) (lf 120958896832669) (lf 120958896832669)) (node (lf 35738221912093) (lf 9445615746041636225032) (lf 35738221912093) (lf 35738221912093)) (node (lf 1153045214430625952) (lf 8707854098070271393852) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3293453)) (node (node (lf 11208532131) (lf 9297996781644673400884) (lf 11208532131) (lf 11208532131)) (node (lf 141300197728441) (lf 8781650056275731136526) (lf 141300197728441) (lf 141300197728441)) (node (lf 1117020816129425576) (lf 8707863116264642429008) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3244369))) (node (node (node (lf 92919001325701) (lf 8265096191712208519192) (lf 92919001325701) (lf 92919001325701)) (node (lf 4094009381) (lf 1112492472791433248) (lf 4094009381) (lf 4094009381)) (node (lf 14430150867) (lf 8191291205416773091360) (lf 14430150867) (lf 14430150867)) (lf 2023639)) (node (node (lf 101165808427158) (lf 9371954881531346681884) (lf 101165808427158) (lf 101165808427158)) (node (lf 1515577) (lf 1044957171353976926) (lf 1515577) (lf 1515577)) (node (lf 69825498701911) (lf 936856480001851434) (lf 69825498701911) (lf 69825498701911)) (lf 70927023841401)) (node (node (lf 122606352326799) (lf 9297969755648862617644) (lf 122606352326799) (lf 122606352326799)) (node (lf 103916399665309) (lf 8781713103371979554824) (lf 103916399665309) (lf 103916399665309)) (node (lf 128108474425509) (lf 8117504248913009967172) (lf 128108474425509) (lf 128108474425509)) (lf 3490079)) (node (node (lf 99517413531813) (lf 9298167921729048674362) (lf 99517413531813) (lf 99517413531813)) (node (lf 14295834821) (lf 8707583863400931000346) (lf 14295834821) (lf 14295834821)) (node (lf 13429788191944845590572) (lf 8781713149551467921500) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3457383))) (node (node (node (lf 11745353871) (lf 6420223628153316507676) (lf 11745353871) (lf 11745353871)) (node (lf 104465350049934) (lf 120958292295722) (lf 104465350049934) (lf 104465350049934)) (node (lf 134154714497220) (lf 9445777888822361391136) (lf 134154714497220) (lf 134154714497220)) (lf 17114833147)) (node (node (lf 86871888846994) (lf 8265006123018195828766) (lf 86871888846994) (lf 86871888846994)) (node (lf 12416524441) (lf 7231844327605877866504) (lf 12416524441) (lf 12416524441)) (node (lf 1144037465621446814) (lf 1153035862406725674) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 8658034753)) (node (node (lf 53328528793625) (lf 1135017068803883052) (lf 53328528793625) (lf 53328528793625)) (node (lf 9298023808194401697964) (lf 936826793187688462) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1892455) (lf 8781695121958818873412) (lf 1892455) (lf 1892455)) (lf 3473717)) (node (node (lf 6912598055) (lf 9372062987713613070400) (lf 6912598055) (lf 6912598055)) (node (lf 117661167575174) (lf 8707755000186771390490) (lf 117661167575174) (lf 117661167575174)) (lf 1056879) (lf 3375485)))) (node (node (node (node (lf 13221568645) (lf 9150287705672744402968) (lf 13221568645) (lf 13221568645)) (node (lf 101716168319113) (lf 1144052857240010876) (lf 101716168319113) (lf 101716168319113)) (node (lf 745539) (lf 846764694902751264) (lf 745539) (lf 745539)) (lf 1859795)) (node (node (lf 5704687641) (lf 9150368772665060474908) (lf 5704687641) (lf 5704687641)) (node (lf 1466531) (lf 1044942873676283972) (lf 1466531) (lf 1466531)) (node (lf 6510256153) (lf 9445615761434799013924) (lf 6510256153) (lf 6510256153)) (lf 141304224653533)) (node (node (lf 51131384602653) (lf 1008916278968844328) (lf 51131384602653) (lf 51131384602653)) (node (lf 35738222026797) (lf 7305757404690416893960) (lf 35738222026797) (lf 35738222026797)) (node (lf 6510223393) (lf 8117459208518689669180) (lf 6510223393) (lf 6510223393)) (lf 3252619)) (node (node (lf 123705863938201) (lf 1035937877135769646) (lf 123705863938201) (lf 123705863938201)) (node (lf 12819226783) (lf 8117504219226196017166) (lf 12819226783) (lf 12819226783)) (node (lf 8121032805) (lf 8707908146763358076998) (lf 8121032805) (lf 8121032805)) (lf 3342661))) (node (node (node (lf 13356032135) (lf 900815593186639896) (lf 13356032135) (lf 13356032135)) (node (lf 368683) (lf 1044933528968298504) (lf 368683) (lf 368683)) (node (lf 7449731143) (lf 8191237162221244547104) (lf 7449731143) (lf 7449731143)) (lf 16980549845)) (node (node (lf 10671546503) (lf 9298023790048298139676) (lf 10671546503) (lf 10671546503)) (node (lf 1564857) (lf 999913474472263760) (lf 1564857) (lf 1564857)) (node (lf 68725718556701) (lf 8781695104366632828964) (lf 68725718556701) (lf 68725718556701)) (lf 141304358985951)) (node (node (lf 52229017165839) (lf 9150611973642008690728) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723570810925) (lf 8191291192222633558024) (lf 68723570810925) (lf 68723570810925)) (node (lf 15504023779) (lf 8707908141265799938108) (lf 15504023779) (lf 15504023779)) (lf 3244303)) (node (node (lf 55528894275619) (lf 954873084245606452) (lf 55528894275619) (lf 55528894275619)) (node (lf 1153027620231151800) (lf 9445777878926756741134) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449976939) (lf 8781695128555888640080) (lf 7449976939) (lf 7449976939)) (lf 3211609))) (node (node (node (lf 110512261243017) (lf 8486511163792654336024) (lf 110512261243017) (lf 110512261243017)) (node (lf 15839109284) (lf 1071944679626792992) (lf 15839109284) (lf 15839109284)) (node (lf 1744981) (lf 9445669802431304302624) (lf 1744981) (lf 1744981)) (lf 141303956283625)) (node (node (lf 1269787) (lf 9298275991627431346204) (lf 1269787) (lf 1269787)) (node (lf 4362543129) (lf 1112519965682810988) (lf 4362543129) (lf 4362543129)) (node (lf 69825498701855) (lf 1062957271447273514) (lf 69825498701855) (lf 69825498701855)) (lf 8658083961)) (node (node (lf 122606218076303) (lf 9297996777246626889772) (lf 122606218076303) (lf 122606218076303)) (node (lf 139100906021021) (lf 8117261024846317568014) (lf 139100906021021) (lf 139100906021021)) (node (lf 134705812644037) (lf 8781587035567761784900) (lf 134705812644037) (lf 134705812644037)) (lf 3277089)) (node (node (lf 125905424130181) (lf 1035937878343729216) (lf 125905424130181) (lf 125905424130181)) (node (lf 15369674949) (lf 990876586591207450) (lf 15369674949) (lf 15369674949)) (node (lf 138554371768492) (lf 9445777922907221852254) (lf 138554371768492) (lf 138554371768492)) (lf 3482023))) (node (node (node (lf 14027071631) (lf 8264898035527627112476) (lf 14027071631) (lf 14027071631)) (node (lf 1071961176664227982) (lf 140749501890602) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 122609976631495) (lf 882795691481841700) (lf 122609976631495) (lf 122609976631495)) (lf 2072701)) (node (node (lf 1286173) (lf 6641602578033813061672) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 8191075019440519381000) (lf 1531963) (lf 1531963)) (node (lf 53332690051153) (lf 1071977664975962154) (lf 53332690051153) (lf 53332690051153)) (lf 141304359002337)) (node (node (lf 53330676293661) (lf 9150539918246993887276) (lf 53330676293661) (lf 53330676293661)) (node (lf 9298023808193998979228) (lf 7674692289463813898254) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 131407277777123) (lf 9445804930211334963268) (lf 131407277777123) (lf 131407277777123)) (lf 3522871)) (node (node (lf 11745419427) (lf 1117009269243183188) (lf 11745419427) (lf 11745419427)) (node (lf 128106595147973) (lf 8707800036183045177370) (lf 128106595147973) (lf 128106595147973)) (lf 1056877) (lf 3539325))))) (node (node (node (node (node (lf 548883) (lf 3539327) (lf 548883) (lf 548883)) (node (lf 8486285992611741450374) (lf 1144031966519083094) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128107132035269) (lf 8707854079378573721626) (lf 128107132035269) (lf 128107132035269)) (lf 1007733)) (node (node (lf 114359947870344) (lf 6641602571436743295004) (lf 114359947870344) (lf 114359947870344)) (node (lf 385065) (lf 936852084572684348) (lf 385065) (lf 385065)) (node (lf 1108007568553951382) (lf 7231970443788607258660) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 70926889361469)) (node (node (lf 237595) (lf 8264916056523206393896) (lf 237595) (lf 237595)) (node (lf 105016045559963) (lf 738665108498317320) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510338081) (lf 1071986461069115434) (lf 6510338081) (lf 6510338081)) (lf 141304224751841)) (node (node (lf 10625756967207516209176) (lf 9150593961442522431532) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4228341791) (lf 8117450176030667472910) (lf 4228341791) (lf 4228341791)) (node (lf 131407143526599) (lf 8781587036667273412678) (lf 131407143526599) (lf 131407143526599)) (lf 3350935))) (node (node (node (lf 4764852231) (lf 8264852997332330070040) (lf 4764852231) (lf 4764852231)) (node (lf 1044936279962468516) (lf 9371954912317672259668) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1810641) (lf 1044923081459843104) (lf 1810641) (lf 1810641)) (lf 8121131109)) (node (node (lf 1243039680132513810) (lf 8264952078723155656732) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 93091568025198314593337380) (lf 1112503470458011718) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12691900407449786155032) (lf 8191291207615796346916) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 9445872513900345131228)) (node (node (lf 103914654638235) (lf 1144024267790204968) (lf 103914654638235) (lf 103914654638235)) (node (lf 68723570860085) (lf 7305793433487435923464) (lf 68723570860085) (lf 68723570860085)) (node (lf 141302345490641) (lf 8191291220809935880252) (lf 141302345490641) (lf 141302345490641)) (lf 3211529)) (node (node (lf 15100813465) (lf 9298113871936450363438) (lf 15100813465) (lf 15100813465)) (node (lf 8657575997) (lf 9445669792535699652622) (lf 8657575997) (lf 8657575997)) (node (lf 128108608659625) (lf 9445804931310846591046) (lf 128108608659625) (lf 128108608659625)) (lf 3162443))) (node (node (node (lf 145138219294726) (lf 8265006119719660945432) (lf 145138219294726) (lf 145138219294726)) (node (lf 59927477723179) (lf 882803942785318926) (lf 59927477723179) (lf 59927477723179)) (node (lf 1712209) (lf 7674737335355692335136) (lf 1712209) (lf 1712209)) (lf 991351)) (node (node (lf 2214797321) (lf 1135017067730141212) (lf 2214797321) (lf 2214797321)) (node (lf 1466535) (lf 1062963873282097232) (lf 1466535) (lf 1466535)) (node (lf 12839492374438441811996) (lf 936852081955274794) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 140203773386943)) (node (node (lf 88521357615255) (lf 7084333445201925619756) (lf 88521357615255) (lf 88521357615255)) (node (lf 95509714816837451367415836) (lf 8191345235418162102280) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 59930430971973) (lf 7674737355146901635140) (lf 59930430971973) (lf 59930430971973)) (lf 3277077)) (node (node (lf 10773348927599370608674) (lf 9298167918430513791028) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 581699) (lf 720660605593452570) (lf 581699) (lf 581699)) (node (lf 7181459499) (lf 8560289170271767347292) (lf 7181459499) (lf 7181459499)) (lf 3342685))) (node (node (node (lf 17985536028) (lf 7084261378811794538524) (lf 17985536028) (lf 17985536028)) (node (lf 4228243499) (lf 1044933530847346724) (lf 4228243499) (lf 4228243499)) (node (lf 7852499029) (lf 9445723845626832846880) (lf 7852499029) (lf 7852499029)) (lf 1153058410315284664)) (node (node (lf 10404368998033204142098) (lf 7084324430306089467934) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12953526453) (lf 7231763262812585050120) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862871) (lf 1062958370958917674) (lf 140202833862871) (lf 140202833862871)) (lf 70927023611969)) (node (node (lf 8191210140627843072142) (lf 8486367059599694495788) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139101174472877) (lf 7231862345302922264590) (lf 139101174472877) (lf 139101174472877)) (node (lf 134705543946405) (lf 8781641078763290329156) (lf 134705543946405) (lf 134705543946405)) (lf 3195179)) (node (node (lf 8412526040113757855906) (lf 8265105220901695832128) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12027664488512300269574) (lf 7674728324857902694426) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 17047609574) (lf 9445804952201567518828) (lf 17047609574) (lf 17047609574)) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 6198808653873847435288) (lf 1204357) (lf 1204357)) (node (lf 2751766537) (lf 1144037464077221984) (lf 2751766537) (lf 2751766537)) (node (lf 936859236700815496) (lf 9445777885523826507802) (lf 936859236700815496) (lf 936859236700815496)) (lf 2007267)) (node (node (lf 221203) (lf 7822194192156302082076) (lf 221203) (lf 221203)) (node (lf 532525) (lf 891820490371940420) (lf 532525) (lf 532525)) (node (lf 6510272597) (lf 7305793448880598712356) (lf 6510272597) (lf 6510272597)) (lf 114852675792889672121417788)) (node (node (lf 6241361947) (lf 900818892795314216) (lf 6241361947) (lf 6241361947)) (node (lf 855787295844221082) (lf 8707601867903835865096) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6510321745) (lf 7674728343549600366652) (lf 6510321745) (lf 6510321745)) (lf 1157564759124410592)) (node (node (lf 123705863954589) (lf 9372080991117006307372) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953575611) (lf 8781532962685419290638) (lf 12953575611) (lf 12953575611)) (node (lf 1908841) (lf 8707854103567829532742) (lf 1908841) (lf 1908841)) (lf 3522881))) (node (node (node (lf 10134560903) (lf 7084324427007554584600) (lf 10134560903) (lf 10134560903)) (node (lf 10994520702001000833058) (lf 9372081019704308629600) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 1941725) (lf 8117414157129253093408) (lf 1941725) (lf 1941725)) (lf 7852564565)) (node (node (lf 5838725143) (lf 900822190524940316) (lf 5838725143) (lf 5838725143)) (node (lf 134702859460773) (lf 1112516664597741638) (lf 134702859460773) (lf 134702859460773)) (node (lf 8255152219) (lf 9445669804630327558180) (lf 8255152219) (lf 8255152219)) (lf 9335178535360133824700)) (node (node (lf 120957017759898) (lf 8265105207707556298792) (lf 120957017759898) (lf 120957017759898)) (node (lf 35738221977645) (lf 8560172030501967134728) (lf 35738221977645) (lf 35738221977645)) (node (lf 1013431976714698912) (lf 9445669817824467091516) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3195149)) (node (node (lf 1335331) (lf 7084387492795500675124) (lf 1335331) (lf 1335331)) (node (lf 106115691421857) (lf 8781641049076476379150) (lf 106115691421857) (lf 106115691421857)) (node (lf 136904835899561) (lf 8781641085360360095824) (lf 136904835899561) (lf 136904835899561)) (lf 3342667))) (node (node (node (lf 92919001325703) (lf 1117002668952191000) (lf 92919001325703) (lf 92919001325703)) (node (lf 499757) (lf 936847139119169562) (lf 499757) (lf 499757)) (node (lf 1843409) (lf 8781541979780278698016) (lf 1843409) (lf 1843409)) (lf 2040055)) (node (node (lf 88520954929289) (lf 9371909845535072895004) (lf 88520954929289) (lf 88520954929289)) (node (lf 1368215) (lf 1044956071842349148) (lf 1368215) (lf 1368215)) (node (lf 16980353181) (lf 1071960072789655594) (lf 16980353181) (lf 16980353181)) (lf 9445881518900173848766)) (node (node (lf 88521357582479) (lf 900818893063749676) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115557187741) (lf 9445723832432693313544) (lf 106115557187741) (lf 106115557187741)) (node (lf 107598678076773038304280644) (lf 8707755023276515573828) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277083)) (node (node (lf 99517413499043) (lf 1135017069743407162) (lf 99517413499043) (lf 99517413499043)) (node (lf 178126521409602) (lf 7674566195271317061658) (lf 178126521409602) (lf 178126521409602)) (node (lf 8389501029) (lf 8707908158857985982556) (lf 8389501029) (lf 8389501029)) (lf 3375461))) (node (node (node (lf 1216014783430647814) (lf 9150296715071022415900) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 61026049810447) (lf 103366105989162) (lf 61026049810447) (lf 61026049810447)) (node (lf 1098999269653364932) (lf 9445732852826087604256) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 8389615675)) (node (node (lf 102815008792731) (lf 9297933719155262193694) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526441) (lf 7674539163777948139528) (lf 12953526441) (lf 12953526441)) (node (lf 139653010940118) (lf 1044949469739221034) (lf 139653010940118) (lf 139653010940118)) (lf 8658067553)) (node (node (lf 35736342749213) (lf 1008916279237279788) (lf 35736342749213) (lf 35736342749213)) (node (lf 139100905971869) (lf 8560027918612425900046) (lf 139100905971869) (lf 139100905971869)) (node (lf 9003056068993060733092) (lf 8781650085962545086532) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3375413)) (node (node (lf 8412526040113757855876) (lf 9298167925027583557696) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127008023060679) (lf 8781532969282489057306) (lf 127008023060679) (lf 127008023060679)) (lf 139654017630382) (lf 3539321)))) (node (node (node (node (lf 1335443) (lf 900805697581842456) (lf 1335443) (lf 1335443)) (node (lf 92919941079177) (lf 1117019164847833190) (lf 92919941079177) (lf 92919941079177)) (node (lf 647235) (lf 7674584212968361459744) (lf 647235) (lf 647235)) (lf 2056419)) (node (node (lf 14161240211) (lf 9371720694350722990108) (lf 14161240211) (lf 14161240211)) (node (lf 483379) (lf 990899682174271556) (lf 483379) (lf 483379)) (node (lf 6510272537) (lf 8560172045895129923620) (lf 6510272537) (lf 6510272537)) (lf 139105067180221)) (node (node (lf 6241394717) (lf 7822284270745919422504) (lf 6241394717) (lf 6241394717)) (node (lf 1126004372998078618) (lf 990866690986557448) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332555735073) (lf 8707746011679214305340) (lf 53332555735073) (lf 53332555735073)) (lf 1157564758855778496)) (node (node (lf 15100813471) (lf 7822284274044454305838) (lf 15100813471) (lf 15100813471)) (node (lf 12819325103) (lf 8191246159524894654478) (lf 12819325103) (lf 12819325103)) (node (lf 8121032807) (lf 8707863110767084290118) (lf 8121032807) (lf 8121032807)) (lf 3227973))) (node (node (node (lf 11208351879) (lf 8264916047727113371672) (lf 11208351879) (lf 11208351879)) (node (lf 1417261) (lf 720650715156185096) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 7305793446681575456800) (lf 7449747535) (lf 7449747535)) (lf 16712114389)) (node (node (lf 14429659287) (lf 900825489059872796) (lf 14429659287) (lf 14429659287)) (node (lf 1098979476296319140) (lf 990906279244038224) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 68725987057749) (lf 9445723847825856102436) (lf 68725987057749) (lf 68725987057749)) (lf 115457138711704186634616894)) (node (node (lf 1302559) (lf 9298167911833444024360) (lf 1302559) (lf 1302559)) (node (lf 68723839311917) (lf 8117459179931387346952) (lf 68723839311917) (lf 68723839311917)) (node (lf 1859683) (lf 9445723861019995635772) (lf 1859683) (lf 1859683)) (lf 3326221)) (node (node (lf 15235063971) (lf 900825490670485556) (lf 15235063971) (lf 15235063971)) (node (lf 141300197728417) (lf 9445732842930482954254) (lf 141300197728417) (lf 141300197728417)) (node (lf 1049465172316979368) (lf 8781650092559614853200) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3260753))) (node (node (node (lf 11342651529) (lf 9150539907251877609496) (lf 11342651529) (lf 11342651529)) (node (lf 7315234853) (lf 882803943993278496) (lf 7315234853) (lf 7315234853)) (node (lf 14295916691) (lf 8560226086891635212320) (lf 14295916691) (lf 14295916691)) (lf 2039929)) (node (node (lf 101165338640520) (lf 8486529180390187106332) (lf 101165338640520) (lf 101165338640520)) (node (lf 4362543157) (lf 1062977067421630568) (lf 4362543157) (lf 4362543157)) (node (lf 53332690001951) (lf 990899676335603754) (lf 53332690001951) (lf 53332690001951)) (lf 8658083965)) (node (node (lf 122608365609119) (lf 7084387488397454164012) (lf 122608365609119) (lf 122608365609119)) (node (lf 139100906021045) (lf 9445795890026731372552) (lf 139100906021045) (lf 139100906021045)) (node (lf 130307497681061) (lf 8191291225207982391364) (lf 130307497681061) (lf 130307497681061)) (lf 3522847)) (node (node (lf 95119098552453) (lf 963880284305670208) (lf 95119098552453) (lf 95119098552453)) (node (lf 15369576645) (lf 8781370839695903424538) (lf 15369576645) (lf 15369576645)) (node (lf 16980484325) (lf 9445795936206219739228) (lf 16980484325) (lf 16980484325)) (lf 3309933))) (node (node (node (lf 95668115988614) (lf 6641584557038233780252) (lf 95668115988614) (lf 95668115988614)) (node (lf 130854635823270) (lf 127555362160682) (lf 130854635823270) (lf 130854635823270)) (node (lf 134155184283844) (lf 8781713116566119088160) (lf 134155184283844) (lf 134155184283844)) (lf 16980598971)) (node (node (lf 102265185861787) (lf 1008916278297755678) (lf 102265185861787) (lf 102265185861787)) (node (lf 16711622825) (lf 7305631303900850290696) (lf 16711622825) (lf 16711622825)) (node (lf 139652943757470) (lf 999920069864292394) (lf 139652943757470) (lf 139652943757470)) (lf 70926620958785)) (node (node (lf 53330676293663) (lf 1144024268058640428) (lf 53330676293663) (lf 53330676293663)) (node (lf 9298023808194401697948) (lf 990869989521440782) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 61029808365607) (lf 9445777908613570691140) (lf 61029808365607) (lf 61029808365607)) (lf 3522869)) (node (node (lf 88859811084653856798556166) (lf 9372081002112122585152) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 126457260597382) (lf 8117504225823265783834) (lf 126457260597382) (lf 126457260597382)) (lf 909393) (lf 3391869)))) (node (node (node (node (lf 13221798021) (lf 9297861658262689251352) (lf 13221798021) (lf 13221798021)) (node (lf 128105521160357) (lf 8265105231896812109908) (lf 128105521160357) (lf 128105521160357)) (node (lf 876611) (lf 882793492458586144) (lf 876611) (lf 876611)) (lf 1859763)) (node (node (lf 5704687645) (lf 9297942725255005323292) (lf 5704687645) (lf 5704687645)) (node (lf 1466515) (lf 1062957276212330564) (lf 1466515) (lf 1466515)) (node (lf 8120868889) (lf 7674737337554715590692) (lf 8120868889) (lf 8120868889)) (lf 141304224653501)) (node (node (lf 499741) (lf 1026930677478359080) (lf 499741) (lf 499741)) (node (lf 35738222026781) (lf 7674692286165279014920) (lf 35738222026781) (lf 35738222026781)) (node (lf 8657838113) (lf 8560181066288524214332) (lf 8657838113) (lf 8657838113)) (lf 3318163)) (node (node (lf 12953329821) (lf 1117002670428586030) (lf 12953329821) (lf 12953329821)) (node (lf 17114325167) (lf 8191291195521168441358) (lf 17114325167) (lf 17114325167)) (node (lf 7047258153) (lf 8781695123058330501190) (lf 7047258153) (lf 7047258153)) (lf 3162439))) (node (node (node (lf 1122313) (lf 7822203197156533583896) (lf 1122313) (lf 1122313)) (node (lf 7315234859) (lf 1112516660436992008) (lf 7315234859) (lf 7315234859)) (node (lf 5302181903) (lf 8560172043696106668064) (lf 5302181903) (lf 5302181903)) (lf 16980549813)) (node (node (lf 14429708439) (lf 954873082634993692) (lf 14429708439) (lf 14429708439)) (node (lf 1515687) (lf 1112511167710609488) (lf 1515687) (lf 1515687)) (node (lf 12839492374438441861204) (lf 9445777891021384646692) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304358887647)) (node (node (lf 52228882915343) (lf 9150620980841263448104) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723570810909) (lf 8560226073697495678984) (lf 68723570810909) (lf 68723570810909)) (node (lf 15369789603) (lf 9445777904215524180028) (lf 15369789603) (lf 15369789603)) (lf 3260687)) (node (node (lf 29140078370853) (lf 1008916279774150708) (lf 29140078370853) (lf 29140078370853)) (node (lf 1153027620231151776) (lf 8781713106670514438158) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7315742819) (lf 9445777915210640457808) (lf 7315742819) (lf 7315742819)) (lf 3227993))) (node (node (node (lf 7379454317793297612932) (lf 9150593950447406153752) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15839232173) (lf 1071944680231256096) (lf 15839232173) (lf 15839232173)) (node (lf 6241820755) (lf 8191345248612301635616) (lf 6241820755) (lf 6241820755)) (lf 136905641238713)) (node (node (lf 32437673631771) (lf 9372062967922403770396) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120705081) (lf 1153051255569743923) (lf 8120705081) (lf 8120705081)) (node (lf 52232641437727) (lf 1071964470836232234) (lf 52232641437727) (lf 52232641437727)) (lf 70927023808609)) (node (node (lf 122606218043535) (lf 900825490133614636) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557138605) (lf 7231844330904412749838) (lf 106115557138605) (lf 106115557138605)) (node (lf 134705812644005) (lf 9445669822222513602628) (lf 134705812644005) (lf 134705812644005)) (lf 3227941)) (node (node (lf 99517413499013) (lf 1117002671636545600) (lf 99517413499013) (lf 99517413499013)) (node (lf 15369543813) (lf 1062934181702877210) (lf 15369543813) (lf 15369543813)) (node (lf 1957999) (lf 8781713150650979549278) (lf 1957999) (lf 1957999)) (lf 3359091))) (node (node (node (lf 14027071625) (lf 8412471988117571960860) (lf 14027071625) (lf 14027071625)) (node (lf 3154485289) (lf 882808893070671932) (lf 3154485289) (lf 3154485289)) (node (lf 122609976631447) (lf 891802890870800420) (lf 122609976631447) (lf 122609976631447)) (lf 70926889607261)) (node (node (lf 2214830107) (lf 6862963506918730334248) (lf 2214830107) (lf 2214830107)) (node (lf 33539064422427) (lf 8560009900915381501960) (lf 33539064422427) (lf 33539064422427)) (node (lf 70925010329693) (lf 1153042459476590634) (lf 70925010329693) (lf 70925010329693)) (lf 141304359002305)) (node (node (lf 53330676293657) (lf 9371900847131911159852) (lf 53330676293657) (lf 53330676293657)) (node (lf 1564735) (lf 8707709957593427836942) (lf 1564735) (lf 1564735)) (node (lf 128108608643271) (lf 8117504250012521594950) (lf 128108608643271) (lf 128108608643271)) (lf 3359035)) (node (node (lf 15503515811) (lf 1135023667752697940) (lf 15503515811) (lf 15503515811)) (node (lf 110514274869385) (lf 8781587012478017601562) (lf 110514274869385) (lf 110514274869385)) (lf 893009) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p27891 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d163938f438fe61cba7a0c253047a333279fc0251e7525163e287d90f31250624e84c4926f250449b86df12893cf623480a29e6b1b0413985ea82cf0e4c79a816686270a6c1cc83129e7703340224f39823204940868bd0868b0bfc1a24f3785360c4a79ac2c107753cce15f82769e131cbc3f9875b1e113cc633087169e5f3b746794f2d821a1064032872d0fe21d2c07482ff19d93cae00687cc8f0709443c14f29818a028a793c6610e210d1620c83449e4b0d24262809d03013c8e00a81e88f9b00540f247558f9a1d523c1c23b19e10d161a280e91bfa1e0a790c43b08663b4462a4f1f887a10cc7688c5a9e2b1afc78a4f1d8a8e1c7278dc46909813c6628984c09e2f03340244f158e2a1c3c17983bb02c213ca789c25f12c91d0e3f987428e531f9c39480489e23119473a4f0f859a0eea786c0c91e171ccc3ae81869e1303240c04e738caa39ca783c0c901453c1638a870f05e60eea3a2c7e70e893c0e10a8f018196012277fc29b06211d663a587f10eb13bf617c82d29ce319547384efb82aa3bca77ccd850d1235fa77bc3a503093bd675d82d30cc21c626cccd991b0e11046c04d99886e10d46cc4ef38a523b22778c6c709e53bbe33b83109ddb144c2614eeb85e20eea774c4ff09853b9e17783bc9dbb106c76e4ee58fb21f14771c46909893b863c387368ebb1f643ae4edf888e0222244c65509113b7617f82329db701dc01680889db31afc76bc52309e53b567698d21047e3312769c2510476339a768c11900c93b3e32a865109ed3b3632a865109dd197e32f86229cfb0a840f54777820239f4755474f8fb21d3a056c0e901d602b43bb81429d97143c28e8c3a9d931afc2794ec7803a017a762c03307fe0fda761c8510942286a760c5810bcd3afe10182769d7b13142a2845d07c13aee1d883b905a53ae614f829d00313ade287851d18bd3ad62c083fd07ed3ace28d8d689d631f2c3b64eaf82aa13c23dcc7b90f8e112c20c84c09d5b3ab475785030a1e3732757cead1b6213ec6dc4ead8a0a146c2888da89d57044c0304153829e054c1694ea98f961f5a753c01f07c13a9617a80d89d4702ec2434e418ca20e6c72046cd8ca21b32750c2f704553a7e14c82eb05690c3e14d830e9d3b011439cc7390fe21c920b4c2c1057a05a274dc02300c63a6639787f30e4e01123d7c7af08453a5e1e2844b079e3a563ca87b29d27018c748c44b1d1f1cdc3c387b8861f0e6418746678c9e199a746c0630e62011c745c7e70e5119ae327866a9c1b193c7064e8985f23832743c0b301a90c1614b83049d0b0af406a4e83896604fc0734e81859a0f0273fc19f077d39f639687f10e9639ee04780e69cf339ac03147958fe61e5223ac63708e939de0738dfd0e5939d61e28e6d9cda0182739c0bf1ce311542444e6f878a018c736c3cf1cd71cdc3c3879c9cd31e8c3f3873c8f1f1e3c3c887fc8ee71fb43b9477f90021dfa733c39d04e939960878aec9cc707ec2c54e3f8c9e0bdc71f4e618c9e16bc3324e5f8c0a17f42fa8dc09cbb0e4c1e04e5b8c321aaa72cc39f0bd124c61ca83bc8eef0ae449887528e431c843bb4e5785320d8c173863f0569395615f82749ca70a6c33c83169ca30a6417382b49c9f1dc43f54e4d83061cbc3f9875a9c9718fc3554e498e421e3a723c39507813916602810118c115a629e85688fab1f743ea47df8c9e18e417686648e471c8c3ef86089c8714f42c547718ff21dc2720c6790d991f4e40087d29c7f18cc3324e3d8c360b4a71dc0c305a51b2e14d86ca9c730a6c32886790c450ace14c82b2856f0a6415b4df98cde0c0e14b83028d9719e46fc427b8cea1b2a13cc279059609ea71bc2f51c6138d605880d69c6720e424d88329c6302dc06b4e2f836a081a716c7990e8f1f643a3447588aa11d2358c14b028e03e414d83110c2a0b4a158c29905611ab6358860d0d590c5614d8677062938ae32a80b708aa121a494c64f0c6a215a3c4c29b061d1de63278e2a8ae70ae43bc87888adb193c49443c38c1a186423940db8ada183c2b940d381b60b0406943bf87860af41df4e2b85ee18dc3344e2992ca1b844c54e2785ea08aa3cbc7e70f2d3896177822b1c470b2c1de4e2185e619aa3dec7950fe61ef2498c7ed0ef511de32782f70cd511c6238861108ed24be306861908dd216e14f80b91bf508b635f85ea845308a415f822c90af0bdc334485590aa215c42d848f10bd24b617c866a92530be4334485990b224c449a848f1259216642c892f092224aa42cc495093624a242ac85310b2124442a4853892a126c4294e1f8c6a198a3b2c7f10ec91c7603187310e3a1e5c1e84e1d80ca130c70dc7331c331f643e24e17878a15341e8471f8e3e1da23cdc79b0ec31f2c3b047678fe61d9a70ac26d00dd1d7e3af80629c27083c708c025008d383e2e2826b0461383631986669c170bc41e04e098fe21e7a703c2b90ede1de640087789c0b1d943f8872c9c07009c0374e018e5a37fe3f88738819f033c1694dfd8fe21d2a3afc1c50e621f9c3af4dfb8ca607ec1694df987360c5a267c35d099e04d20eec1cd03ba00626fbc2f5016e122406b803300ba0fda6fac6510bca080c2c6493f8b22167c49f4df383f616b41f7858a9be3164429c85509bdf066c09a4ded816e121a6f5c5390af537a60e481d70031) (q (ReplayFast.packedGroup 6 0x17542a2872f0fe61c9c39b87870f8e1e143b4816b083202b420b811f1b52130c262831304120a441078349194e0a8412f801183de00440f34417883604a407a80f700260bf403b8263046633b2056c0630e6a1f2c3b48bf9015a0a2435e43d3821a0d0e445828911090b667968bf8837b04740c286a90e1a14ac33e8783082e06f421d8d850b9e018c39a87370e5a1f2c3c387f10ed21e743a58267025210ac26883d31a8d099e20d841917e2043467182ff0ed906f608e8079030a1aa4386852b0cfa05ac3c184171b0236d459e85cf00c61cdc39787870fe61e7439381bd015a04a421584d107a6355a056c0630e5e1fcc393872d0fe21d2c39a87cb0f0a1da455e8ab900d210645fc810d19da3b7417f826704ca0d0c3a682d9015906f60128291008d04760c286a909be1ffc21d8da90e1a06f409b843b18aa04741d2878308323c8439a87370e5e1f2c3c387f30f0a1f1c3ad8f24837b061435484df0ffe1c340de47ff8d521c343c184191b02311c6bf8501023a38723e2c7c50fb21df639980648e1b3be421d8da90d1236d235ecedd19d9137e0c286a909be1af421d8c55074a04dc3c18f2102323c2235ec4df030a1c3226fc6bd030a1aa40de84de8edb08d438ec00501d506f621d8c55074a36d43c1841b1e423b6c08c873504c61f2c676825f0fae1db43b48785046217541498349035e06f42a282090542079c65346bd830a1aa435e870d087636d42e7843b0f06105c215871d1aad1c3635487830e191d3620d8233046a0a1c00180428e1b311c6c081371da2046439787f30eb6141c77b46bd8cfa061435486b909be10ec6da85fb1b6610ec62a83a5157e2aec3c1841b01123c8476d873504c61f2c676825f0eda1da414982331dba08c410482fd17f206bc0d88ca701f6006c0f281e90abe155404b82b51ca2188c35d8f2689bf06143548c47074a2a9c5528d810d721e0c20d8edb1da2098c13882730e6a338c12f87cb0eda1da414982331dba08c410482fd17e206bc0d880fb193e003c04b809303ca123416982e712c6137c47346b99b3210ec21e8db68d5310cc21a85ff1b2d0e9e11182d2862304640868bce84a30ae43c8877c830b0c440c2807904a21ab47a984330d72047c35e8783074e097c44a819f12d50e9e21986bd08320a441d38b4500ca009439b872f0f0e1fcc3e3872709861314189c49d008509460c2807902aa0c44354811f06263bcc21e841b1b5e37045a182510d12019439a872f0f961fcc3eb87690f0a1c9c2ea85451c2208241438291041e0d2465682a1083633cc12f8231035e079a189c15506251aa60c2815508660c4e7798f46830b0c440c28f5308661aa41d287830d72047418946bd8d0e1a246e146b99b5a17f46d84313877e097c09a888a830b0c440c284330a9a0c4a2c6c7f30e990c4e0c284330f060c44044831302ba01d4098825f110a0a1c439805b11190c4e2c684f9030a10cc18987830d7e10f41888edb04e6097c35c86bd074a04d444a870b11151af620c8e1d18a51ae612f86d309a61af41d2813510ca225c4458649071a1ae438683bb0ffe224c16a82ef1002189443987e90b46196a35ecc590d12314a2c6c3130d7e3d3c2c646958d2a044408e8bce8d2b314c0818bf68b1b3b24189454d822a048c629444985de0eea189c185087a10cc18883131b5d0fae2dd85b90a7a1632189c43d086637042fd8dbd04a2316c08e83a50d12106c20c80891e3e3d2c39a87371aba1f2c3c38409003a1f5c3e38ebd0ba9061618881851df235fc623811d1daa106403287370f0e1f1c7764185862217fc6c78c4d023a0e943018d9d08923b54044802d00ca1cd439b872f0f961e1c3f9876d0f721d6c0c3818508ca031409b8d4f1db61024763826304120a4a188c31302aa01e429284f106223d4c21987830a9a047c6e180650c021cdc3978dbb0f0e1fcc3ce87a50e4e10ac2198b41004a11e420b83eb1ab515367a984330f0613c42fe85fb023e36fc03287370e5e1e1c3f9879d0f4a1c9c2158433168a009423c84171abe0fae1e883eb008e15142ba82090a990c4618980791df63d1c219843d1686093c031872f0fe61c9c7088287087a3bec2198acb0a4a055427986bd0d861a54094831101ed1a5677d8433087a018c39a87cb0ed23cbc5ff454d881e16da189c31308661a543548119062610cc34a86a90a9a13e41d287831e1a0192354cc590bfa31722a6c695077e3d3418984330f06153462c8dc3074a256c37186ef0de6097c4b5896d12d21b1431986a892b70e94789454d8d2a0c4c21987830bfa17ec62e8dbf074a15321e9c45d07a5153621980650e6a1f2c3c280890856357c4ad85450b9e15341a48caf05423d224adc4331abe019439b87870f3a105c1e846959ea23d321a2c01b044207ba189cf4d023e3b4c7a9825f0a463d4c76c815d026e3c5433e869506260d142ff844917ea339c17f895a868b311c5f88ce3074a0d127a9cf531b0a18146d24f538bfa17fc6c44f518d7e3b647a7c0750bd53d367a38433087a370462d824f0bf60e946de8119085635747a5c433087a3704044841b00ca1cd43e587d70f0a3d2c1a485d5054215142a68cad1e93006c1108f489e97105c2e7871c9e93097c0f74f479e8e361421b8da29e8f17c42ff8d8697932f24080811b17c52f26617810f1791) (ReplayFast.packedGroup 6 0x1afc2c082630bd915ce22084451a4e05545be40ad81c2349469581e711ce34ac18985f11a5a038469287310f2e15cc5be85fb015a34a401c8eb5150a343a2b9c5f11a5a110c69385fd1de634ba189cd2b01c234940f388e70fa203846928d2b03ce15cc18985fd0bf6018c6978d290e5a23bc3f143139a56038469281e70626239a2aac1b70aa90c4e69583131a561cb40708d250ae61ccc70c8b7d0f96346c472871b078a343c5438a83163d2a1e0198eb50bf634a2541c03f010523964778d2f0d06048428888848f9734ac0708d250e5a1ccc70c8e09078e009c38d84ab1a4e048447287ca8ae734ac180c5f11a590b7632b80c5094d0996137823081d305245f081370e6a1cb438f8dfd01ce03a4002809104be05245f0816b15062a1c663818b0322065411883011022222c13282dd0ae52a263968064950b11941e74963836a00623c0c781100d15662ac85670c4515ce2b983ac92b711b41e6492d88120f82494c6bf0e2923be2558ef31a4d239e090806491cb13e42948d2f0d06221623484c690a712c404780ea81c7008c02240e19a56038442985fd04a617ec2f88d2f1a5234b4071843f0886346c69388578d7e3b02429c0e11a5617f42fd85f11a5e34a46968ed909b6349c398844308761e5c5be8d1b00723ad442940e381c62df2429cd0f0fe711ac1e747f188f61f72070cd2b09b603843e8cd2b0e5a37fc3f98b7d02922f8412987d08f8316042f440e19a56038426dc25300c5038669580e10a5617f469740e18e5a1cd438f8ee109b634ac5428a8903ce17f42fd85f11a5e34a469687c116fa038407a80f70026024c03b827304e21e4477a47c19a5617c469685fd1a5e3b6469384db0e5a079c39a871f0f821fc22aac5550afb15f42a147c19bfe1f02404c02300dd038e0a487d117c103867048d2b17c220241318273198e1e2407185c3046608c407080090f5d20265f08d2b00ee008401c8d1b078e1f2c69384b306261eba400c03900ed1f0609f87c08fff01641fa47f98e761fde7a180628fe704dc3e0c7c100e11fc65f080f705fa331c3f2c5c304d208ca1cdc67907363bfa3ebc13f1d06000403640e39a56331c12f85c31012222443280e30e351f262358e748aa7149427944db9a5604a45f087c9083217f412985f11a5e154c696852b026e3b64693844309b62df403c825f163e066c06588368f9304a407e8d2b03ce019c39685fd0bf617c46978d291a5a1f945be87c90fae346c3f6c033080a1f9e2c083f68fcb2f843e88ed91a4e12cc3f1ccc70b861c6c1e283c71a1e346c3f0c0391d691f7601383e68fb7008c3968dff00dd1f66037800304611f5e6ff87c10eed1f4609b815509be12cc69347cb89e211e41f347c9963e37fc011806f0f8309a466347a788aa37da35bc3c51e39196e25088528c97192c6f545798c9615e22bdc64b0af50f3e1e283ce879b0f141e643d1878a0f42323c6470cb5192632486b68d6b192435a43ed878e0fb21f2c3c707c90fa61e383e8854f0a5415343e7878e0f9a3c8c29b1ddd1e063c887808eaf1e443ab47878fda1e9a15cc7ed05711d263c387488e831e1c3a0477b8fe61dea3dfc7dd0fa11eee3fc87f68f0b1f2c3c247ad8fb21f023d5c7e70f7d1e8e3f387a288a71fc4229471b8fe21c6a0fbc7f103ed002e3f8800a8f531fc43e446098fca18223d3c7e10c111e7e3f1860888a71eec22944238f56108a3bdc7a908451d8e3d684228e371e9c21142b98ef60ae20fbc76303ed002e38d800a8eef10fc701476d8c9e3a223b4c6531cc51d3622c8ea284f7194413d474b85ee398239bc6531c851cbe327892c8e57193c70f470d8c9e3882368c64f10ad1b2632886c8862f0a6c18b46cf8ca21b42334c64f0cd1199632786648cc7193c33146bd8ca21b3a04cc29f01310ad614c82b48b17194c2c541b9853a06e235cc6551be51aa632a8dec890b1954242448d8caa1232243c655090d122e32a848a8abb16bc49444df820e137a2a9c0fd09bf023c73b806689b30f14065846b008a0f3c3ca8726882f1f2c3ed43d38aa6157431143498a4a3aba189c5c3198d07be01781ee84cf1e7c3f88725023907be01882d283cf092466341bd8f0e1caa0c2c72f0fe61c9c08ec0cb008902b6056811d1a56346c21e8d2d0bfa34bc21d8d271df602b408e8d1b0876349c0c2813702ba2f8461684190eed06166168d2b087a34b42fe8d2f0876349c663823f0bf634a476c8d25022e06146638d2b0836097c0448edb00ca098c39a87cb0fae1da42ea82310a8a06bc0d88c89003608840f441858876349c616843d1a5a34ac2fe8d2f1db2349408b8cc7047e17ec694867d1e2a13e4663841b0832097c0448edb00ca098c39a87370f961e1c3b487c7046213040d781b108ca3224687801b044215840f4411d886617fc69040ad830a1aa40568f53087636d42fe8db8815b06f408e81850d521ae43c180ad0876079c03a818b029206545f8825f07a5079e21d80630e6a1f2c39687f10e961cdc3c387c70ed2106413381e71afe049426184c509b2136c12f81ee85b3087c16941ef91de2194478819b0d762084357809d0c7e23920f3c41b025203d407b801305fa01dc131823319c502b608e8079037a061435487831b022cf401280ad026e052416c40ad883636d43c18079167a018c39a87cb0fae))) (q (q (ReplayFast.packedGroup 6 0x1df2427c643056d212e127824d1919125e4258497109a125442744978932125c505484b9406212c2508a04867f0cfc19289ce9eef18a47bb4cbf8e421ff23fac77f0fe928a62d18599142d289632986510bcd28860118046943f00ec1fb48559bfe1dda32dc8550cb6287c24b84931449287e510849d1451196e24f865b0932287a65dca4d0eee2ac2654c1ef00bd325e64b859f0b46284a64bc9230b3a247a21bc437192e1094654842d197532f62348c1a996704dc2784437886e32a42138f15196510de21b8ff11fbe32ca60dc1211fb22dbe70d84c0886f2dbc21b8c1a96df14745b74cbb8bfe32ea65ccff51f692dbe7fb8b6f1fe232ca5b7c41908da045c4a2443788722dbc21b8cbd086a32e477d8605197d3fe63d98fec9fef3fc474b8cb29feb1ecc7f9c79515093f7e2878fde9fe310bc65d84270bfe32a27f7c7311e861e5c3d983cf0896117427c84d09fdb143c2254feb8202094c0324fe9825203d27f3c14d09e1214e42980a7064e131205ec4b101793f962348572928b0f3c4a284c09fc7170c11a4fdf9fbe32cc213842f195232ec22587b31fc33d0c26d4fdf9e2a325c2128ca908963f763d98fdb9e863f66090806087cf00941f34e978a1e119474b4fd7821e01827eac5af044d07f600c8eb903fa0b4a1c5c38b0d693f4e006801503d93f4613582328ef315743bc83e09f9f1c5c38a86330da13f3633686b49f970e141d64fc986de3a7a7e3c6750d993ba62558ee88a9315243af4faf82363ebc7da46cf87421b3a7e2c2fd04653f0e29187d09eaf3d5c3d94fc19d1e3ed23dccee10f713efe08d80609f7b009408e4e7d8c9e16d2052ce7d01493eee0318fb79e863edc3d9844a9f6f009439687311c123a2c7db4fb98196028a7dbc045092e0f9a7dac51708953ece3c880fa838b06c40e24fb18f461ed27d7ce8f00c13eb60aa84f29f5737fc7d04fa98026017a272c47b09c91e6e3cd81c49f4f11946878945079d3e960fe81b89f4712c46874fa1804e10fc0364f9f8842343a7cec6bf0bcd3e6e2e1823f04613e661348f8d8b8608c27b0c0f91ec203d270ac4451c293dde16d86469ed70b3c13b4f3d811e38b278cc0a30002011209dc08f027534ae22a84729a53023c79e4d1b891e0f9a687c4651e3130b60ff854103712f8623d898096fb02fc24547bd879e1ef425243a784360e9a180c63b0ad502b65f08c2d1f1a02b47b58b7d005a346c2fd8d290fce0c02616c42f1a5502b60568c2d0226346c7c683ff1eee343c0038df69f2f110438d4f779f1a02b461683ff1a1e38b62358f771c5a0f3a790cf2100cd1d263a487c69f2b0e5c77f4f9382263d9a7c8c11b1cd93496138827305a5346e0568c2d022634946878f671a353e3e0af816105a53df622c8488957f140455f4d2588562f8669280ad185a046c03087331c321d7439887450a2611a406484c1030612c409b8f7d17c13e3605680889f1711fc22d4f8988fa116a7adcf5b1e7d3e1e0e98018827704ec25980e69f0b17141184759806a00dc1694139896204e40738759030539b61e38e6c9efb02b46168d25023604d47be4f83802a07aa7c0c4f709e23dfe35f85349e8b3d1479f4f7d81ea022c7bdc4691e0d3de6240845a9ee304f42838f710e7f060c3ae873e9eef11ac7834f75807a0b4a7b8c4431ee13dce04780a29ee304f40364f6f9206168c4b94f6d87323bfa7b5c0ad1ed301a40424e0180da38040304f67878e37da7b2c08b01f53d8e08987c89ec30e643c84f5f8a8e3d7679080609eb73d5c3934f598e763d5e7a18eaa9eab13fc25f4f539cd6256a7a8c0611e9b1d1c3994f4b849a018a7a4c269036208ba789c6391e253d1e3fc87769e5f110c09f80709e5b09342a58f2580c63c8673583d09e3f098c2ba85e884cb09041324f1d88f60f9a132c5c503620992663c23d0b8a018c3d7cee10f5d23be11e8062815b02b46928cc711de343a056c42f01593c561e28ea29e270bb43334f0d802e07a2784ceaf1c213be617682b49ddf0fa4734877691df11941e7879d1dc223ba776ce1f00c53b261268ec8830b06140314ed58e763b4e3ca87f2991332240314ed1829201da764c20f1d193b061cb87909cf7041c73d48ef91de018a75ec0251d3304840658e9900c1384e1268e131d5f3d140314ea3824239b62368e6c9d133a2c0224e83819601143928dff01c139de34c86228fb31cd4396871f1bfe1f62731c00300dd39860d88e4380ce38ae7028e0e9c43019c70fc7310f2e1fca701cf4300c937de2358e6c9be7019c3968dff1a5937b62f4857507d137ae0c580769b3301a404145518aa21efc3cf4d2d84d21dda693c6fb0d55331e21680ac995f08540338c898e623a2c7804bf588aa121a070c44501c12c7e3218e9e957f12ac26040cf81a2033a55ec483018515ce255857295733b840304a878a960f42477c23d198d239631e86aa8fc71c7c11847d18d7e13ba05ec08f0216039a05cc0b9017a00623e5c1b104611dee2c083f28ae713ec2604313806600620f3ce2b07e903a613480e90e7601ba074c7670b8609a43bd8009046103860118e14815b34ac0708d250626106420d80ad03ce15cc5be814917c2043c2fe80e900cd15ce2b98d2d03ce04dc20c843f0886346c693814d17c2043c032872d1bfe37f407385fd0bf600046978d2900d6) (ReplayFast.packedGroup 6 0xb62856c09301f5045608a81869c5f160c7174abf822e11b455f50ab805a006c75c50a9820e044c0908bd09f0f078c7c34f0d801e3c32853c299053a07b2852c24504aa3202851c4b1021e130a7c2cca51b5e3e1467550a182ba01dc00980faa13f194432a815509ed4276329865500720fe284dc14901ed30be090811f185d388608f8e209cd7019c73583cea13313f428a8c6ea12f048463050958ca60fe27c2c1b11f09424e08d8abea11b10f41f3508b89661c6a7cbc4ab0b8a3e5a5fcc4b109562fe260cc29f053603e25e2cc19021e2f126e6c50b0a423732843c4651cdd41fe73588eea0f310d474b50619c323ba2824c63f056940e620a83f6a0530aa40084ff5824e0c5a05fc655017e0b4a7e4c37501de0df273ec6531cf93a5608d8f5c9cc30f4474a908c8273041409c478f8dda1e3a192cff50649393e2198fb48efb041c3be4abd847a39823d3c6550f4d0b6e16d8e4e81d712c407547f18a524182003c009000d114e21f87f0807700ec55e43c98792114a3f2c23f0fc9189e2c886268c93006c81c438987121922646c52b19193d4e0a68ef29cb305841cf8076909f0bac427474d8c7e3f223a5c6550e9918d631a874a9a8b171411a4d438d4a177269fc623055e07b269dc51d1ffd34de72c85e69a5f10e474b4d239ea63f6268cc5611d4d33462199028986b049c183814b01e52e060a6812701e92c9628084ab183501b6036907f1a311d0e000875b0e86028a036c06d1ec630d2036c06d1a5e350c03f8b2492b7256c73588e68fbb1ecc847406da0921ecc8438cd10e5a34dc8458c351a862c940368079170101b682487b30bee351484387a10e76422c61a8d43164a10e43018d3f0fda348c01390790fba01b426b8d3aa12340fc169508f88723fb2845d0490f661474843c5f71a8a350c5928603089634fc21987ed1a4541267a18cd09a6f143c69b4ea388ca15ca6a1d07f1a32350c69783c51d46109c69b4cd191de33426a1d07f1a323b4c843908b00462e04010800320fe34648248c3502aa01dc1318cd111de08f439a871f04623e3420d8d431d2e10bc69b508d886a13f4225508ba0fe136468c508988ba39ba843cff11a75400e21a9002a10b12ac261508382363c42824d07f1ec6346279ed0490e6103fe07f8f3c9da73b4c3d9413b81fe04ea840c0c71ee703fc7b9507f884a10b46a1907d8bfe02b27ddc4331f7541ee1e384ab08761c6a83cc5250ec541de0128f1c8f6f130421a8e190f6d1ee62878fd9024211a43dc4ff99e863fe283ac4b1021e2dba839c7930f3a37fc0de806f050e011a3cdc79b07a13ce601184d89d07008c741478188aa121235ac35b1d81132626483d508e10c0e1c4867106061e0435a4e4fa0e6393c7bb4963807a258a78ec43b1e392f2605b80d48d1b19bc34646479e722f22313c1f50bc2192a171c6270b420b8c323478f85be1894190866f075a1e3c34550738c520a9a159c63f056541c638482f31c1941be3198662a0db19bc182506b86ee41a61cb83168ecb0e5c2f5471d8eca37f4119822f08421c72833c39f1f8d19263388648856f0ba432081db056d419620087e685db18e41765063811e029a176c2ed0cd1190e3218e509be708f46f9493185e61c0c49850618d86055c279505f83f6089a272c4ab09c9417608d8064a0b7006c154821d03c9039e3988e8b1e05024604880ab01cd41664778cdca0af0aa410f81e4a0ab047c0335053a06e33727e8c5c51fa1414617781f90455413e17a8224a09b0b3c112504b84d23372824ce8b1e2d4076063901ca08f03240c15045818a061a821ccdd048a345a791c00d1e45410601983f684cb09041328e0511cd3f6e06280488ea312c426f441f847a337220ecfdb0e75001e20e8007083e03ac17f87510e3e08d2075c2ff022203aa81fc093028e03d281ec2e9056140ee01c87e6a073085c0da81e4a06f09a403750358ac6155c3115033832e01da818c01d07c132ce1b386ac8ec710fc659474f83d200440db82af0c45108e2e1824705fe108c3b1874f0e3e40be07580051fc540b628d844a996738246ff80270fba01b423c8cb2a05712740225029804a0fa2808c3ab20212ae62ad85dc8f8f130c55c87c6a04f11f4812c09708b5408e31e8472a043043c788501f842a011a80ec20f0091406e34f85dc96df2dbc0324f7580763dd2752c0571d4940660ae80fa84970a8c125888698673d8c6195017916222e418d88a6a02b00940225013930e127c4bd50118a3e061a3dbc7b708953a4674880609bef0f1408f8df6a01f008c08e500d80720fd2805c00d1f053db607c8f6d01e9402621990078a3a112a802c01703d5400e285844aa00310fc3ee4fff8872112a394c7290e613ff612a80669ff70fdc2444ff7890e196a7fac33506760ca44d7494b92960c94443831b11150c964a5831f064a2532514ca291246165c490497192e216744b94ff1886a140c225477d811e1df40754a818b0217a413a8039090e0fe24a5c88912960cc44ab4a0594fe3d9c540496b85360a64502495d825a0de24aacff112d6255418d895c9fe33fc44ab832712993fc61908333129502d605a80b100313f7e21c8e9d80463a740374c8d825a1a842684a05825a0edc35083769097094c42547d79bfa37fc22187d6940702ec00c49cf8bf6180c6ad477d8e9e)) (q (ReplayFast.packedGroup 6 0x433a02ac60308be015421a84330bd61afc56a87c1155501560268f430f66294c7da8a50809f0154027801894a301347a187b308be294c225850b045a2b32026c04d14ae01947a580fd14a209648c14a7f9eae3d2a22fc45f0c0a29fc2178ad294ff0b1c16282770c06117c53f8a5714a629d421790fb155129fe2178ace88bf295c5298a7f08be1ecc7a1905c94ff180c30282c7058a09dc52b8447086629fc547842d210e2a6a547c2c7058a09dc2168a75210e2a3a53ac2c7058a18841648a7494ff2b6455a87ed0111117e7da8a5284b7117c3c3404d809a096c2238edf21560212502c023206d0136223804d010a28140444a758b023e745404a0594ae294c0898a75005a0c4c8a38a0494eb00747768a7e809b111c5298a57058a0aec1dd83a5011201344af4a5794ae29be11e824f14dd29c628b8cb908da251620c894494af08dc8c180fd047a0934530918514e201843988797085e2a1453a4a5394a608f42168eed14ad461600f825922fd0d1612c855b0689460e16282bb05360a641b9837b0d3e0f020b6d18302ea05b445c5183908e05c440a51819472083c53141c78362071a7d5cfab0e5945fe14e82990aca07b254bc7b9152d0c4e14e829f062522f6016914680a722f419388ac809b01340298eb8a2fb03740974a438bee290a075cdfd01d545ee17f8cd4a2f31c6438a86610d860b4a280cdb10a0236e28bbc137063606028bace1b098d45ce08c91719eae01928b7c24900c545b60ae8076830b00940c2516b82ba13c28b4c1b11845459e17e80fa9ecb0bf409b8f649d5f057407a42579e7e095c7575165862e0de2804cf430f6640228b1cf430f66400a8b0c12111ce457e8af8732a28f007475c5007816e122a643cc8704aa091463e4c87990e090466141c78546071a7abcf43228d091e7ab900681cb091c072515f9c323f925f1c10717c52f1608d8bc49c5b0df47e4812e95bb044c7164adb95b62b741694e5b8c22396a747c7cb083644ba727ce8f1c9d328e07d80f5024e3bfa63fcca304ae092463f4dcd8a2e37328aec5191b5138f630a8e3ca2b7456c3c4894aa2b7221c07c888b0f223996199889494cb0bc406a41019cca046c0808af094a3294408d8a64a2b3022c5c0511d80223c3488e515782960c1c87c5155869e03ea852c4b117f5172678a8baa880700cc20183f48403429405641fd8866112a0e1c1fd04020b4a020c1c30002010405045518b9215428a9c1251e21454619988a48d631ac407a514f85fa35123e2c1250f8a1a1c774514d881e16ea7dbc4331f6d3ffe89e8ffe84df171413751319cde3a6c21c9130a2971bc44ec5149893e224a8a3c7b3200d451620283f4a28711fc2784e659cca2bea8a0c2f901a944fe1ca85eaa27b123c800513b8ca6193c2dc5139862e0dd289bcf1519493a3e7478fbea26b03e404b8622a267044c03350e5853243927f1c1b11fc542368468e090e5938be01b8e2e81cb0bfc7f1800501c944c624e8e92a25f1474749512d824a04345fb512ba10e374a830d0610e6519063208e9ea25318643534a3f8c761a9a51eca3f147a0b4a893cf7509060fe2892c11f1a65448e08f80aca243047c036511f820e2d6a88ec35701f1446e2328b0ca233018c21c80270e5a3a4c7378e091a35445e1f7865aa22b193c32887168fb3421c6d5426f888a09bc3ec80629cc7018c39a872d0e3e37fc7318f8c9c43388405651138f220e6c38a5111a10e2cea887c435221b13f4749510b88ca33aa875c465175d2a2617f871d821a1c74544406b84c604dc03550e385420792869d0eb1cdd432e10787291e95029600281af0149340687e8d0121d63bb2842c50121093f6e1268eec9a03438c6808eed049e08f412986050bee0a346a08fdb0e36377a7edcde7076e01e40aa85292196434c1e78e750f3a03f40de8fdb0359434e22e8465191a33ea680d0fd0c0a3bb411e8d011a12434c7a98cfb20422f7a884d0d316ad441e17f871c9a031c6c680510583f23a82881c4352203140c74950e3a1fa438a87fc21d1bf543f61298eeca1c7387c87150fb8a3a10cc74950f9825203da87bc3b7024e06b287ac3670359422e21d908aa1e70d7c1df50f18be217ec6de50ef8756061a876c1b7003143ae11e8cf08ae318ec2b850e985520bea873cf3505a5328e1268ca2a1cb0b9c1694ce7847a339a871c8ef1d5630a2870c24d047a321286fc57507c94376065810b0145436e2928ef08abf188c2af865ea1b3055403b50d78bca16d286ac48909ed434e0aa8ed88cbf0b4c16c865f0b693fa60a48fe89fe30e441de471b9da63fc22dec39104ed10f62de843d0e3504561d280c902291af61ca86bca1a3009426c50cf9a1e106474b50158b120fe21f3c7b30f2a0f3c3da8e8b0f62382421983e709264052866c4331d2d3e267c48622a19717dc5aa50c98d8a19ea863c01703d93bde1f2802b0c9737c432587d30f9d040e1d281031dee12740c050bd819242f2862c4710cb53dae1668f6aa1870ccc16d50c18126006285fc299053a07aa158c1d505d20dac15850bd88d61ef285dc2cf057e035285cc21d042e0b4a211c0b305a5090e2e182430f9504462588111084542de2fb86031bc542d61cb8276a167005c0f24ef782063bda0b0c161216309cc40041058962041426050af84e6058403b42d98432) (ReplayFast.packedGroup 6 0x261656a872c91e311b459247f584e601da348c7311d161d1478c468f82fe2832182c66f0d161fd418242b385d20aca303c68f0c0e1a421a0c29905d20b4a19dc6e5145d0ca61948323067a0cec45a4329865222841a089b486530cac19488aa91db0cf419589ae91d723ac4c088ed09c2262a475c98511d61354478498589ae13744c2431d863a0cdc19789b4999700e486c8088997700741ff803300bd32e61078215086d32d61278f4094d3007c5344219843238ba619c3c721152dfe2ff90f096df17fc85b4b238a2e42623c7c3810f1d06de2ab81b69623055c86d4ae381763df2563c04d158d1d3e85f874e81d308fc0744adba296283256cc51316dd2aa656c8d17155210940564ad998662b645bf8adb1e722c8a56dcaa900fe02b256ccaa900fa02b2254c0c909512b5e2878f1a95532aa43dc8d3495633edc0304aa9955210ac68b4aa995522c8c2238ab095ab382489e4ad39da634ea554cad30bee180c6908aa91a812b4e2238d0116fe17dc6a0843915a6112c3d88dff1a5a3332569c4390c0a01b456885030a852b4601386bf0bd6179c13185751ddd2ac60568d0116fe2b4421c844b00462ac439d873d0f2a3a2c81583ce956310e45584ad1804610e43d88dff156340dc6664a458872291221ec3c708792aa63f68d3c8fbb3d0c3ee4aa3847a2c420f3c3ff006608842b08ec703ce40c22c3c6030159150e2a18aa900c5150e5588d390a8610bc69845438e621e5c5518a851a2506de0db85870a852ac6558907c95472ac405685ff154515ae30e856a959f34dc13a4acd81c23fcc39d4ab5875601b2558c4251a2610a469c8253084e421c6984aad8c3a183c2394aa9847a332a551c42d1a712a7e1248e9a943f287c5fa4a9784a64382545c1211c3929f653e8d730c0235ea53ec5fd0bf635da53dce69200129e60908e6c94ef094c84349fd849a421a4fcc9fb13f212544fe4a75849a094c65a4a338dea28ca536c6dd0dca1b5c4f94a338de228ca310c2c90c42121a535c2ef1fe125a636e86e512d1299e283904694c73f64090915e84cf00941339076823b06f408e4a618956140c65e4a539d16403a526c1131c9a3aaa522c50308963ec422940eb81d61f0a521c2fd1fa1290612982691cc528f611e8eec947713cc1cd813501ed28e66ff8e14945b057427949298a5224a24b5c5131979252e7a284da924700b403b454183fe15042c5491b8c6e34aa48cc6ed218522b60d482f117910c964a58325115a228418e88a2915b0cbc19188ac90132024453490f921e24644f686e51459246637186f913e9243e37a86f30dba27c2404c323067622c23e8c7d11ce63b623f3c113212d1e6e00d8f8300bd187e00d81e905d242e40f790c08adf093c033446f8a3243ba1f3c45901760262163c6370ccd0b1611e905c853b00e41fb404d94822024026842f152d013630186051012290414e804d058a3bb411b823d14de177434f8a7c858b15142ad83d120fe29da026c2c507ce0aec1638225088e17dc026841508de2984737842f08ca2b42237c61305761f042c085e714ea199c86b854507a21e747708a52809b180c2fb86050c420b242b7804d14da29ac3bd85811f3a121a026c5f7041e01342a283d10f3a06f4023800300421e6c3f3823914f5013614d89130532243c0268613057618842dd85b70cce160430f8a8b12d611bc56884651231187e18d8327122a1c24492456f8c3e184c2b78a3914cd0f9e15d82c7044a111c30f86130c420b242078489147615bc3348c9714ce2ab4107843307ce246c4918495089528ee31082c909120aec163822514c2294c737872d0e6238243cb83d10a8a16dc2ba8cd114c646048658493123528e61078299123e243c0e08a4c858b290c3028603148a0b1451c84331d2e10bc51d42c585760b2416282c714ea28f252bc6670b69294e530806294a308f41374a4d9cde0274865429d853a006c528429d9012293414e8a5194c23bb214ec29d053209641a281ed0a8a0f443ce8ee111de2a8a526ca6f1dd920265208a9f088e34045268439058e0b1415d82c915522944031872d0c0637fc56b880915b609bc53c4a4194a610b45548a571556290252bca53085a2aa40348a57062632ec39d8f4311de29e2555c0cb1fbd2aa61348a789547180c53b4a69858e0aec1158a6894a7294c2168a4c94a7295c14e829f117a0064010803914a601cc5548aa31472018c3968a431c1210cc6f64aa995463a341048a691f764602551c23722fe2982534c29d053215940f54a5394ae0a7414f8019004222f45208a531d9229a2529ca57053a0a7c00c8039156222f45208a53046e3eea529c2c705760a7414c8a528083000c0204a5794ae007454dc4470105295e00e8a57085a2902547c29b053e052409380f294af007c52b8a61849a08f45304a57803e018c52b8fb700aa298a52bc0630e623a2c00f8a5707fa3c0c5474a57803e003402686210592403424390d914ae180c547c05514cd295e00682c7058a3ad413b40558196432a026c447009a015468085ff153e22f40444a5383da07942b0822a9013293465d88090fda2902528c23d14f1117e12c837480ab111c042404d88be294c30285f70c0601545718ad90f822ad4219842f15a63f040264055885e17dc529804d0e66386402a8ad114a210b45514a518236)))) (q (q (q (ReplayFast.packedGroup 6 0xace1b682b29c3f128442841c18b3a070416d4c1388e611545034bc9894212544288bc9140d06fe2d181bf05b53046173835f0775303614289d10d6a268a3accf7507f109be3ac807681bf037c0b8826e98133b6c0424c07834a382a601c2e706be0ef2101c65304060b4a5f4c5e7040617aa5efc54100312f76193888695571d2c32d4a8383f2108a26cc2590bb9041e26c8a83020e235c2158be7085e387c5554a838226041c5ac8a8317ba047c46b8bdf21fa2aa435083b70e3630342fb892918212f7e87e8bde97bb2a0c46b810717b92f7e3028c1297bb17fc2158bec95e30edc4944a83885e235e26c8113020e2d640908be317ee17fc2fb8605180e3024605842d076e1a7c4948c0317d1136626c8113020e2d64090842700fe2bc226cc8d709b2109c5414b5d952e018a1f9c6550ca60fca541c06915052aae5fe916f17b5136646b842716ba235c555810709b210ac5f34b5d91ae2aac0838021004a109c88f8bf116ba2fec2178bfd1a022f9c75a85f117fd2d7610a8f010e4e3d0c031823d17b5235e5558113020e2d640908bf7019610a446b82531d3601f45ae4aab820e2f7c0908aab17ba2d72601c71b1805350e2ff804c9557032c55582831d3534fe2178d0097bf041c5ef8eed085610bc2ff8bec97bf041c129823d085e2f7a5eec107024217dc6048bdd047a23bc77686031f6e2fa460287e117e5334617382ef03d530761e88c158f3a3b845ebc8df00c5214e25586831ea91d1e10790e088db023c258846d150a1e4c3cc8dfd0e8e38644294bd585960af41154bd38a9607125e8c31706ed1ede27e84ab0f6d2f3e019840500bd2f36011843920e52f2e00f85591a7d237e11e825311be30a25e3c47d07f1237e11e88df0a8a093460a8565183e10bc6918c2491bf093c11e8237178e309421487b91845235646a88df0dce234246ac6e10dee23525e3cd4318392d665e3823d04df09bc5e88bce95db00f42c483f684df09bc3018bd284df09bc5e68bd5179610945e78b591f762bb2325c5f70c9633425eacb5915da09bc8688bcc96b309bc5e68bd717aa10b45e38bcb00c61cb46ff8d2d16b201ec5e78433085e430a5ebc0630e5a37fc86d826f179a01ec5ac8d2d178d09be87787ed17ae437403d826f16b1437687787ed21ba2f5a877c08917a310945e850e58f8210042c083f7207634dc01e827497a32f445e550e18046288439c8e1497a339bc232842717a143762fb8bcea1b717fc5e7426f84de2f1a867c50f1d25430e74b8bd0a1471a5c31150998a5e08b429a4295852a0e14703907ea12f1bec7e3419383263a1a845c16f1f954216179866488470e74211507f8c5a0ccc1534ef986de392a769c2f51da6015c75281bb059e0b6c2c7822a94071bfc1b183bc8c7318e477c40c18182280a83ec0b514611dd63df87748273023c09c504da10e2ada80cc4b119790a6e14d829f2031410e7eb87310e8a3a460478e909f83008c74c4abb9f8212ac55d503994da28cc4fb502b807240e280ac5251f591f6e3ed806293531b5436c89a8a003016c1154ff3803642fa7efc29b05320edc1bb4fd5803e42fa7e8cd01117a2a4a7e0c29b053e12c480c8a4e9f6308f467f43db87b611c27cbc8c50b4621ea7c1c113188139e673c83cc927f3e0c49f88d09f071bcc37788dc9efb0b2c1e04f718dae237a7abc39107813d36126823d190539161ca86cc93ff0e5438183c09103006c440493d93fe24f24d3c121022630ea46bc107180d12f625e89ab0972269a25ec4bd09762692459c24d2205220610b8c308b4339142d0811b17a516860878e448b3704847ec8f4d0151165607b83e68b27164c2ca88d88b27166c43f85931101166e2cd85a111ad0cae45988dd0656224a75bc6eb0db2237a438c8cf10e12a262818eb693ff27fc25c84bd141927fe4fd84bb13fd238603685430a1202b2122c24515110e4e1c981648dbf1b7c4704f4191a2234c36a88d49e3700f480a4f198dd2284249fc6e9127d30c60da81e897c7047c0908be286230c440564a3185d6069406a4a178c9e19443874a138ab616ea508c8dd0dba238249fc8dd0de6234a49ec8bf118e12dc460493b97a6309c61882ff048a222246dc8db0b46165c44048db9106166446d493989ea13542a149218ca20e54872491f8722194c10190e4919f16442ce8a16919b1b5449c48719426165c508459591b61654441486b927624fc49e8a3089c313844358599142121ae48f84e18b22167c49044d7871e3bfa26ac4d509ae233427088d489af137426b88ce89ab21b443584d510e13c2e2ff85f11ab93c0e1f784889ddf094c8214edf8bc2192a769c2f51d4a015c8264e9188d24372739c2f71fa9251628b811b1289173683d85cd210939b620c8cbc928312c44a090a29cd31a0c7744743827a3dc43a18a669cc734dc7e34e2f9f7e046c78542b383aa0aca70ecb7d0e9603ea4a2c465128a3a5a1e2c3c51f2d37b62368c1a9a8313fc60d4d3d824a3c8269ccb9d1a6b10ac5c24d318a561a742684d2b8d860e742794d218422083c5a4453f8a7e06e268bc9c7063627ba689c2f30cd124f62cc893c9277168c2cb859d127533363a5801907e2030424540d9807e0362592c15102ae42e2517c5eb0bce080c2c549b59f7e1cc43a28e8b018e044c2348f18935f10e40308e751d22) (ReplayFast.packedGroup 6 0x29d63dc802700d210cc53a8c931e961cb46ff8a8300dd29d62168a750bfe291486e8dc88fbb1f747a547b58f661ed47a18e8b00c60a34023517f8c0617fc5dc5145a28a2eb28bdc6c70bd532765688c9c969f18145a751798c0a35ea8b7ccd915a2338243ec87d051a22428afcab51171456e2f28710a2ab24640c3514784b2406a8a2cd011ac944f62fb8b3296af18145ab51278b5634dc1d3511f9a022ee264dc42d193544560458e32a1f72efc6808d7896f333746808b7896e32dc46808c98a1e313cc05f84ee9f53003c7d450ef8aea179a870c6051ba5437e15180a8956b0e9455a4947850e251a847c60517213df63028d689edb17dc6b3458d8b1a3db4217858d1ef93f767ee908ea1bb10cc0318e930e5a13e43b1458d8b1a10b42ff88df0b1a10cc749850f0856318a86dc5eb00ea13ca827c53f0181398e35f852e8b1b17fc2c64a31859e28c43244b65a2aa03d24c2cb2318cd163621984470b1a310446f904f17ae39bc749898516c9163621784331cc6237c2c64f2f84b22ae2731cf2f1cc5430e04a9034a18301947a187b320bd31863dc8c609e5f2f5c3968e0911be39bc2198e930c0a1ee42198c6715121afc24790df0bcd398e2fb87678f7231922c6cecb1d2504fe29a84f081db09a417f84b3027e3cbc39d858d0ece398c076508b8c0630fa70ac0011c29398e002822e822312ac27e84c2800f001c088457d9cc6179a1e9c3d30af93dfe7bf84f6a0ff0e5437f8fc6a0e73e3c137505f88663fb2827cd0118813e562fb8c768c9708343254f7d8f72312205ec13702ba02f45ac4f7b8d2639da7b6c5ff189909ee1cf85e504f505be0fd85a70e6d05b60b6817702e605bc40d449593be276424a89d69ecf180c21b41ff83fe081400c41c3873e070a2d2c5a50e6d3d5e64b87371451081e0838066806300c41034f5587fe40327a3c333197d3d161db87189e1f067c7874f339c061c9a6a1cd4315253c3e1b281349e0307e42f447e78fce3d7276fc2c11e1d32fe31689a3197e1a2a34ac69501593b4e1d385ba9c8f015c8274e0b85de391a693c6750c66349a1c0c1a91c150c161c083049d8709b41358b749c930b04167822a85930b247244a03872a280a752c2bf1ef923b619b88ec94671b945194e8185f238c20c9c2f1032527fe17989fe843309c410c46078c66181a30fc2990c3d399618c915a9cab44548bc4ad1887e2b42724c2c1224d0fae89d83ea9c67045c7bd47d18a461f425e2c4b51789388e07c90a8810f34040434e1f807e1144044438f871e0b9c1a583bc9bf30d641cd4df1834e14d2617c6330cea1a9a20fc253083d304e1c8913e981b0e447998f56979340cc0414b1f815a45ec5f34a8399ae09a45c34a5585ee383250ac04d1525281e0d0837c940301e45c549d19be6336a4e1c2bf1c45268e16b907e92af08f46694927833e0dea2e6c11b0b9923fe11e8ce891f308f41348f46919310fc52048b585de3d5a42acf4500c510f6258843c90a30f3c737879305062152427c1071ecd2026404806c8ff308f43fc903688db04242364809a2a62ec20efc1cf03be00623fec2c11d011fbe019914480a7014c18d833311691fae4438e651115115e22b8472821712c40858ad68f7711c422d47a7824e1e2e0a680f68ef71aec33d47759eda1dc614f809720691d3615f82b50c911c860a390ac8e13202444846af81fa3d845f1468d97d21cdc2f346539b56348c6ac46298ca6193c51446078e124212266c4cd13161b744c345d3849e01b2266c6e30de626321d6c8ff0522255a1c1c2cb0b1634da074c443095603a21bfc3fd0ef50d5e0d28eea86ab19dc35743399c661274250897c866b044c617402f805e4302171c0b7016613da16fc2f10722108c16980b709ed0ac60fa8ede851712747374189854e1dd46f840d793c606244e182e3051625dc06b831905be287419c83211192274474f82b10c1a249c1428f9513450b7e3a682b31192249c18f8c0c81af0a2c4bb818913860b8c50d8a0f01ae0db458f837e81af0a2c4bb8a1b0312270c06b87eb0f76278c50786f7143a1c4c312806d06a60dac4e888c909761a32145c2e3143606244e180d70fde39243f587bb0fd21dfc4f18a0f0dee0b7c19a8357143a1c4c312806d051623241aa89d1070219bc6fc823f0d150a2e25d86070516174c49382b714290d5e19a82eb05321d34464817d21160eb447c838307020a2c4d189d1124e2a0c1ab819114a90cd619b8335143a1d3446442e39d86283a06bca0f1c3e278c50786f705c6249c06b828b12ed0b8e24a82e3140d062650d8a0f03120dfe24d8a0085c7015c71b41899436278c50784a110a21bdc0c48495140e02dc7bb84cd0c520b7c3d387710e421e2c3fe837f02d605f428988c905c63a9450e8713124e1a34036828b13a20d644bb47a78b1e0a9c0dd8211124e0bd482f87a686ff278c2508851099a1bdc16f8fcb075a23e41bf83831346064403a8e551791062650d89e3141e128442884cd0dee0b7c3f78e490312232484588f901660644752884e8313286c16f84cd0fde392425088510dee06240b58ed3109f0a4449341899f960eb447c837f07060e040c480b313462744077807502c51336198833311922874171c49b14021254266863d1825035e24d82e3140228540f0884e809f0bd405a804f01ad)) (q (ReplayFast.packedGroup 6 0x10b40fe88ef085633ea0fecfb7023a10ac1f4811d048e07f429242478bfe10cc7a187b3048e04741f4905f0856123c12c8b4a891f2d2c5a78565203510ce26d83e9086607f4031443387d210cc4778b18886704741f482470aca3f6426c88ef162d04762198fb700c6123c08e842f083d123e8688433891e0fa421985ff1661123e223848f00d20fa4041448f87d210cc22385ff0f6110ce217811c83fb093c551411d823a123c21981fd0c0a1fec7b641fd804e21443da911903fa0a3456a87251c2110ce219848f823a123c1f488f9162d123e08e83e9219a04846f98b1288670484558411d87d20474219848f1a222cac1278fba891f04845588433023a0fa45958b1b049e4302219c433023a433412381bb0c0626bc32544338f9204742ff83e9048e10cc25c8b21049e018c7378e931e4a1cb4704848e8973049455184b8891f18bc0dd84330bee180c68d848f1ded1ec66808aea823b17fc3d8811d048e04846b282590c06358c2ad901b1ef904761238447219a451412c87f9023a177434f83d10b1e091c0dd864b0c0a3ec21e8c60321c10476012854507a204743ce47f9848e09641f48b17047a3c945a78545203512e673784b91d251ec63e48ab107d2091c59882590c061814597855b20362cd23d1c603169119ce04a8f8687d317fc2fb83e88b93441c39643e98b9210ac33983e9004e1724216843302421fe467d46738b9210ac1f48df30b9210b47ee8cfa87d3172421585c9085a19cc20482470ac240c422e822108660f8c3d180610e5a1cc470487450b6e15d41f4802100023ca476347a3822604842c68079175919ce2e4842d08660f8c3018dcf17723ebc339473d8c0a01b2352c121224918ae46a88b88b93172431586a51af21cf45c68a451ada29ec8bc473d88660f8c03c858d00f2107c7c191708c571cf422386a51a0217243158df7155118ae3028bc10866111c1f18b790d4208f44778fef025a18aa352c42f0b931a942e48d6508660f8c3d18b8d024237cc66e47a380f216347da87b31e86107c82e45c98b921a943d187b11ace337c0908df28f63172435287a30f6218143fdcd6915a22c3a3d8ca45024237cc3d886d322dd1ec66f9860519c11e8e21983e30f46163403c8b8716e608f43d88b7b024a3fe403247b1848e156c12c901b211d1e8e21987a30f6226bc8b98d108f633ed43d98f4320ba0b141278cc28f47091c2ad843304b2406c7d78f7c8d4b1cf422386a508661fea352c6a50e7b446442882830eee1cf46ff87a30f623ffa352c5c910120f8c42786a50b1a2744127823d199d274653a8e6e8d4b4024352484f848e156c1f182592036213c500858c909f393c3028dd89013172421983e3109e27442c680790c0a202474b89af00c61cb47048b0c93a3213c2198e4f225e26be127823d1991213e12382210ab609641a28f2f06de447442747958c0635ca2e4c5c90f2a10bc30188f91a051e562e48447085e180c5d445c98f2a17243018d63024227423cac5c90f2a23e48668cfa8f2b180c88c8237135e2144127860505061ddc39d8dff0f2a1ec41e881fd0a8a12e42ee8d330d3e374a2e4c3e316e217242c64a0180f23c545d745c98c06280430180790b912dc63018b709753447c6b94b718866393c67c823d225d1a9672788ef19f9136635284d896cf12bc65f430b824e0c2c07b4b5d801e4012254c469095129ee76c8fc3026e11e453d8fa0961f29146b042478c06091a3dfc3a10fe904260478109014d1e7e0678e3a89830a8c08f80a8848f091c2198e97048e13043df879f1e9a39bc88d864b80c61cc4745872d1c1239bc792862f0bfe192c708462ba25e1632260c62b048e1efc21984c08c57091c2fb87bf16ba10cc1f18e932232181431580630e5a3824737843314ea2c3c74b8cb696bb10cc1268f4b1d2618143968e0907c618ac88c8e6f086629d458780791d2e2ec2587c079161b39bc2198e9308ca440c2478ba907ca1afc8774a7580f243aa3fdce9722891efe123879f085e17fc1e5844716e223e4642479f9fb6091a315c51d0b19130674b8f4c848f17dc3158247098217fc2178d78898318ac260824d048e10cc8678d668d171a4c388462b8bee1304123842b049a10cc2ff8e930a1e10b46ea44c1848e17dc2ff8c9b1981091e21983e30982091c315824d0f3e1a2c21785ff14e91e7e315824d1c26130412384330f3e3a4c03c8eca8f3f10cc8678b2a8c571304123862b085e17fc64c462b9926143c2198c94848f10cc1f18247049a1e7c3458f4b1e861ecc1268e1308660f8c315902d0bfe3a4c28e858d085e44245a8479f848e0934709843307c61494345ce930a3a19ce03c858c8a4b10cc2ff8e930a1e10b45a5424788660f8c339842f048e17fc2928b0e8ce710cc1f18673048f01e41234673885a14943dc8b0c8a4b3edc5ae44c18a4a10cc2608b67049a17fc7498b8d0a1e10bc5c344c18a4a10ac260824d086610b42ff8e930a1e2eb2315c433220113063dc8b6c838f06c411787cb0ce610842e387c7098218ac23187870f3e1fec3df868b0a9e071a64ace9318fb08f463e4a759932384c598476384120a44822805e8a4b29d421585ff07c614942c68d3b0f663d0c7a5842f1931149664a85250ec618143968f4b193932565228c951e961cb46ff86051a5a45ba123c2470b19) (ReplayFast.packedGroup 6 0x42a403387310e8a10b45f3808f1c6635520e2c54b0b42071c100842d1aaa324421687ed1ab20844126811b00ce1cd43008d5f0e621eac3b087c51aae057435f8cd509ee07142898469019211e42ce84a68f8b09348b0454b838e08042a58079182d152e2d087ed038e08043e2824d00f2315c10891690a961d7a441c10f17b51f1610081c700f210b461c45a1885e071c1528c9f040235fc03c8c471f7e046c3998e190f8a2fc425885a08f8b0a941268d7f00f2311c7df87331c321cd438f811b0f8a36040ae8ce3085a3b6c0d88d4710ff098c44147c5854a35fc03c8c471f7e1ccc70c811b095616862168d0f1a8d071e0e385a10fda3d9a2d0c2a5038e08042178ca1085a323c03c8a8c838f071c3e2887f110a05ac3f68f4b049a1cd43988f430e3e1e5c3d98a8714fe10bc2d08a71225e181420d8dd3045a098c3e58cf894ff400c843842f1b8d22163e281c70fda10b47a587331c32180c5f5842f0216358a43fc7c50fda080443f8079085e3d2c3988797150e318243fc7c50fda080403c842d21151f1610082a5110a16343e2887f1a7e2a447a587350e3e0934897841b0c0a364c116826314fd2a463e28885151b25142c6487f910a16343e282a5049a2514217887e8f8b22140e382a5085e1f14152858d1e961ccc70c811b085a2f942588ad6910b01e410041c784020a9403c842f159e071c442815d1db6098c54687ed128a3d3403187350e621c7c3cb8a871d1e33e2546c263085e09347a587350e3e44bc843841b14ff1f2c6724885838e2b3c21788850fda180c4a28dc7086a29fa442c42f159e071c12682a5128a21fe6c58435225d071e5678201085e01e415285cb10fe05742168edb04c622143f686031ac62a6454e8cdb1e96093428b811b038d2216216842f0b961f141268cd315222a3428b811b20ba180c0e3c7350e661d8438f8e190c0a071a43fcacf085e2c6c3f6842d0c0621fc4428d62963710bc152842d1a9622146a44ad9849a3a4a567c201085e01e42c687ed0c06318253cc4b11f4d221621a8fae90ff10b46b547dd82e620423e2c42d1a9114ce1df853322bd0806100808481db03b45c140eb9a1a334c6a480eb17c903b66868cd317ca03b46a543cd842209347a587350e621d843cb83cc8e4b36ac6df87c51b650f362a58bd322160f32100c42f159e10b41008b6b173a27f45c2420184022b3c3ee8725110a44dc3f6887f1e5a36ac6df824d08ca14447a587350e3e29e483a8bfa94f31e9c56c8cee910b280489b887f8fda3cb443f8daa8e4b2b3c3ee87ed085a3564392842d159e35541008a011641080656787dd0fda10b4056820116d62e845ce8b8504aa29e2100cacf085a2c6c10080ad192235546af81250a221a1c7fe87331c32221258dc42d159e2c6a590ca631aad2c6e58d82018402388258dc0ad192233546aa81251ffa1cb43998e1916362f9c3eb82451aae098c1164b1b9ea63f946ab4b0d981e2db4086806c959f10bc3ee842d159e2c32587c4ab1bd92c363f68b0f167e1fb478a8b0e959f2c343ee8acf0fda34bc3018437049a440c3028dc71402374a575cf1b05a52b3e3ee87ed085a2bac567824d18f92c363ee87ed085a2c845868b6716352c365b48b0c96db303c3eb8ddc96d3041c3e44b0d990e2c32590c7dd16362c843f68b679e2a2cfe5b68f2d17552c8621c87ed167e34bc59080631e861ecc301902d1ba52cfe3f68f531a5e2c8430191031b8d2c86126824f19152c6e3ee87ed085a321c5868b0f8c062e2a586c7ed159e2bae3018d628fbb10bc152842d0fba327c6a382a5049a421c6bf4ad985fa3d223eec2a5085a1f7456c82a5085a1f741528aeb13fa093488186051b1628046c94aeb854a09340318f430f6627f45ca8d1d0872440c8168d8b1b263d4c1168bf304c6091467247dd9706323c3ee8d4895b32da46978ca095ab180c6a64acf8872433a558c6031b4103ae04780ea954710d421c8b9694f709648a3869f0d1a0df41ba86bb1fe929e60928a74817302e4169446783de025400c425b88ce096a075c0eb021529d62a58f20948b0edc2964a018d3e2bc24e8c259205126be70d811092833ecc2ee48d58d761c3a45dc6f31175213e3ae8a668ff3043c4a045c785fe1df2152c42f054915460ab8ef08983171c2a842a5854a0474260842d1aa9130608e82a50982213c5ce44c1823a0a9426090d11675130608e82a500f21fe2152c11d054a29e40908df3085a3352182c0f501f604d426783590bb90a9653c82a51fb21cc4745842d023a3ef459442a59fb21cc43a2811d085a29e45c282a517ce023c03c8e3318710a962168fd90e6638643ae87310e8a1cd438f81210b96047406e80791872235412684690192144c71988090982166c2378187098e001421082a5060a08d466a48d5885a01e461c8fd90e6638643ae81210b96335411e84690192144c404859b08de061c08a8b67098d220e7cf823090ff298c6d94851873617aa427c8f919d5202608d8ad88ff7444459447f99f26314a3dac88d033e257a3d8c05311761f7c45147258c02357a37ec37121e9192e33a86fd0d55149637e8fc689732b3c2f443e999720fa459f448f98220eec17981eb0a8221aa219c87f0b3a220a1f4ccb904222c2a123c6bf0a4e13ca11dc23b19a907f616587371a6d04762ff811d0f72))) (q (q (ReplayFast.packedGroup 6 0xf9c6f448a98a5e426435f807510d122263c7839b0bd6179c03a80f516ba024c87f478f81ee03e40ac8725a1722d722cacdd30f7236fa122c8951112224c3c7888a80a70714041909d007202240db85dd085a08dc02982990c72077c0ea82450b2a22a40998e7f1bd6024c07880971a4a0ab4311867b2192179443585890e4a21de43b8a2b0dea27ba392c8e113721c92454c6390f6224fc5f1814921360e3c0d645958c721c64387819f032a0e6c2ca84a6848b00e40d081ab032e40cc12287b1066e0e6c2f280f707ce0fe23d8c06d023e10cc2c44245807240cc53c871080a7177411b842d010600e404489d500a639fc0c581a11bd6091488287b114f2243a43bc6f10dde1ba44f647b18b12180c3d8424580721fd409980fd0bba08dc21681c516ba03ec651839b0c1a179c51686630489210637c86e313ed1ede36b86ef13e11ec66af90871b6116268958d76861f26fc4de849d1081091625383ef192e3ab43db884d013a26fa029c9d5038a020c04488a900a60654712880116ba098c7f880f505e62f8c219893f0489014e041808902d6172c0d68075029217a45f1830f0b12254432b8ea110ee2a7402987b10de222aa54ec605015921de03680530f620a4443b48a993aa10b42ee81c5010600e4044816b0b9606ac0cb90330fea2a746f4910515ae1e241f388a907f2179419b4ad7885a426c1cd833700da047c20a8abf918e454445b4a9d96ba03d454e49d5838a020c01c80891e6a2754099819f031606846f58719222644145ae80fa93ab02240418efb1e6a10b42ee81c50072275455f8de91c92075c14f8a7f139a3a8438c4abf838a020c2ee842d1e6a022477d89d5157e06545ae80f517c61e2420a8a4f159f231c45783271149293e20a80ad0a86140c460446d809a285452780ad08da2ada55fc083011206b40a48a9d97c62a6620a89ac93ab020c01c80890356065c20a900d0e9637a407a88a397c626b2450c053114222ac19088a2935b21ec14888b69357020c0c890b0935326244c386ed12c924d64d589a91359233649b88cd1269272e4089149111d237675687d88dbf3d0475b86df11b926e628485150c06371a4d9c03b0a59056e0ad87f48cab195484a462b8c5602b239ec73d0159146e3458e770e21143e28d850f1ba5044608887d90e4a0f4430284fd1bb90446056854300da0444284914a8f3f00cc51284b907de1e7a3ecc7d91a2e27523ecc7d906660c9c4e547d993660c844dc47b78f6e1f646ac4111815a04446994a91873a03ec546c30d0f452a1e0ef85dc93f7282c4fd849f109929fe15f81b5138e07aa122c24500d929e62f2902a94eb180c3028245981e09146824a7197d209d42f54a6d930a02b23e1c7190d7639da088c1110c0a1f0c5868bbc8f6f39d46b587b71ac528ce89680ac94430b4c20a8aec938f39244e3822a93770ec47f8913e915301b44dd88a893eb0e743638868873b0e841ce85ea939b289477383b91d76271e6fd8f00937704940868c0a930b1c6439e49518e3224fc03688a980a622a445188ab0f1e228211dcd550476355c34384ff1311236638c893f116736c46918d5e86530ca444a8bdd1111221635f85290e2d168e192806d082a167e45b86f5118910ce21985a30b3e2362315c54300da1424315486f944a005c2eb90c91f1121a62f383ef09ed0c8e4068869093e21ba18ec31d12aa23b44dd8323139921fe7ae8d7114c235a219bca6d207228cc37489f4865f22cc19b89c7065e27ba19ec88510fe3d746b04337867a0cdc4dc48b392a226241998964910b142427e8f5d1ad121fe28a8d231ae11fee7b085dc863b0e8c18e89548f8b37344c24739866a04d449f406f8046110c510873900dd1e8e1cd87651dfd152e79a8f0489eb055c36384f4807b00f425c44a7882a0fd20e3c4b9059e121c78d41c5885e071c0e2854b094d16861d08fc68a9707140e391368837454c05641c5885a071c0e2842f049a1fec1078c890ff50a2e01c8ed1011108063988e8b1441071e21787b90516071c3dc82a5194232c430184370b02179c35f8605196d071e0e281c70f72080420d858f0f45106e20d88b3168d106e5a485810bce1afc5a7420191660802145cf4d2205080610080231d91080630181c5038e1ee4145854b0b42332c1318f4d00c61cd4758820109f2106c87087e11d6516866e387e11ac1152e2168b86851707140e387b90516080220dc6bf0bce28b42c08c051a4233e412282931a660e8c34f87148517093414590ca8403106c1008bab0b02179c35f8605176108066658263040233e42c086050bce1afc67f441b9b8e1f04131820119ed0f366fc80fa840306c412080631d261cd420d87e2838f071c15281c500aa2cda0e3cf150402143c0e281c7054a3d2c39a871f049a083c7498e8d0c0a106c001842d1a96354c11682630462334a100c4fd086a2b620e3c2a513fa10b459341c5885e152c0b581c7038a08041e68ca517b22f1453c43cd838e16840e287ed079a07142a581c70b4208047a587331c321fb408d87c51f462fea3e2c11b049a29d2100c54b038a16840e38201226e1fb43e283cd879a36aa3e2cf4b0e66386439a871f049a05ac3f6811b0f8a0f346d9815d19de3b6c0d8887e8f8b3d2c3998e19157d07160e381c5094f10b464841c5849a152c0e2816b038e) (ReplayFast.packedGroup 6 0x1c4489085d30fd601b22d1c5d900a516261f384a6865b1e8c33c830d17d238f214fcedf14c906361ce885a82233a8405fc7190e1e06341cd80fb215a0a7c75d4053817e014c6f781c502221624216805700b21fec5f1876d0b46069406890490659168e029858900ae07140888def003642fc3fd8be3017e00cc02c83f50eda02dc576842d144a0efc042844b05a60bac196c011046e0cb22c4c11100a637bc0448083135606940c88791100209c4713909b17c626b421684148223289405f80531bde07142ee842d046e162400d803300ae01641898aed07ea37c42d181a50322034403c80cf0e5e3bc464b86a90e961a9430c8a870d621e8c08845a380b237bc1df83350e5e0cb22c4c5dd046e10b405f80531bde022404181a7032220041388e270e5e10543d88c970d4a24fa05fc053038a0c8c05f86991d3e162402b88788b1302fc0e280890106064440082711c4e21e205fca25038a162400d8033062601648208aed07ea02dc05f83148b13022404181a7032200e440087150e32179474083f888db07140db80890036192a191c357034a3cd404243158e2a1c643608efc817f02dc0d388ad2282456c84c4053817e04cc09a818b00a60714191801b00f20c542ed821d209207b400b88aa862b071409983152092176c15e8f0d12810c8e51280bf026a062c0998053038a020c145844b04e21e441918e490682176c4a0800f218d0c8e0e285db1e1a03ea18ac879038905a62e58a69009a285478a8ab6817f05a402981c5064638fc236821d00b602fc042831513760ef218ac315023e1cf218ac1c5003608748248e3f0bb6429c4538315064a167c03640bf8066016c1fa9041038a08748248217215601e42258dfb017e0efc19a8791090602ec4d98ead1f8e37a4384862a88db014c0b483231c7e172c044808317aa38943c8858917c6176c216846d138e0ba42d1458997aa1e4484d432d8b3e230c462859d0b110c8e0b48053038a06dc34c86930646006c019821d00b6085c824904107ea192c5f183e7111202141968d270c0e1c1c2f58e6703590cb634981c500361e8c01983f5042e1a643698a25036e0c4c6f4862309023aec192832c9113087451290ab0896188c2408dfa8c970c4c19f432380a61b4c0b481c5036e172c044808317aa1e441918be30bb610b423689c705d20bbc19282f7082a0cb6452888d118607044624323867e052414f80f282d3014c0b4906f02d20714029832d003610b4019805f08e222248248e4b057e0af433a85eb0bce09d41f780790a6a196a0b4c1c500a60cb43fd8699111218e48248e57057e0af41918079110a05a413a81ad0c9617aa191c1c5065a10b4019801b00be014c7f987fb17c6222431c843320920af41608e57144a1a640db86930c460c5423880850bb63c3449d845b115205b423e8165064522260e2887900a51fee2ed8f0d0ff521e62ed8010867f289434c86930f4644d2196c053038a0224041844b0f22426c5f1842d0bb6004472b8a98864f25a444b428193b20a044cc427f864e226413f8878864f0a0444e86ed113d03fe567833f13620cb44e0405380a600cc0e2801b085a177475c823701fe222403c8327026639fc0c581a1115626e431c81d500be26f443b8ead09e20fbc435850f0a2236aa4dec4710b12445c43549b98266024c019865516ba016c85c83f512a33bc43a548b18de61be44f948ab92c603ec1cd87a30bd60c3413a4327911203fc0e285dd046e014c019801b085a0c9c31c8a8703aa017c4558be307ce10cc1fc8589127e06ac19b85e510e922ae31c80970cde06541c780f68cdf40fc33781ad01ee14b41cd88688cdf11c40cb814d1fed0c9e029888900f207142ee801b00663ae445388ab038a1774029801b00663ae44448079114e1d945f180ff046e017c5ae896309720fbc33781ab032a13c47568326914f00cc32a801b207e21445ae90b9073a2a3407b485181ea03e44b18e6710a1222607f85dd046e014c0e2842d066a04d404288890c72075421985890a6a1ce2444c44b077e071400d80331d72195444487258eca19be450873c88970e7485840ff838a014c00d80331d72195407f81350266067c0c581a10e321c5431c86c107361aec65187210e4903fe0e285dd00a6006c0198eb90cde03fc1d881ab032a0ee4779844b0c722a1c3218aaa8897065403c80330896229c455cde900b60f9c1fa48a78066006c02f8b5d12c61e7a225d03f01ea27345ae40ff8cde07142ee823700a6006c0198eb90caa10b419a80851dbe3cd41dd90b918220bcc02f8889086622a43b2854b0d7e0c9c5448c5717f603fc6ac432791a6229c4588327089519be0e285dd00a600cc3378079125222ac31c8a8703aa1c4438c86c10736065c07b874b17c63c6c470c27510eb21d4144828710f121d643a8291113122ae029866f125207142ee8237003600cc75c88ab17c61d9445080ad0a86140c225476587361d943c4444b815a150c21a844b1c061eca455c9290066195481f88ab0e2a1b041cd90b916ba03e2455d03f032e03dc07a874b0f462d7478d830d043a38f2337c5dd0066071400d8335010a19bc31c81d50e3222a402f466f9e6a1b4c0e285dd003600cc75c86550376172c4448789114202b445588a90a961afc54488d31172229c458866f1e8d22ae019879b201a)) (q (ReplayFast.packedGroup 6 0x7140298169031a3b3419486c70d8a40d423e8f1b09e2054416983b300a607140c6816906521b1c76686c5206a11f478d84f102a20b4c1548fe70bae096489c432f8dde22c2194cbe909e617ac7d68e66862724dc36c86eb12850c3e1e8860318ea25146bb430d8f8a140462e42bb8a1a13fc62942b58a422c8c2848c5e835b0aec15a418d838a014c12c818d0d2e175c34f81ad06c639140088be905de08aa0d6c053031a1a7c0d68fc70896020a15dc6f911750ad646886f5117106b60c680530d3e14b40d641bf9e1a3c8c22d84c907e906b60448053031a07140b4869f0bae09640d681bf00220dbc88e8ead0533041c43e41ad831a175c0e2805304b20aa47e98be913a2389c34f8e3f036e179c2f5842d0632020c03a81ad01fa3ab4487832f03821ae425341c1937e282c0e0896e850330d4848427f829203d20dfcbd51c9208ac0cccdfb03f217ba0c6c42d038a014c12c8a250bba063414c82a903a6078c0cc834b06c2304c7ba8019037e09141e084a707ce065407b41bf944a2fa433d90c305a506660e2805304b217740c681e303a60aa414c8545144a10b40cc81bf048b1aec36090351eea006404a845915d506fe02981c504b210b42ee8545031a0aa40cc8e410fbe0de407e852d0a8a0cbc7568876833328945f485eb01120664176871083330a643ef819901fa0de41cb82d3207e235a0c6c1c500a609642ee8545085a05a40c6862b17aa271c1be837505ee03f40cc8e41067a068438c41998e2209120c6c089038a014c12c86b102d217742b1842d063206341d783b3076e19940cc8e41124d06665128be905a606fc0cc8381136506fe20a8f7507ea11c47568e31061e2474507896f1416283436b81be831b014c0e2825906fa049c1ba818d0d96068438a418d80a60714216818c848b0cdc197418d84b20df40d0825906fa03f42ee8545031907964ec8a0d137e2b6c65f418d9d5a1cac43b832e8223257c4a7831b12b101b6140896e80a706340e280530ac6344c0e280530222158c0c68e5118260d5c0f28079032a09145f181ab033e09fc2ec85d704760ca449f806c84ff0714029856502220634609835703ca158c7288079032a15141dc827f042e400439e870884ff00cc00d805f0626176432486b10f3d091600d83130bb21c2402d830c83cb06346098357038a014c2b18e51022200cc00d85650a8a06dc09a83bf1dbe0eec04285d90576087417981e500be0f6c122878910de14bc0b2880104fe1bfc88b85e684ff04d419a83290e1e179446d87e71a2909160e28085006619542368775115223520c6c11100a606342c481c503b600cc00d864100be0f6c2b182b5058218e432a8245026606847c385d7012e1dc407890c91fed091603c816b038a076c019801b0c82017c2b182b5057a0b040f0874d0c720a6432a85cb1f0e168c3378be3013218643558f37048a09d413f85d28cdf07142b280970cdd168e0e282bd036e16545f188e08b2b025c3b886bb0a3516260e28135066a014c0c686390aca15143b685350bae1ce446c850f8c0616520c6c111006619540e280530ac615942a2850f031a37bc2b6805700b2069c0c88aed07ea168c2ec873d0d62175c06780f51de21d942c445a3910a1c5c31086c1019d0636088850f00f200cc0e2801b00a6168c0c681330316068418985d9061a016c0ee83f512a21c22186c6b1115506360e28565006619542a285d90e7a1aa410e805b03ba41041fa870908b206341f39035061a03da354c1c500361ac42eb885117c61c922d1c50f038a014c2b185a30266062c0d085d90bae1c6438a86d10d761b043588ca28b47044428780790066071402985650a8a168c39e86a900b615740ee83f5110a1d2a354c1c50c92159423880330caa006c02f86b109720fbc2eb885108b61d94354473d8b96013450a8ab714de256a287c111038a014c2b185650a8a0cd409a80852156112c39e87090ada015c7cb86530eda14d428788c08edb175c19e473d810a112c0e28135066a0444029805b0e7a1cac29a85d90bae1ac439c806d0ba6399239ec0530bae044402983db00b6021422581c5215604d419a801b0ac606dc2ec81e51152444c43e831d10de2a2405647098066195400d805f07ea073406090b88b1323745364325864a02b219ec7191cc61c42088c5890222067c044432f90fe22ca11dc39b14e104462d1858901fa28940e280530aca15140448083034200e46f582710266175c08886391f0e02fc0788771219229b419788b31eba08ea197c33d10ee21fa088c0530106071451281690b1204cc2eb844b007202246f581a10316168c384832f02220e6c88984f31d590446197827101f61c844aa86b11a4a23b417b81111162174a384c0530106071451281690b1204cc2eb844b007202246f581a10316168c056870922261cf2384c0fb0e421ac469282f713091ac600790b28d531dec81a462b97aa0bbc4e345898b46071402985650112020c01c862b0d5216247c346a9838a014c2d18089010618ac5f187650d52175c0d581c50ac6159419486b100da421449f46b183563bec52746a9838a014c2d18089010618ac5f18565082a1a9645b828f111918ae2b181492136175c81f80f507360cb400780170c5618e40ed8e51066e1c4489085d30c9721cc148888a8c57079417b82ef066e) (ReplayFast.packedGroup 6 0x150c7308d0c807707142e5803b085a017405c804d142a29cc11e842f209902e62c085e70cea34dc512855b036e02e416486bf05b216d4789863320162f1c31140b98b0234dc2f38a250ab61f040db8fc70a4a425c37f90d70f86087c16c84810eb1017601d81c5085a172c797842f00ba013450a841b156d017601d81c50ab616042f38d37144a1fb40db805d05921afc36282d90b6a3c4c80583f908fa197c10c808280bb00ec0e2855b157216042f38d37144a1fb40db805d0d76020c036c581007208641fc874b1bd216d4330865d05a61204311405d8b0234dc36686190c1a071c2c08d37007208641fc8a810e960b046f48a5680a7304c538403b885e071402981690172451c02e806d00760f4460983c0807707148a385350036096485380330caa06dc01d86c7031a0344311847d09dd034612c82af0d460dd41cc84f28077071401d821d0036096485388810066195421681b705a617743518697037e188a01dc1c500360964853888113a23c340198655010a05847c782d30076120c3ff406d80ba01b4225808480db014c05c816900da071400d8259214e00cc32a90b9036e016c06883f480db0714029825902d202e444080330caa006c85389d105a601b405b87fe80db07140b4842d0172014c00d8259214e11c444080330caa2744169806d228e0174298865b01720714029825902d2006c85381b701a31204161406d838a014c12c80b9228e0d5a02ec1c502d2006c02982590172429c8a380330caa10b40db805d08e20d5c068806d028e1b1c0ab818d0c4611f427b418d8d2e0c2486441478036096485388810066195406782d302a2120c01d83f500b63c3202ec05d031a07140b4801b0066195405c805304b210b4440821d214e0ebc8a38ead0a5a1c34067900108e227ea02ec1c500a602e48a3852d00b901b615786a30c8901760e2805302d200cc32a80b9031a01b48a38ead00b901b612c812700da072c30f8307029603da036c1270036096485381ed06e6005c18380f5028e42e202ec245031a07140b4801b006610b403681cb00320f9c1fa805d218901b60e281690172014c12c806d048a063418c805b03822822036c169038a014c12c80b9110201e40c682450502016c036428184ea0e7c4874245838a063402980b9228e11da0f2d013106d06360e280b900a6096478689d102d2006c8538881006619540c68127050106360e280b900a6451c756852d04b200440c6836f053106760838874831b07140298259017217720b1c30d056a0aec8ae8c5481af00cc32a8aed019e017a05cc1c50ac605a401986550036014c2eb8eb901ae02e40c690990a6a1afc5f481630cd20cf460982df0e1221a47c78e6682c7035c0b480b9038a014c2eb801b00663ae40c685350d7e096416082bd05520ed419e82f90e1221a44548162831b158c12c81b714021cac06881ab031a076c503418d8066195400d81a1034e065c1be837900be21a47c38e3913ea139c04a8aea81a3087415483b301a20bea05cc16901ae071402980b9031a06720dfc483012a1eea0cec1c5003600cc75c8655038a021486d86c5206a11f478d8f8f09e106360e2805302d2035c05c801b00663ae42eb8563085a09640db82bd043a416c15486b1031a02140c790db0d8a0c5c238886e831f05745b2418d86fa0dd42388e2d025e13cc8138e388173006c0198eb90caa28042a883290e561b1481a847d1e3613c406780b902a242e416983b305f5035e02980d7031a2914297418d838a158c0c781690cd2035c609801b00663ae42eb8655085a06341e0870f048a1aec0f2418d80a6035c2a2842d076e063430086050ca5063e06b842d00a60ed41d98545031e18040df40d7838a05a400d80331d72175c2b18655085a035c334819d0a5a1c4412286bb0d8207962388017036a40d47bc82d2837f0c3c459419d838a158c06b86690bae1c6475688770a8a10b40c6c50f1165035e2eb81c500a60964154837d01ae068429740d7838a05a402985d704b20aa41be8375043a0af415f82c1003600cc75c8655085a035c38a83150cf20c5c0938fc9031e021440084710bca0634238819d051e0a44414849d120906760ce882b093a245a0cec28d0b32259a06bc1c502d2014c12c85d705520dd410e83190376172c7208ead0e560bec02c80d6831f15143f38d6314c635aa0c6c18d0b322444416809d1255063642e8a23013a271206bc1e501ae19b45064169833a07140db805304b2063c0b4818d069606fc161ca250bba1a8c85141bf84b211f478d822b037d06760c781c500a609641548fd3058605a4216818d036e177435186970c4611f4253418f838a15941a5818d0bae05a4512818f18260f6c0ce839687b7014c1a583b3076a14d20c7ca25038a05a42eb8565069606340c7819d07020e5e7ba84a687030e7436384f6833b28940e2856509ce11f41c085eb206a0e5c864418f8112014c2eb81c504b20aa41be83750ac615941a5818d036e2804093819d031e1cac20a82fb08e20f6c27b83f51c72004c22d43db89ce0f9c2f383f103b90f4617789d082c73f240b1434b869602221c0c48314410d5e3ef847700210d2e0e28053069605a40c68ecd085a09640db85dd0d461a5c311847d1e3613c427a815105a60aa47e984a686970d2c04440b98552074c0f180b88697))))) (q (q (q (q (ReplayFast.packedGroup 6 0x76c0e490b9005e016c3b2814683b700ec0df8073085a10340e2842d00760a940ed41c1854a00ec0e281bf085a177402e8073144a10bc12c81c10d8e0e6c206801b03b6072485c802f028d076e18a81cb992e05a20e0c03b17d2179c538858b059a0e0430e8488837f00ec0e28565081a01740df8073005a42bc2178079038a006c01d82a5144a1a3436281c1206a081402f90bb0e5614d47ab81cb10ed06fe04281c500ba289401d868d0d8a40d40fe8073037e087410b90b9164a07bc067847f012a030a0dfc2a5007601cc0e2805d0bb2289434686c5206a07f42b28545057610bc3ef81bf057e3d5c12241bf803607bc6548f87034e064422c84f080e700ec2098072831b16346234147826603445f188af118e0c8445b4073838a01cc02e808300760a942ee823704b202240b4814704122f5472481d5138e075c53f82f710e2162c30e86171dfe06342f290d9004206fc19486030fb20cbc6c441bf9d1a2c720c6c15521a9051e152803b02d2325c3ef814682d30c346d04147854a00ec0e285dd0112055412c8b5d201642bc03b826302c2051c36285e5194606320a3c1c504b200ec1528fad028e06fa039c1c500ba020c217803b054a289434681fd0d8a40d4044816902de17a40ed863502aa1514216807303ba11643b884f1062e0abc0d0845f17c6167a0b4c083038a01742ec8a2500761a34362903503fa10bc152815502d21f7c01d81fd144a15140e2842d054a0b7c15f82a91eae03441648d4d1a7a363216fc35704dd05a63588ca3062e0b7a068cd1d1e2a343202ec03b038a0a9402e823704b205a400d80d1085e0d2c609832300f211242478d831b2a443c6c64323885a00ec2068322836b402c5ae81eb17be06d425c432386960c3c0e2805d01a2304c12c823b054a00ec0b08a25085e05a400d83230392075485c802f026603fa191c1c504b20c8c6088eeb0f350d2e216803b081a0d2a1c1c237026a0cd421981e2869707140b4830f085e01741a580791e6a0a9401d825902c2289400d83830392075485c802f026a0cd43c488a0870705a41a5830f085e01e419e81c500ba096431c8169005a071400d80d1085e017403c82a5007609640b08b5d17be179c09a839b01fd0d2e042803b061e10b41c1840d06950e0e15e86c107061c44307866886970a9401d81c500ba08dc12c830f01a20584512842f02d2006c11d834b0392075485c802f02662f8c450434b872e18e41a543978e32325c27c8d8315463a4a1a5c79b033603fa191c03b054a0c8c3148aae86470ee41d881c500360c8c6544169838a017412c830f00760a940b48bd503aa18ac4e3816105ee1c4438c839b0653022401d842d0822068407f4169838a00ec02e8259061e0a940b480d1085a10440b080830112304c512842f0772067c0ca81ab04de349481f878901fe190c31c893d192e36320b4c089054a00ec187805d01a210b4208842f046e05a417681ff992e078e6c690871a9905a60e2803b085a104412c82a502d21c4438c839b037d05a60e2900b054a00ec12c842d02c21044041842f02d20e6c38087d901fe37ac2f284e11b06363427e8d9482d300ec2168411038a09640b440d18bb20176187803b038a0a9421785dd085a15143468a2503fa1aec81a805d040a078c068870303fe0eec15f8737065107fe2b180791ca20aea068c1c5061e1774512803b03fa1a3435d903500ba081421681ff03c6071418785dd144a00ec0fe868d0d7640d402e82050a8a10b421782a500f2034415d86390e32103400d8f57034e0afc65442bb8c920aea0f1c1c5061e1774512803b03fa1a3435d903500ba08142a2842d085e0a940f18703076a103400d8ca901a228c47ab4205803608740e684672171078e01d842d03c607fe20681c500ba006c18785dd085e0214016805f067a07142b1856c83c7071402e801b061e28942ee803b0d1a1aec0fe8545085a0a9453d81d3055207bc00c877103c603f48b241e39eba2b546a3405d80760c3c2ee868d0a8a10b421782a5082203440f1805d0e0618ac1648f6e80bb078c01d85dd0a8a10bc0e2842d0d1a01740ed808903c60a9401d830f0bba1514217842d01a2104434681ff0e323d5c51482050bca2f220ffc5dd0a8a10b431c805d80760a941cd805c83c70c3c0f183b70111078e044803b061e17740e281fd03c6076c53d41e3861e0f6c0e282a5007617742a2842f085a0344208868d0d7607f4512855706963d5c51481e3040a07fc2f28595072d0f6e187803b0bba1a3435d81fd0696071415485dd03c6289481a803b06ae17a42d2820503fe1dc41cbc31706f237ac0414357810601cc3398d248697071401d85dd03fa29ea194c335026a236c12243158fbe103423b872f0f350c3e152803b03820c3630086051b0507b65ae81ec861304946a443078c06448a16fc31d08be0582164c24f047a331215ac40d05690aee39b84b8856b006c654805f05ce1f32157cd931a46354a140c459017109166c68d231a9907b60798be28397360c28a8d8c838f0cbc43b41c1956236220dfc089034206de07f8160831b138453a8d8282d3051c0ab41618b0e347a0abc1c501062fa42f58ea100ea2d7407d81331145051e2ee85e717d209642c586170f4503466c18d8d1b2a39846a6405d86ea0c7402e40b98182123202ec0ad1a3a) (ReplayFast.packedGroup 6 0x58c0c68531156a1efc36686190c1a24bc0f1848513ca279c43b866705f2124c42340bf838a017455c823700760a94217842d02c2103c05f41619b12364c8878d9a8297071402e8ab9046e00ec152842f085a052c19b81e2829701742f385a9038a2ae401d82a5085e10b411b81e3017f3ab42968ada80a710b4217805d017e052c60981c5054a00ec2e580730ab6014c35f86c502c20b2411d8931077e0ef416082ef05ce0bc40d188e51cb606ac244865a83470efc0cf81ab0345058635f8a25182615542ad82591e5e0f4416181cf078200447e982d908fe02540a884f10352030a05fc14b017e058405f814b00a60e547e34217881e284a102c513095107f62c78f56817b055405e41ef801e0a020edc6ef1081074e37887b6839f0b9c5014199942e3bd20c4c631031105a616b829482cf164415840ed8cae3c6205fc14b038a01742ad82a500763cbc55c823700a6304c5128931073605a43828199044216d42c180ed039e2d7407c80fb017e059a0e7c01b039e00bc49041998296071402e8ab900a60a9401d85cb00e63cbc6098a25073608dc0e9844905b21c84076c19901d9074e0e2805d0076156c0a58f2f00a624c48a64169873624c411b8c031dce0efc5ae81691cfe068e0ca81e303da24fa0b4c4f9034603e410e414b885a10bc0e9814b0d7e29c40f7822d02d21c1c6954169925202120a5c2a50076071402e80830ab6074c8a382c9044239f42aa85cb00e6052c35d839b02d219f434c81fd0c46066470e82048333085c16481db210e35fc2818d8a82d3071402e80830ab6074c8a3814b07361aec360822102d216d42c18e7d0aaa172c152803b00e61c6419e84f9019e087470e872105a611c417d82ad0331087610b81da82970a9401d821700ba07142ad8083044205a40e991471cfa15542e580730d161c5c28d84f90a5e1e8c53881db012e052c07d4217954636042218b92840b025c3dd41db8592018c749872d1b022e4c5f88a330fad05a602e81c50ab6020c11081d3228e39f42aa85cb054a00ec039865d02d216a42f386c10d76188c2f48275059e122c0ff4169854a00ec02e81c5010608842ad81d3228e172c0398e7d0cc216dc2c181db0d820b3424581690aaa1974349862303ff18e42388b5d08b507f66a38d491a1a352c18489af00c9076e110801b1952033c042416980ba07142ad81d3228e020c33081690cba0a9401d82c9044239f42aa85cb00e629c438a867b059a14bc311848b03b603b40d38fa92112116a0edc0971521074e152803b03a60b240ed81e39b26421c6a941db85923bb43028d4683a701740e2855b01060884152803b04b23cbc1a2836f223a041c32581cb820e1f244ab41c19a1a421c68e4199a04a188a0b4c23b0eca0b341964111812a3e2a05ccf131c1a087c008405d885a0a9401d830f0b9601cc02e80b90222058637f805282230c3c2e582a5007601cc02e80b90dfe1a7c0e28f350d1a179c2a08111003601e466883ba822300ec18785cb054a01cc02e80b90dfe1a34303869d082207046a68f151b1902e621681610b960a9401d807301720c3c03c805d0d3e074c16481110d3a10340f18135066a076a0b0c42d061e04440f782a50076172c039805d061e1a740e9869f059219f40b081cb022210342ed8970822305a42e582a5007601cc02e830f0d321b4205cc42d02d2172c152803b00e60c3c02e81990172221404440b9807610440b48bd50b960a94039830f138e0bd4174805d0d3e07140e986930f46066434e867d02c204440eb81c90396104443887690c3a02e42088089092e068418381db91861674462419997aa392437d82f703323a820b4c1d302d2076c0fe842d038a0c3c2e582a5007601cc02e869f05921a740f18079003621ac2a0838303d107f621682a50076172c039805d061e1a7c0e982c902d21a7420881fe83b707f421681da83fb0c3c0b481ef910a02120edc5cb054a00ec039805d061e074c0b4869f0d3a19f40b081cb081a325a0b4c1d30b960a9401d807300ba0c3c34f81c50df605a400d85e70a8218e40f541698b960a9401d807300ba0c3c37d8707038a074c34f869d01063cd42f387910a82058431c81eb003e10440b48a2d02662f8c45788a5063622da0b4c1690c06351c78a8d7e83a70a9401d85cb00e6175c02e41cb9b0636546c684ab09fa04943e341bf982601e40df41c18c56325a0dbc1070d4906d637989de82d3360c6ca8a611b19055e7e383a1073e3b6a088c2c902220582039c04d1549017601d81c5054a017403981570d7e304c3468be90bce10bc8a385dd0a82162c30b8a711dfe3bec2248c1103d604d400d8413036d055e0ab807300ba07140b481b5005a01e485781bf877e0f441e041b582d2055c0e2803b00e6006c60985dd1806096477381b482d310b40e2815700e6017401d868d0bb2194436386c5206a08140b482bb00f20f0417882b482d3081400d81d320fa0ad20abc1570076104c039870d054a18ac0e541578112020c0e2805d00761a343628651206a01cc31586c708261c341528157057e3d5c0b4415782aa09bc0d591431a4901ce02e803b038a01cc35f87150e221a345f485e70a460bb48a3858b085a183c30b840d0ada1b443d1879b02ad01ce0e281bf00e6006c02e803b054a28942ee842d085e09640e0802d215e)) (q (ReplayFast.packedGroup 6 0x6362c083fd15da12e20b2cda918aa094c82e87331c321d743988e8b02361f846c0818d194e05942b0801f18aa36a4110802d08123a9c297845d0a26131c3b185cf126506363f08d811b523154129905d0e661d7439a811b031a095c59e418d8e3e31540168ced0b861f2c1318077026e144c82341659e7e2cf2073c0e709b505866da85fb1b65055e7368a4082a7074c19d89ee80e33d6403840b98c0a02e401d85f51b6d051e5288cec817317d4302842f007635746d780b9161d03fe302860101fd04fe19c81e481ff17d46de40eb824e03da05fc9d90dca283a05ccdaf09fe36da039cf151b5d0176296890e80a7041c49f403b80a6025405c86bf017e436c38580bf038a01742aa80530076172c1528073012a02e42ed855b228e3bec0c682c90d7e08b4217808900ea436c11081350e0e284c19f80590c8e222c3ee8864817f0a9401d805d038a156c2e5807300a6025405c8efb031a451c35f85e7045a04fc512842f085a152c27c80bf1dbe247c2248b5d00ea13dc23c8305217a03ac6a340bf8d7e0864793871105a616ac2d482e30112006c65440b9812a014c01d82a5085e02fc16480b9031a0efc55a853501fe051c0a5c15d1475051e09886470bb6222a07fc05d038a156c029803b0b960a94039842f017214d405f818d156a0efc1648095085a02240f187390442436c09f8a250432155478980ff00b20be42db8df520e503fe110879b0b5217a403a8a3b026a191c0b68866817302e42ed80b900a6025403c80bf00ba04fc0e2803b0b960a940398a25085e10b420780ff1dce055c16c8093028d03fe01d82a5038a0174029842f085a025403c855b081e055405f82c9142616dc7898b5d201643642f28fad038206ac0d08abf01a303d408340b980a6025403c805d038a00ec15280bf059204fc217842d0ab62ae405c840f142625cc10f83bd12be1bd40f140bf80ba014c04a813f0076172c1528073144a10bc0e282190aaa156c12c82c3017e03fc068413f84e645ea07fc15f08fe04fa068c55b05a60b644e840bf838a01742ad85550076172c152807304b2014c1618f2f012a2894216821900f2055420780b9142616cc10f80bf0d8e179483940bf8bd613dc139847f0405025602e81c50ab602fc60980d1228e03fc04a83bb05de0b9c43c40958076172c152807301a203fc349805d00a628940e285550d32188c2ad9147059202fc1d1842f085a086403c8ebb012a103c2ed86af0f6903fe02e81c50076172c152807300a6156c0689147017e304c512842f157203fc1dd8edf08923044179900b0a5e152c1cd90d700ee02240b28f0f0f1d03fe02e81c50ab6034401d85cb054a01cc0299147017e304c512842d043201e41dc8ebb02a600d40cf81ab00ee40fc3c480ff1262179420785b281ff014c01a805d038a156c01d85cb054a01cc8a382c90aaa2894217842d0e1e19ec20781c10cba03fc3118095150d034602e8053017e304c0e2803b085a156c0df80d1077a0bbc179821681a300ec2e582a500e601740e2855b017e014c60983a3144a10b410c82591e5e0f441b483630afa0f04169903f002216b408381cb0f6902fe05f85db00ba014c01d85cb054a01cc512842f038a02fc2ad80d1228e1554216814b005a08840b08d2721ae01dc5be86990d26188c78687ba82c30174029803b0b960a940398a25085e07140a5822101a2156c03c852f003602fc34c8693228e1e8c79a82190bce17ac38b86610b5232a41018423200e02c474f8def0d5e24e480b84d5151236020a5c03b0b960a9403980bf01a201740298a25038a156c8a38f35085e10b40a585db0592022469382190aaa058410f82d902a600d403b840f1bea16ca0b0cd271e1a3c8c86b8deb0d5e0d0a0a5c0bf0bb6052a0abc2d9006a37a20a5c05d038a00ec152855b01a2451c16480bf0d261e8c217842d02961c5c044840f0382257c4ac81a1063e22320a5c05d01a2179c0e2803b054a156c8a382c90b5616a44af82911205034605f805d00a600ec152842f038a034403c8163031a14c40a58135066a14ca0a5c2210ab6096434b83451df2447414c40d1817e014c02e81c500760a94217855b01a2052c164816102ae19d47e38e4b0f7e176c7e941a38dea282a0abc0bf0bb6014c05f85eb04e61e4401d82a5011210bc48781a100ea0b2419380f70c0a28ca0a5c0d1017e014c02e857d038a00ec152842f085a156c12c86970296103c756852d121e23fc4b7414b82ae3f1c3df80131e463f4c61a85ad1df206da068c0bf00ba15f401d82a5085e16a406882c91a4e05842ed89770dca257a068c05d017e07142ad8259017102fe0e2805d0aaa014c01d85cb054a01cc512842f085a08642ad8ab91e5e02fc79a814b005a01e4110833d0a5e198432e871522260b4c35d8623012a077c0d1879b0b5217a403a813503da228406841a3a00e07fa0a5c05d017e071401d842d03461c642078a13043e052a0d1c05d00a602fc79a81c5157208dc79785550076172c1528073144a10bc21682190ab6198432e840f03820b4c01a814b0e2a444c35d8623012a077c6f480ff0b6e02242f28dea8297014c01d85cb054a01cc02e8a25017e3cd40e2821905a63cbc217842d0a5e068481f81478f12051a05fc1c500a60174797814b157208dc01d82a5085e10b405f802d00f2) (ReplayFast.packedGroup 6 0x2d6c25885c716e901c603881371de505865d18a5119e1053e6e08d87174a2324679412d9b5a35fc5ce843f037d02ce6e18d8919ea23245d3409580da10b403c8095085e01b204ac0b300da0254096814f171235bc5288cd8829f17dc6e58d2f176904b6059806d012a04b42fb8a631acd051e2fb86031ae904b638d80b380f201b42178095016604b45ce8b85173e11941e78793078a2dd2096c0950166051c04a80b314c604665288cea816736bc5318db680e33eac032406d82c202cc0a7807103c235ec6ad806d1882142c21a841f1d2501b608c86a11ab604746a78aa1158e14ac09683b70e2a078c10c85f70c0635e46b9806d0fda020a0f1cc8d025a14ac3508d5b023a353c563903f22ae2fd42fb86031af235cc78d81988233356c5548eef03c6310408c916300c9078e7778aa903c62fb425985c719b9078e2958eef1ab604746a784350252337412f82991662018c3968dff140a2e34145814921360e6c76088eb09a211d438741e18bfe086c0b080b3029e01c46af8089048a094c031872d15262a5412581e317ce098466a85c31866351c785806d8d4214ac1db8715025a1b0435d831703de25741bb855503c201b2130cbe70966094c031872d1bfa1cd438f80ad021a335458f902e83c714ac12281290292426c7f481e304a602b408f825f0736219444884dd112d092e295824504a6018c39a871f0496098409682ae84c332441298cd5163e3f8a125cb291922083c295812902923fa412581e383c643dc17c8e34849702b4130811f049640f443942b19482334a10dc5ff016601c40b0814f04362e1403c82b11e16094c61c8cd50b8617ec6ac87ed1a8e0f1c21d82b517ce12cc3d78fea856b04ac08991330a0e032439a87330e3e1d745338187026e0a247e280f68563094c61c80ad02320194399875d0a0e045210dc161088602cc10d807180e21c6c0b042af8d420edc38a821984ba1b2c1bc407182c243f41578d011746316409e84431746316410c8070855f43f46e1814f1bee2aa4646845d21a50ab63f68dba854b08845e742738bf62e820a7c0b302c2053c1398d651ab610d47f687b31e86416214cc11d052b353c2fb8d790fda1e52140ca631ac909ce0a7816104e61c6c6d64275979a1fca139c1610e3605840a78cf111de1ccc70c81211d45095e2fd85f11b561fb46d7414f8bfe053a0f6c5fb1ab1053e0598161029e091426d87310f2e2a140f64245970a110c10dca4119a9053e05981611a02298c6aa40b38856053c10d8161016604746c7811d086a339c867414f8856053a10ec23d1a11079e1b480f2829f053c12280b3043605843f681e7086a17dc6608dd5049a44320a7c089016617dc122821b043a058421a808307fa40ec0a78ad919810916059821b0477180c3dc8dce843b02cc2818160843717fc059421984d233c210bcba311f233c2108c1151c061d6a059c1610166298c2158dac83ff37cc67841ef8e321c5417686bb17a107b65ce8443037d07961518ca4800f35fc5f8800719c5078e29586a11e89074e308856a816710ac059816114c6074a0efc54103d5074e2fd8daa83970dcc19241c18be233ca0a7c3fd07e6158475381c1029e40320e2c4ab101102ce0e280b302c210ac04182530fc217c40e541c5816605841299161085607120dfc1bf173907166bf82671675030e2f88ba48167030c0f3842b0796058412980b300f245846bf8d39087606fe5208cea8167094c204856104423f540f3842b003a06fc042802d00be07b405980b5181206bc131916118a633ac7558e051f3506fe12985f11b5e074c82e8c5a818717c40b0825301861fb465681bf00f22e9422181de837f17c43f68c5b010a3d2c399875d0be21fb42838033003a10247aa829d085633346d781af0956046c3e387630b9e1d7a061c42b0186058412981e309b61cb40df8e091bfe01e40e2844308f6009c3bb8f1f07d9078e2f89161085636ba0efca4119e5030e215808502c2030c0ef840900ae401c00e8fd103c607b40f282910a5e035417882f9092907b6204913b0b6e40c42dd85830c6e0be4873866683cb030c02b8409003a078c297900701aa0be41ee885883c70b3c05a853f185a16da061c161010a3f440ef842b08120074016805f0a5e078c3c084970c9e16ac31b91270bd201d422b80c283c7102400e802d00be086c1f085af0a7e00640f7865a83bf17c46568f4b0856074e3998e190e5a316c6c385cd1b5d073e01984090b560fda0e5d1611b5d07168b08b9c837f35fc63f91608353290466c4165985a33320b0c161035205943018dda836f094c1088548835307140db81bf02c205946f08d6d1a022ecc0d48b51179a0f3c22e8c8d0a86093c89841c5885606da0e0c3fd0b02287c1bf41b782c207040b28dc9036e35b46808d2f176506de08e8d97036e020a0a7c6210ac23a9c22a848705820b340a78f6b04dd07060b08165035304746cb87ed035106fe0b08165010a04746cb8d011ada06de3f081a98bee377a0b2c5ff02c305840b28d571a022e7c0df8db50352355c68081b7173d06fe79c8b3c836f1fb46c08ed51a5a33b20b2c42b02c906363f0818c835317c46db41659b5205940d481b71b6d06a66da816103521f8403c8d811d7a2cf20b2c165036f17c46da41659b6e36d40b0816503532e7c67688c91b02))) (q (q (ReplayFast.packedGroup 6 0x1b4369852d00ba3f1c43b405581ca10ac0c880e500aa00e475a823a80ab111c0728191011201540a390b680ab06442238ccb01ca01545b7801f007215841fe83e1053a40342c2847d04ee0af472c83910fe20b1c81183370f72375a02ac1910bee01546604191885a039604380e50bee35e42238605139e043c6bd88571ae503962238087007610bc3dc8f6c810f17fc07280870322053e3018b5281cb17fc0c8810f010e04740c88b390bee2d5442b8b56810f09d40c88447010e17fc0c884471a02039438d8bb281cb064422383cb0bee03948a28d01177e18140cc8bc081cb111c6808bbf023a03940a784471a0218148bf88571781064621785f7088e172c78a8eed047a06420e0ce591d7d06fe78a8b4c83331afc5888a70832333ec01d8cfc82c319440e1414fa0f22eca0a3cccb07fa0a742c2808904ee0e7c80a412d94a61cc208cc14d21f1043e223860500d90416082810d8e923dca072cb9b00762e6206bc6d300d9033e1108f0c812b09744a4407384a639e2038c019009b18740dc4007800e10b40264007800e181400385f5009a00ec6ae842f009a00ec039404d800e1814038804d000e397c30082ac80e3001c302804d1b0a013403c8216809b17f400340318c0617fc6e74007800e01c4018842d007610bc03c804d0bee2f0a026c5f71bb234bc6be403180e210b404a8071000e172c02680cf006200ec06b403180661954294803081af051c03c80e50bee035a072c42f0bee180c6978dd081af180c5dd40cf800e0474038803b00f2035c3dc80ce81af10e42fb811d1aa23a5c2178d90819f10bc5ca4071800e025408680e5158e043c01980d707fe00cc1fa84831d8a195403887f1019e2dba087c11d00f236945598b990a5210e42fb86031b46367435f8f5308121fc42798107026e05440c88e01074e008476340cf8b0a0e9c0678cba821b001c04a80e5023a0a54086821d1dd904362358eed1cea08f408385f71ea6341a072c5ff000d035e2fb86031bce3ad46f240c387660ebc1694031880a1fbc0619040800f001c21780d7000e025401881211b6100c621691230d3e14a41db87150d861c6450b80e5020e03f434f8fdf076e14a401d80791702053400b90f708e209e4067805700621614176837d046e096403187350e621c7c3cb810d1d8612f47c2410d8fe63572072c52901fa041c5c0903f012e12247f340d7800e10bc003842d000e00ec03c80d7173a04646d740d780f211a406b8e751709035e01d846901ae29447888cd481af39d46ae40c3890611f42bf85851d763dec72a40b38b56146a038c52907fe01c45768551019d01c63f686bf006614a41ff8cbb07ea2bb47e784831d75001e00380791b8617c46e280b30fda17ec6df4007800e01c46e0807902c101c60038079018602540038071021a035c08380e50e6a136a06bc0d704a6019439a873101ca1d143cb85f1021e36ba086c0ad023e01c406b82530be2019439887970e8a36bc086810f97fe023c087842b1ab9043e7af846b1c2e36f40518cad018a006c152410d829a04a407b839b1dad035e03c80c30242035c056825300ca1cd407285f104a601943998e190e621d1406b80ad076e14a45ff84b108d2023c26280a30cfa031438c90871aba00741ff8cbb039e1de2072c71f0f4e0bf43f281c081af094c092868900ca1ccc70c85f101ae2ffc2588ee281af094c09280650e6a3aa42f88acb0e66386434480330caa14a40a68fe70fe213cc2418469098a2dfc21084050baa41042a285851da61bec0cc407180f217c40a74007812a14a476686bf000e01c45638dad1db23f0c58880e50fda36ec2158d5b1e5a32ac00d8b2501ae0fbc2f340e59db204dc03c8ba31b0a1f447d08c8d0e7602b40878f430add01c6003809500e203941db89290d42095a072c095000e01c43f682531ea601e405680e5173a2d6c5d0810d037e34d2072c09504a63d4c0728735040d0396003809500e202b4072871f025a10ac12b412d812a3d4c0f140e58fda094c04a8f5301ca043435b8bfa81cb094c031872d1bfa1cd438f87ed012a3d4c7af8dab17f63b6409b80e519dd01c603c8071076e24a4350812c80e3094c7a98079015a043c0388b9d16b63b6409b90550e6a1cb438f8dfd01ca2dd20dfc5471e4101c6056825300e20192087cf53020d01c63968dfd0e6a1c7c1298f5300e235fc5f88ed9026e03946714007812a3d4c35f8529000e1fb408783b7110a24a47e7869b0ada32ec0df8bfd2042356a0dfc253210e07b2087c095000e1fb401984b51ea61afc2948ecd015a28cc127810f158e2ff47888d5b07fe0fd42418aed1d76097c3b28cf11f9e0bfc1d6410f812a001c3f6807904e602b4344824f096a02547a98a33000e1fb403287350e661c7c70c825f021e06fc3fc81e307fe20c40cd888c83c7335458f87e4837f17ec5fd410f88ca3d7c85284c4800f3d4c03c8007174636145fe810f03fd001e7a98253000e0edc494867d03c606fc5f884b1021e0194772873283c70edc494867d04a63d4c03c8b5b0962043c0f08b8516ea01942e187350e663aa470c85d5098a17ec2a2845d1742102481841e188ca39aa0dfc2531ea623244418070800f094c25a8f5300f202b451981bf17262fc403287350e3e001c67182691db906fe05684b51ea628cc129807900e2) (ReplayFast.packedGroup 6 0x3da44d3840b08b6144c064841f0bfa08746708137048d116e28981568817102c22ccd491192335a205c7ed0bf6358a09ec449027a1164212813d1ec6102a22cc39108da0e9a0d4c5070a260dfa09ecf6308923da4212813d1ac2144c65e8419035111262138f68881704f46b6424d91923362120c5fd067101ae29386bf045a01ac27942358e7e3e8210ece4d00c907b68bb80fa828f0edc08980c90a263f6465e87350e621ccc1d684210e3e1d143ae8241036238cc0c18f650469047e0708a9f0531038610e8147088e09340a3844901c2116422d8425043a30ec0f684250036237c2ad82210816284c26c8c1f0c7230ac0f5811f035e390a224c147043a117c224424d828e0874126445f828e087446f8a51084a421c60f4147828e044c0308add0e5a000451c4147828e10a422d414788b6109c22f81470be235920a3cfd90e5a1cc46ff8745028d11b6234811701921d0a22fc42508b708747b4427da17609f41668e8484f309e441f445980d2087404044578756111209ec1131d5604f44278732888b03342898e2e8697147c289838084db205c228881a84ab001c1a2412382463ee210ec21d1e2a3a0c12a8a5100aa109c58b421d80d209b41a58055088a294410e8b1284ab01a41a5805508ae294412a8acd0585095602a825514a210bc15f425594a209b422282550845115e52882b4889700ec06b44358876139220ec5c309810d2e2128265800e020a12ac7db04a60eb210dca6305bd0386070821b0896099412a4347982a0f3a12ac42908ae0954151c8df210d09562f88c62849b17c45288c2881c3099410d844b00fe0384528824d159a27f4583424d94a2320c3a3842904a9038613684450546038412687db05c710a422c40e19612107407042a3886a324a132c425043509562f88b4a843b032c74e421b8896087410d830904ca0a9210ec44b000e09547ec872d1bfe08740708265000e0b0a10ec0e10439095610b874704b5053634487f9008904262348121015a117c12a82a30e6a1cc48b087850e8a116c08480a701960b8c04583b906961a240a69167068d119e0908f110569117e1fe8ffd0159116e1fe90df015911662f88b3088af17c4620444b884e112c74185f1085e0ee2225c427000e112652882a4888f237c776443f885200ea21cc90d05222652052c0c9014910d63a38b2a886717c41cb44238be20ee2018c0310f05072e01881ca83cb00c40f243e980620fa220dc03117f110560188ec2882700c434a441180622c7a207c03115750c460188310881b00c47e843fd8062448a1fcc0310a990fde0188ac887e700c46e043f180622b0a056c03101590fbe0188c5a87db00c452543db80622b121e8c03114b10f1e0188a5a878b00c46dd43b980622d021dbc03119550ec60188d84875b00c467843a7806236d21cfc0311b850e5e0188c58872300c46d64383806236aa1c0c0311b610dfe0188da886df00c46dc4357806231521a5c03116790d160188b28868700c46ad433f8062355219dc0311aad0ce60188d5e865b00c46ac4329806230e2193c03117090c960188a94864700c46ae4321806236da18fc03116850c560188dae861f00c45fd430d80623172184c03118a50c1e0188be6860b00c45ed42ff80622ff217dc03117fd0bb60188bd885d300c45fb42e780623002171c03115dd0b7e0188db285bb00c462b42c9806236fa162c03115810b0e0188b14857f00c467542bb8062338a15ac03119a90abe0188cec855b00c467742a58062308a14cc03119e50a560188d86851700c464f42758062360a139c0311afd09a60188aa684c300c46c4425b80622cea12bc0311689092e0188af8848b00c4648423b8062329a10ec0311615086e0188c16843300c46404217806232920ffc031195907be0188ba483c700c45b0419980622e7208ec0311491043e0188ae8821700c45d1405580fe001a018c10f1ec607fc018844703c600ec2fb810f023a354402a840503320a742c281ef1ace147475580c902161cc45268bef0e8a04dc719808b1002081e85a80fa83ff111c0f1803b006201542fb86031aea001c63981ef128a3742087c44703c600ec08785f70ece07be21781e283db17cc61f41e38bfe015422381e31a02047401881ed173207bc3f685f721f507be2ff844703c607b4301911e83db078c56985ff00aa111c003858d0c0631c43f68f9483c717fc018829900a9059645f80591031039623284a480631ee4223805501ca00ec0b287ed085600c20b2c11d01ca17fc223803b0856363a019cec5003a00cc1ff816507e9073e12d8802821b05747bf916a821711a4064810d0215070e0038f68833301542238084832332a429f80b4829f00147194085800e0212072c42b085a03920a3ce151c650396072811d0bee17fc6d140e58bfe10b407285f71ba90396216810f0bfe3e542ff842d0bee015428b83ff00660fd423c8d07058a1cc43d586031bc603947628d07058a1cc43a28033003a30b488a8018821f0154223800681cb0ffc00e82210ac2346415285bb08ba0b72043c5fd00d901562ff80e5010e047402a810f0856353a087c11d00aa03943dc8d8e81cb111c01d8087023a01542fb842d1aa1015654d803900aa021c0728b310bee2d5475a814e81cb10b4223803b010e44f202ac4470106064402a810e80bb)) (q (ReplayFast.packedGroup 6 0x16f413b90b50d660af407d8a2d01aa3ea40598534829b0534182415788e214bc19082af067608f455e846b047609644bd40e182ae0f2c070415785460ca20a6cabd05d904b6192909d1f2209a2092cf0b0685045605683f9022a02b465a81230a260842091c43307dd0456056824f07f20194399875d022a454c07041158a260452070c42d06510106020831501c2047e2f8839081c30384216833e81c311ac737823d057d01060708041000e047c1dc85f1063d047e08f83f309b611a40908a630e620c843a28e911f72456417d411f823e17c41d68a631fb208f41d387350f4e1c7c521411fa08617c417f40e1800e038418f80cb08d20484084c6911fb10386020842d000e038412a846902420b0c11e8e6a81c3038423385c504d6002411e88ef0e6a1cc438f879704662a1417e87a7067503868218f15060d010e1228abd05690106070804100860e442f8831481df0c140028e0e80873404056800701de0c7c1f9832309b6007c398874508d2298c75e8e9102460c8414a804305f503be0568007196a108c680800700c61cc43a285f10686007c23491611d7a3a4409183a707620bfc021c08b02aa332c4b18206808302b4003884b07fa0104077810903fd010612d821703ca019c10780cb0e6a1cc43b08e8b0e8a010402140ef800e17c408483b681c302b4070824f07fa019c3988797085a1fcc19f40e1815a04940708f11085a0c8a070c0ad01c210b4056824f210e0952070c42d01c103a675e82ba81c3049412780631e221cd439882b50e3e1d142348e0f000a048a067c4091a31002611e84410956331c47780091c5501fe2ad80ce807b00ec1a14023807a10a4011404b9c36214a011c023084a03a2011c0e10046012c18f83f30196008c08f404b809601fc0e140e984020384011827d01de03a459940ef81c2008c79c81be81d33f046b340e38bfa3762011c43f0045020634286890701008e0118425007901be82182fe80d70484234917511cd01a63089128807b012c02a8d98804f092416140238096020411a8027040201bc598827d1aca008c53e806919ba00f447c8d4e8047008c7a98bed1fae1cb46ff806a80df08d4100802701d201bc07184db0e623a2c80785fd1669038e0258f5310ae055c01184db0e621ccc7458e1901c62b445f287f9029a19f45788d0c80df08d410080ef025a01ba077c0e9046a0804013824d04a6136c3998e190e623a2c011804b1ea63a6c0778beb0ff2053433e8af11a2909362fd8b2e81d3020411a806901d209f401e845882af2c9c4648b1281d3080411a827d165603bc6b1406f965e17e459a4027846a01bc01381571ad9009e01380e908a63f843d040279a9e110c01384530f4a1d048294157849a352a074c443056101be11a808104fa01bc832802101d20a046b640e98fda0a1474c80691ac2094c2218a830fb501be0ab806f165e35cc6b58d63004603a466d406f82ae01bc0ab829e80df2cc40378d6c853f03bc142cb2d14c62caa13ec427010101be10a904b00dd08d679c823484f318ec2b44235840243f451e8b18840302040abc07f009502060408157068604b609684da82af3ce4040c04b000e0ee402590fd04a9012e02580e101020fbc0ab8425188503be26d8215040102060778080807b160401e90648103012c034823504f230fc13e87ed010109f660f88f9186d09e613c804b046a17ec6204235846a09e62148f68846b01a40408f690892012c11a82790fda09f4232804b068d09f661288f9189109e66388c2711be2f5c52087350e5a110c38f8dff18d217f47cc8c75000601aa11ac04b0546112402585fb18c508761cb85fb05b9064e2fe8c4482cb17ec58041578096111a09ec95f05122522077c4251ed101ce0b6880d073a219a025c04b085a012c03980ef085203841919083062903be217804a80e710fc025c0690102012c7b480ef01c204f42248335026a03242128072827b012c077806904fa0a7c2248135066a015c43a405182360872025c449009603bc0708f6900d20324028407388e2102c40c4051820e04bc040842508e2102c0b2404b809611247b480ef01c201a4028842502260324238840b10320d94419828304f10146077844900963da421280c901c201a4238840b108a0a2413c404b9ed2109407080ef1ed2112409e80d300d209f40c9811308e2102c02880590096015c75c82351d9e055c27c851f0a2613cc2788dd51ace376436180b704a61adc03980d51ba2151417c8ed282af0384205845b07560a1429380e11bb2379c0ab8d0a846b034c02b805908e201a4077827d018a3da40708e8705f208d427c851f0a2627e46ec84ed0e2d08d609b845b046a0eac2018285934a0a1449544038a4e13a42018da68327064c532809316c9116e48b8287132d102e234846b1acd0e76062817f02710c0e363844f073a13ca0bcc34d09ad04e641388f502f221b208bc6011b9d03be2058303027a11247b1845b084a144c064813908d2045c070847117da32f47ec84190e5a1cc43998dff0e8a1d74051846f022a00046bd903701dd116e2128d6488170c0c22480c90722144c09c82ff028f11a408b8513019232f42cd8fd9028e12bc39981bb0eba386423781871e8e131a181cf69084a01a4205808081df149c35f88cb09e6289c077830313a5102e7b18449027a) (ReplayFast.packedGroup 6 0x1eac39a8ea903760ab42e185d50a26046c04c403380e2010c067842b010a042400382dd085a0f142fe82c90236094c03282c507e2016c2ef8033003a00b41f083ff04ea043c16f86bf145e179c30e90ed1e0601fa04cc469019208148aa859a80e310b421580710bf60e4203fc10d01310176003805c80e3001c21685fb00b9017e18b811480bb0e5c0a3807e80b7008c2158040809b1afc06b4043804602142158041009a3d3c021405780ae20d44c1849f12f1015e02b8833093225f202bc493092220e2026c023008600cc2158041009a10241ff805709d613b435f8023008200ec003825d152e016c059834b0a220c2202dc98112f6124c24888370e5e261a02bc023008200ec2ef80070a5e122c12e8a9700ae17ec042800702120fc416282dd04ea0b7c08d812280af0e5c1d883a703522f82026c0230856010401d825d152e0134011842b000e14bc020803b01ae3ab44b7404d80460214021801d0856010403a803b04ba0f841d08033000e00b40ae84ed0d7e394c7aa804d00be301c06a812f05d6072a026c16f0bd1010e011842b008200cc215801d010a001c016803b00ee09c402183e108120ffc0268f8100b1013657180710911010e042802d00ee09c429f83d7010a00b400e8019008601dc3fa803b006610ac45e800700be01343f0913b1a4a0bc417c8ae31f02015a026c085005a01dc3fa803b000e289469282f105f2015c0268f8080af001c036805d0da6058a021c085005a01dc13887f5007600cc45e801d00b60f84739804304460bbc02b805981fe01b202bc085005a01dc21580071f0200741f080330856013601d81d3010a001c0168ffb0bca14f486d8301067a14d2021ca2505a500ce011842b010a007400382cf00860104019815f009a016c1f0904f1f010136011804d010a10ac020803b0086097454b8057059e007400380590a7e00bc083812f139501660118085008610ac02080b10812015c65d804d006600ec0af8a9705a20b0445e82cd059e41cc131801d000e00b47c080bb01822f7c0d780b500ca1cd4435871f00b20f1205ac08502be03f406840599f1a0ab40db8218809b008c042842b008200cc0af8043059e0b0400e8007009a02c420486690c1e06e40608f80809b00742ae805b07c100ce04280430856015c16782c1003a001c019852f009a196c02c855d125a089a02cc02308560214003852f003a010c020803b0066013402b865b058202c420480b480af016402b80b0809b0b3c060804d090902c616882cf059a0b0445e801d03220f82021c023085601042158085000e02c40af8f810162021445e815f025a0b3c08880cf08560074003802d0176120c876858b0262016c1eb814d02ae03d4083859302120b74021830e82af055c856812e82af0b441668eff06b21d3a0a6c6c5145d04c605b80bb05a20b34160801d07c20774654412d819e0b0400e86690cd6183c2b386bf07c20ffc51740b1816210b406782c1016b035c33540b188560074003852f0162030409640b18856001c29780b1085a007405a83e107fe016432d82cd090a186406b86cc816b10ac04280cf059e007401683d7039a017c0a680b71eaa07f2058c42d010a001c21580b102b2024c85680f5026a133c1a7871302c621dc03640b1885a001c16682c1085602c41dd8311026206fa058c42d000e0b3421580b5020e04bc05883170cee055a058c42d010a00b40838161038600741eb80b082c305841b940b1856e3e1c058805e8387033c215801d07c205341ff805b0b2615040f441bf835a01b20b0c00701ae1ff205ac2d1059a0b042158085117a0074003812f02c2041c1b681bf07ae02d20dfc0cf085600741f0814d07fe016c0ef859282c310b408381578dbe01b20a6c0850436042205ac1d103b202d4654412d816a196a07fc0ff007618042fe83c4823b172c04340278046009c08e83b8804f172c01380868247019c087c43b08f613ec255872d0e661ea483d8e19086a138c2df85c10ae639a4261838d039e3f32013c0230082008c12d810f004e095c77d8088804f00ec1dc86830a22009c035411f8046047601d8040822b04bc83580ad08262282084c07b07050416129839081c3238c48e8177122902ce1a5830c808301040cc83ed023a07bc23481210166078c28980c91fb2298c65e81050b361cb43988733095a12bc3a2875d1c3238cc0c18187098e0014000808d070a05141d4862d0ea61dcc15c8787082a268c105857703ed02ce0cc812108d2001c08780cb0211010e23480c90a260412020c04100860c5408f842d0612044c3e4833e8087010405980430112048c016814701c2136c53187350e620c8414c871f0e8a45b47198263000a3e6a070c0410086048c05985f1028d02ce02181230a2602cc80c82fa8167010c09185f100ff144c80c82fe808710b4044802d01c2046c289811512d6108425584b102ae010c191829905f63f6456e823d22da1cd400282630fc5010e0708043210617cc1964043822a0384289811b12d612ac0448157081e04b40218259003601fc110855b1862274480d8f8f0a6a248c2798f6b02c1010e08a80e10a26046c4b584ab0112055c20784b108421064096847100c21cd420b814d016606fc7c88042837f0aec55e828a816700b48b68f6b04c605748138405053a15d42c2857f0bc6)))) (q (q (q (ReplayFast.packedGroup 6 0x154a026c07d0076340405c8455069210c201ec07d0076340401e82b521b2098c03c805d09b61cd438f87311d163e6c0018087009a14a41204087a03e0cb2026c07d0076340401e82b521b2098c26d87350e3e090c12283251a8602e42aa86230c7a18dc2fe8339009a1c3a038c08700e231ba043c36f084a3d8c6b8407186de01f405d400784ae0014003830c80cb01945898b3104920174596807122c22caa038c427068901761a280651662017459985fd166a1afc29384f3019e01745998065166217f459a80750459019602e843f16650176171834480a3092c028805d0be22c0a02ec43f16022bcc11f8063010e2bd40388afb01162bfc21f8b0115e601942e1810904961cb42fe8b05011a2bf483d805d20762bda046c15d048d022e21f816480cb10fc5808af3049201c457d810100ca021e212824a80e3109c125406583c22bd202eca35146e092c2008af700030004542405188522c02021c6bf21b500be01f80d2805741a418b839900ed00a642189d902ea23ca010c513150a1194066879d0f7a06f423c8f3b00420fd2000c47b0876119427d84ab0f261e6470487a90f5a386478e83e5086a138c25180e5097e0004014802b071a19b431282e520f60f24128853b0c11008e212810f084e02cc2148115089e008c12985fb0be217f405a80d101aa00bc8b080c0805f1fc477986bf045a3e740ca81511e62080a011c425084e02cc214811501ea046c28982530bfa019406a87331c32008c2b984c7018219f4212810f0852045422785fb0be202d40688f9d0d7e0c0c2c1870f0cc243c2011c425084e007623480b2800b01c4042816b010e00ec680801b085605ac0898043007600bc22e808501321cd439887330e3e1d143ae801d0192028c0028023026e05740d48182804700ec1c880851db6098c7cd82be803b00ec0b5811301321ccc70c875d0e621d140178aad008603740428d010036007422e802d00ba424c12980c90a2638cc2cd8051030e01ac045808d026e0e1401180191db61d4c7d287730376268a021c02f00860f0c0b58107010a00ec017845d005a032404c87310e661d143ae8e1901523dcc15082ff05d2094c2898cbd00a2131c0c3841b026e19f41d190af00be3b6a04cc0651fb20412021c08502d600ec0214087822604c404c808700e2028403f806681430324017845d010a1cc439987450eba028c808808b1d5e01b204cc0710082041c21780c9005e117403f80670e6a1cc438f87451ee6028c07782fa810f01c401784cb008101fe129823d0759010e680842b0037006c11e82b480370ca4089801b068a021c191800908ba044403387350e621c7c3a28f072102022c002830700860cfc0e2833b02ba03ec17e80988087006c1a283290226019c39880c7001211743a28f0701524204183800501161ccc3ae87350e3e021c1918043015a01fc04ccd45056901fe17e81ec808704ac15a914f01f1006e1948043048a006c04383230012117408980990b96040c03f80ad049e019c2f987350e620cb438f87450ab6088415a85c5014a08c203fc5cb08ba096415a81030226006c11e85c500ce1cd43988eb10e3e1d140508231041200140d7807e81330494043c00908ba00f4044832900760ad420f811109b61cc43a287350e3e044c0168f07000a023c7c6830704c645b404340438376002422e832902220ad40d882390226010c033803d0e6a1cc4399871f1d161d143ae8f9b04c63b6c09b901d068a00b406481111ee6060418383ab22da112c19c4009805e022405c83230bea0ce405c8009191a0102004c0b90132002419d80ad0a5204440948a2d0736046402040b980120cec05c83391df6044205cc5fd00790266004833b04c6040c15a826b064608b4120400989a60ad408e803d001209ac1914009856a134c01e8343064602e4004833901320cfa094c319056a08f418384110e39026604c8329047a323469880ad01fa04a403385c9060d04c62178040814300f4191834302060a4c2f980a10659040e01e832304d60ad2050c55b07560e9419c914701590266017807182d60222017c085000e00cc038803b1a020ca404c802f060e00ec1a1825300ca1ccc3ae87310e8a1cb46fe808f02760324719833b1ee6404419f83390a463b6435f81370302040c1d180ad0d421c52017c033010a01c401d8d010686094c003832901320194399875d0e621d1439a871f005a00bc19f80a10262098c7c682b48143001c0a78328805f00cc0428071007634041a18253000e0ca404c80650e661d7401680c920220ce40988263010a00ec680834304a6019439887450e6a1c7c192840d056a170c3e582310466091400281af05fa0284150801b005a056c00c802f1a4a42e4358825f02561a841da8376826301dc8b6813714ce0cea011c023028904b601181408247008c0a1411580462e32088c023064d043e0118a468217008c5bb410980462b9207ac02316bd035e0118b6281ab008c5c840d180462e3a067c02315cd03060118b888177008c5db40b580462e2a059c023170d02c60118198814f008c085409980660214038803b1a02001c089832880ff438c0534071808200cc217808500b734040924043848a2af4191404180460102019c0430066151421580cf010a01c4084800705ba046c21683c504a60194399875d0e62) (ReplayFast.packedGroup 6 0xa3c141880f102a414440940359ec600f200ac01d001a113c516844d02ba005401c880103820a72019c46b08d230ea00ac44f002a0074007807b084e034c00f815d22d62b8c75780fb026a0d6446f844d0069005600e807b003e003c069806b084e1094238806f08d6269c03087311d16011401289b51a91003600e800f087e00cc03d8427001a016c00a8425009e107c069847100d611ac037c44d1091013e019804f089e0074019800d00b60574516916b15c60f34757404f803a003c019807b084e003402d801500d6034c0ae844f22d6052c0278ae3031d01ae066801e80cb23a44af81731061016e00e805b089a0a7202dc01d0bca113c5164015803a003c00a8ae31d5e00cc213813511be057407d835900f61134069801f006b032c4184015803a00cc227916a801b00740ae807700263abc0198035006e005400690a11002109c21f8ecf0536003c227844d060617ac2f4916b029609bc6fc8489069e18742c59057152e04f2027c837104205dc4174033803a10fc0078d01003610ac007843f0066001410e4033803a10fc007810d1a02006c027891b00660222027c01d001e057476d810d087e340400d87e115c63abc07d805b009e28b429a871116ca04d202dc35d1d81013e00e800f021a10fc680801b0fc22b8c757815d01f63b6c03f827109ce37e42f2805b0b6616e41ee83df0ac214fc027813e80b710241ea80d3027d015e03e801c807b003c223402780f60072011c07302da04e40bd817d104500760118057003a003c02d8026804700f42128023003a04840078f1101e9008e01e811b1e22008a00ec01d1e2a007402b846b079e1e7477088ef0215007601e8057003a1094059401d80b6030427d84ab00ae007460d405b884a00f202bc427007b0214041402781ae3d8c059401d88d6007200fc01f007a11ac02b401f803e0ee4013811c80af39bc00f823d04a62c62028c11b03c1010e2938042804f003c0288005004e00f62128064804f003c7b18050803f10a42178026801f003c214801e801f003c02b803d00d6045402d8f1080d701ac53b803c80d7007c007802280b7048401e4057884a007a01ec03d084e003c02b80a7007a094c776842b0221015e217803d801e00f411e810a807b003c01e8eed016500f60078425016100ae0558122803f0994007c07d001d005e84684da801f003c0208017085e016a00bc42b0082003e00b800f0072004c03c8efb00fa009c00f8019034209fa00fc1551df601f403c8017004e003c01c801309e61b143638ca3003300ec03f805d00de17f400f4017801e00d401c842f00fa0d24680842b1ce20022007c03d085601f40aa8079004e006401e90af001e00ac00b8ef300fa00ec789804d00ae097c03581ab03420dda035c07d0076007c789810700d60ddc0cd808701960202043c5fd0721020628888610d0601ba035c07d034a067c38687e100d60e0475e826080d7032c40d86ef103d015e02b819f05e60dec1de4057863a0dd4056404d8c661a9a00bc07d007601fc00b8efb00d2408c02681ab034a32cc09f404d80fa00f400781071df6005c00c803b0d4e18fc30786130c1601a481186ad0cfa00ac03c802700fe436413890af009a13e40d381a10196021c035881d1d6a0e0432c8382809b01f403f807902aa013412e83710dfa13cc278827b016e38dc0d6855f11b60b22026c1cb033604fa00bc0170a521afc3874017801e01f403c8027002e007e1c0904305cd005e0078107002e06ac0cf893e802f01f40078107003200ac01d807f002e02b412f813306561bd444540178032003c015807d007601fc00b837903420cbc4d44017a1b20cdc2f2807d001e0064015803d0076097400b85610b6a07541bb81a1038d005e03e80fe801f006401e807d007643641388155215e0a6c7a98ca30126427c0078017012e013400f80fd07fa1e2c02b825d06a615640f582d901fe04841c0405780fa42bc0aa90d904e2006414d8ca30126427c026801f07fa03f46928097002e3d4c03c803d007601fc040837d0d4e408c30786331796015c11483e911fa027c482405780fa00f40aa90af0032328c01d807f0fc22b8c27881a700ad020601d807f1e260bac15582a90682188c23983d307d220a4484849f120901360cf80c31dfe1e2a00fd09f053643640aa90af0032328c0498d251ea601f403c8027007a00ec03f801f0342066c09380f11f5a13c4056825f0d5a1794571831d053a3c4c1ea813e803f0b546518097002e003c04980dd00fe134c3c58eff003e09741a9855903d60b6407f8caf0591007e18c816b111621941c2812d0eaa1e347e5801f0d4e18fc8118633110e223c449809d0dee20440d38890803f222c1be88951e261bb44494019807a055403e803b00fe1b142158efb1f5a06ac0d080190f160c2c33b80ad04be0ff444a88971116020436d839e80331b147d681a10356069c27c807d02aa01e401e842b004e13dc77d803b00fe43641f3804d0032007c1ec825d020e2232026c3e70c361854306842b0c2e00ec03f827104c606bc0dc804d0cfa1ab433b80871d6a120c3318d2521d20aa46f48372810f01ac02ec18504e50136306842b0d8a00ec03f90c905fa01343f080630e6a1c7c11780e9057d013633183370592041c657403d80fa00ec68081550172013401e892f0d8a)) (q (ReplayFast.packedGroup 6 0x1134213802700ae011a024c0b705f20362023c5fd019e01d407082130522083c14689d911e6257c0b888b701a6278400180239bf204d44e4831906d60e1c4db862d054e1dbc3bf917d20d9000e47989d909e6278c38a84dd00e10006227844d084e10a40138057084a082402a80750006008c06380bd013213cc2f380010152011a000c049000217c446f8f09189900066368c4f18ca297452f8000809331042f88c428047008c2128057004e10a4226844f00aa082438b804900a2016c62084db0be20254398405b884a015c0138429089a082402a8427089e008c38b804900a2019402d8c1c80cb237c8438c6280b717c438b85450ba216cc2f28c43210e3192028c05100b631c403d85d10bca3c2404c8c4a80b717ec46785f30bca31da028c0510bf6237c7928c4080a3307461f404980aa113c03a844d004e015c0178029808a00a4412817710990116062802902fe05cc47b40238006009c2148427089a113c02a807504121ab4022805100b6008c06280490e4e3d0c0328fbf1bad019606881b513b1016e02284270852015c21288df18c6421c620405194aa000a027c3ab017e1b8c4f14045841210a4213844d089e015403a804500061ab40118027018a01247f08726808b009c02b85fd0bf617c463a80e904a63c22011c02300520dc414780648007109402b80270852109c226844f00aa01d404680c900060bdc17a8719004600a407e828f00ca01442fd825d043e013c02285cf0d1d01466bd80511bad000e0468209089e11342138429004e015c001871901b6031c04c8047808e1c9c7a188ef1f7e33ea023c0491c22016a001c02700aa07e4061858f018206ec226844f019202342128429084e098c10480dd1af62b7c6eb8ae11f7e046c39a87311eba39d438f8e8b0c5e11840238d09000608f420e82308193032456d40dd804e07e4061826304120374872825300c61cd4398871f1d16011c70880031f3633a206ec5f1084e109407190831af9036e04682090152009a046c02700aa07e402b844f085211341048263011a037450686f911be036c2fd89750be2097407280c300c61cd4398871f1d16011c70880031f3603a438c80c701323082074cc7b21ca3142072c2f7043e1c6463a40db8412036a06ec057004e10a4226820900aa098c227808d11be1bc406b80db98f21c6478480c70132313206bc02700ae10942e785fb0be2018c7928731187e02566218e8b21ca384461b408d91be0a4c3fb876a80ab113c22684270852009c212805513b2265404689df0de6025438c89e10506257c06a85cf13b6076412e40d59af6375c04dc4b71cdd02562268055132a0254141895e812b01542268425004e10a4213844f13b202344ef89950de602544ee80d513b616740fd82b3136e097c18c837105b622dc0dd809b1c8e210a06ac5a704f102562f081f50b2e0a0c4af82b3136e3ddc3f487d30c4e15ec4ed853703b215c2046c995018e27742f0828312be02344f080bd13c61b8c04a862713b607642d780da812b1f54402838b0ce2097c1ad89c8811b031c141895f13ba09740dd81d503b226dc4ed86310b9e059a02ac44f089a109c214802700ae0a2402a899d051e2524046825d051e252410481bb03aa07644c8899b05ae18c42c88539012a062415385f10ede1f4c7848578812b0c6418d8333132626843198354811b0a3c4a4899d0bd2266437c899f0b2e02540dd81d503b226442d982db074a01ea02ac44d089e0a244cc86f9084e10a40138057084a07ec063899f00aa0a3c0468e47107a05fc622908718cd02361478949037607540ec89911336167448c82db13420c6435640558512113401380c7133e07ec22789990df2109c02b87190e2e0a3c4a482b3132201540b7899b0b3a023444d80d386e204d2046c33105b612840dd8e471079015633a8027089a023404184ed0d9e439402a81d703923332068c6f90345031e2d580c6819f10e414382891229032637c86ef13c1031e0fd82f70185006e043801a8113003c01fc03f0111030e01f822a818300fc1124055807e08a200fc055003d00b6016801e803300640204009810e002205ec6fb185d02ee03e80ea8173095400d40b580fa0c2a040c08101ed02ce007808116b102c60028396804f009c00f40a99e7a136a025c03b00fd002619d80870086002419f833909b611740254043810e0d0a00ec0430039029e3df801c814b02f400e40a184de007204ed16b0039026614e801c812f2a3c00e408da01a0072045cd250039021e680801c810b428400e40839002007203bc077003900de01b801c805b00b400e408182ba007203ec149003901d603a801c80f731cc2f88c7080f326344c786eb131501ce20d837f09660ba2037c0ed1ee22842035c06b143a1b7450c406b8dae1ba450d40618d0e1a0c554405b819a3132027cc751ba63a546bb403986a2079a01ac1b302d1005600a801d006a01ec00f4035801e00e401a804f084a30ea027c039001e42a45ac8f511d2100e60078039002a04bc013801f0236144c007803f019a034c1364039802a00e2022c28f05221ca40334039803a01ec00790a9025e032401a801f01a6205c228881b008a11c440c849b103a00e420085b11a92203c79f828d1e6500e601c8d62808b032440b801f07f6101c01c8f5b1b1900e600f8caf042a) (ReplayFast.packedGroup 6 0x9c00f803b0bfa02c200dc0210036015c020401b8036002401f80290852000c227844d018d00a62ed825c8037009c0224009805200241778049003e065400d80c1006e07e403b401b809200240ca801f00520bbc00d80c3008600dc03b401b80360174001805f009200240cf81ab00a61b7c08380b5099a05e405d40538092002402f819f03561b4c009805280371b4c024800f00ae017402d802900be16c42d58d1908ba006c024805d00ae179c72f405f8da60124007805700ba016c004819f0356065400f802905de270c5358ee707fa030406183950dbe158403b863904be3f4a02ec0210092015c08f40498da6002475283bf00520bbc72e80af01820f0402488b50106382c10485fd0bea3cbc001805d0bda16ac2d6806a80bb3c246d140098042000408f8001001203fa00dc021001e1b4c03040098da60004004805d075600a402f82f70c6a16c42d5801b003e018c75380c103f217a472f406380520bdc36982c680c3004c03985fd072235041d3401b8bfa0e5a004c0210036003c004405f838e0004369805880bb0004369805900421b4c01481c70c6a0bdc000808701fe17f430085ab07220f6c1fb81211fb21ccc70c805d0dde19fc34089eb13d214e42a787cf058e1c8c23189e480bb0084000839113de3ba428c83a7001e0e5a02cc0210a6a003c296404985960af4061403185960af4060402980421b4c02f8029001e015c2968031038d004e03e800f024e004a018c0210052015c020803b001e00c402c4013816a004a018c0210052067c0ca80570da6007c0078041007600240c68031046e0174024835f069a097400c80f30ac22d72024c0210052015c020803b001e1b4c756852d07fa01844694031804200a40cf8057008200ec00786d31d5a14b402480ad07fa00c44484049804200a40cf819500ae010401d800f0da63ab4296801f00be000c00c8987131202d436a80790027390436486cd01e6004c05340298052017c0e380210da6113c29a40298052026c03a4029811a012403a80630da6303404180b900921b4c03183bf0052303403b80130d7a017c12c8f2b071e0d84038806e811b012403a80630da61af4752805f181a020c1f58451012a0234143893480c710fc014c021005202cc00180af00ea17f40318d8f21ca045a031c3e3018900a603a8063019200a2031c00300ea109405b80630e621e5c05f8a85188102fe27f84ab0d062a2a05bc457015d02ce0108075084a17f42fa80bf1ba902be0138075800a17f42fa80b100760fba024c049004e02cc0284049809201d402f8e1f00d501d601086d309d6113c29840498da63974178805f0196012437786f310c5017e369805f00ea0654067407580be01d4057818b00fa0672057c0af00a202bc02f80b3804204dc00283090166237c3a8405f815e0154010805f000602bc08e839122c20e9a028c055007e014412980b080bf02dc0578021001e27fc36980411e26003436386c500be302205bc021015e1b4c05b800f0a6a13ca05bc021015e010401080af0da6034429680b681a302bc01d800300a200fc32782f3033e03441fe8107075e025c06980a081a302bc01d8059004200ec0018051007e067c17986d300b6193c0c680d10b5200642f68c1901a740fc04540d18006014401f819f05e61b4c02d888d04ba0b1c68c4051803e0142067c2f31cb902be05780570da60004054cc130151032622b8026818b00846c7885518c502be214844d089e000c06280c7000210a4001844f00ae10943698c0d05e627fc72e90f309e601dc80585450bfa17d405f80ae818f008402b85fd0bea31dc6ea851912dd03162148003089e009c12e80c7041e0312063c9070dde242a062c5fd0bea330205fcc771bbe23c46bc40b9804e18042fa84371c26367a027c057084a1b4c01e804e816f076c0a940af80423c946b340a985e60f0204dc0210029026651f8010812b0c4c466408d8a22008428f850518bd01fe212803d188501ee010860b0c2a1a9a038c02101fa388a032c0210081016e010800880ab008408f4051804200141ab91610611013e0c98c408043109c010803f009d008602b842b085e0082027c42f004e021c21580b880932184374885e808f1ff4606839300ed01162fa800507dd010e0fc80c2805317f4635402580ae0d1a011c0031dd90086007811d0085000e03f802700fe109420f87f30f3a06f402b88df051a3c5a000c44f089a109c02b8001019e01d4010800300462454479828d12be034c35a88b7139203dc06f402385220a3c48188e301a61ad443d80f701be244a010c91d05222762001c05708521134013802111be113c0648001019e01d42138425004a084c148820f12be27840018023116e12ec61d8c630b9e3c92011c02311e5009622684270852015c212892501ae318c04d8c4080430004227844d084e10a40138057084a011c01080cf004a01d406480e10052084c148820d041e0a344ec88f312be27840b880d5116e1c646fc813506d601244e48319136e275c14b83870c5a0a9c32680af1c0d0086000844f089a109c02b80210e2a0096067807501c20a4414689d911e6257c0b880d3116d00862148427089a113c023804f0002009c6eb8021019e3efc6d280750e6200940228e888043011c22684270852009c2128d7b0042375a023c001089e))) (q (q (ReplayFast.packedGroup 5 0x402b8c40800300840038001088a3592003c425000b0084008800f000a0c2446f812100ce1cc43a2800d000e002c6948b58801700840058010801b0084008800f001604ba003c0210022003c002800716b2002e0068040800f000400180210022003c009800511be00b4184812100ce1cb46fe80a50e6a3ac403b826305260b841e383d1000e134c04784b10efa39ec048838700561d4c3ab82b9100e07cc0f883890016010435f880a80270224008c021023e000c03640018022000400240118022015c0088021023e000c007806c80230084000801106ae0c2402a88df11ce1cb46fe80a50e66386439887450e6a1c7c0908397078e01940068c0916b20a9413184690962023c26f82431f1a131483180a3015600d2008c0210612237c8b0400187460002004c0330049000e01080090da6000c35684290042000c00486d300aa1ab2001c00300ae003c08e80210006015c00a800f001219f41c883a7024241847ec400380ea000400a86d30012004c1b4836306ce0d4400d80570032007c008863b089e000c07b84f3099a00dc31a8f2b008d00467e98011116a01da00fc0210036015c004836706c6005400986d30cea382c04c40198042006c02b800906ce0d8c00a86d30026397406782ef0006004431d86a70cea006200dc075004200241b386d3002a01a40d581a520e20104811804b027d0056010843f08520102009c01b087e005400d80130052002412e800300020da401b88970c661b7444940158042004c00f86d300120054833401f803610fc01080290026015c00d801f00121b4c05e802f1c1600c47e38039089e06b201cc02106ba0214097402f8036004c004802900ae007c01c836906ce41fc017804f00060334408403990ea0dc400180388053006c21f825d0052000c21f801a805300a40008012807300e41488946807323ec1448900805300840098057005242a201bc0210da6015c00486a70cea02a400c40298da6004c02b800906a203f401480cf01ed00a6004801306a203f4040907f0033113c26640138042006c00f80090da6022401d807b00a209740018019024e02d404b801300fa1a9c026863d0c7e00a401b83b300720ebc0508093011500de001803712da26344bf86f7093e38a40d3883a806f000c01b86e112fa027c4a940378006253404f89608053225c01b889303561b8444540198042006c01d801f0112000c028825d00121b4c0838029007e419c0418018807f1b4c02c801b020e00ec001825d001200dc1b4803f13161b944b2403f84ba000c37186f912d900de44b86e3112100a600486d3032a065c0c585a1111622443738896803f) (ReplayFast.packedGroup 3 0x4a008c00100120054010800b09b61cc43cb8011000e2a1400c4015803600240058007000229dc00a401b81ce0002004c9b5000f002400340118be20002003c01b00220004073801f004217c4003401b8002099c0128023001e252c00d40258002252c0058267007a0092002c07f0009009e0138004803b00740024021a1ca0012003c021000e359a014c007187900960108c5e8047001c0108d608007000c0038d52803f00840038d62803700840038c3a8033001c6214015800e30fa009c007186d004601080071a91003629380048013001c002802100ae3d8c0044001802a0002005c057000900060118005000e)) (q (ReplayFast.packedGroup 2 0xa002c0090002001400880070016136c129872d210e38240099077003a00a2002c0050022001c0008253136a421c006800b0025003600389b50002136c3968e0920ee002c0144005801a005404e80110002136c3968253001e001c4da9087000a2d6421e8012802b11e4004800f0022000401e8005002e) (ReplayFast.packedGroup 0 0x270002136c39887970fe6004400280071d7a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27891 : (runProg 6 (evenMask 217) (s27891,get4 s27891 0) p27891).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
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
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h10 h24 h36 h38 h44 h56 h70 h72 h74 h85 h102 h108
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u10 (R u6 (R u1 Z40 1) 6) 10)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s27891 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3881,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z979 91),(R Z5760 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1850,Z7376,Z1850,Z1850⟩,(R u56 (R u24 Z2877 24) 56)⟩,⟨⟨(R (R u72 (R Z400 u70 70) 72) u88 88),Z5083,(R (R u72 (R Z400 u70 70) 72) u88 88),(R (R u72 (R Z400 u70 70) 72) u88 88)⟩,⟨(R u24 Z1203 24),Z6498,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2211,(R Z7493 u85 85),Z2211,Z2211⟩,Z3170⟩,⟨⟨(R u6 Z673 6),Z5316,(R u6 Z673 6),(R u6 Z673 6)⟩,⟨Z1461,Z6790,Z1461,Z1461⟩,⟨Z2439,(R Z7624 u85 85),Z2439,Z2439⟩,Z3296⟩,⟨⟨(R Z798 u8 8),Z5481,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1554 27),Z7127,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2626,Z7771,Z2626,Z2626⟩,Z3596⟩⟩,⟨⟨⟨Z88,Z4922,Z88,Z88⟩,⟨Z1031,Z5793,Z1031,Z1031⟩,⟨(R u37 Z1885 37),(R Z7414 u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u10 (R Z480 u2 2) 10),Z5115,(R u10 (R Z480 u2 2) 10),(R u10 (R Z480 u2 2) 10)⟩,⟨Z1307,Z6560,Z1307,Z1307⟩,⟨(R u44 Z2242 44),Z7533,(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3200⟩,⟨⟨(R u10 (R u6 Z689 6) 10),(R Z5377 u36 36),(R u10 (R u6 Z689 6) 10),(R u10 (R u6 Z689 6) 10)⟩,⟨Z1504,Z6833,Z1504,Z1504⟩,⟨Z2455,Z7702,Z2455,Z2455⟩,Z3339⟩,⟨⟨(R u72 Z818 72),(R Z5549 u36 36),(R u72 Z818 72),(R u72 Z818 72)⟩,⟨(R u91 Z1598 91),Z7148,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2662,Z7793,Z2662,Z2662⟩,Z3644⟩⟩,⟨⟨⟨Z149,(R Z4981 u36 36),Z149,Z149⟩,⟨(R u6 Z1101 6),Z6018,(R u6 Z1101 6),(R u6 Z1101 6)⟩,⟨(R u37 Z1972 37),Z7450,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u91 Z558 91),(R Z5150 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1381 91),Z6613,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2351 u38 38),Z7564,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3246⟩,⟨⟨Z748,Z5415,Z748,Z748⟩,⟨Z1520,Z6860,Z1520,Z1520⟩,⟨(R u121 Z2529 121),Z7730,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3390⟩,⟨⟨Z901,(R Z5615 u36 36),Z901,Z901⟩,⟨(R Z1657 u88 88),Z7171,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u37 Z2708 37),Z7815,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3729⟩⟩,⟨⟨⟨(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38),Z5040,(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38),(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38)⟩,⟨(R (R Z1147 u70 70) u88 88),(R Z6350 u85 85),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2122,Z7475,Z2122,Z2122⟩,Z3096⟩,⟨⟨Z628,Z5192,Z628,Z628⟩,⟨(R u27 Z1402 27),Z6707,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2401,(R Z7596 u85 85),Z2401,Z2401⟩,Z3271⟩,⟨⟨Z770,Z5455,Z770,Z770⟩,⟨Z1538,Z7074,Z1538,Z1538⟩,⟨Z2583,Z7754,Z2583,Z2583⟩,Z3495⟩,⟨⟨Z927,(R Z5715 u36 36),Z927,Z927⟩,⟨(R Z1762 u97 97),Z7345,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u56 Z2813 56),Z7847,(R u56 Z2813 56),(R u56 Z2813 56)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4131,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z989,(R Z5768 u36 36),Z989,Z989⟩,⟨Z1860,Z7386,Z1860,Z1860⟩,(R u57 Z2929 57)⟩,⟨⟨(R (R u72 (R Z405 u70 70) 72) u88 88),Z5090,(R (R u72 (R Z405 u70 70) 72) u88 88),(R (R u72 (R Z405 u70 70) 72) u88 88)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z6504,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R Z2220 u108 108),Z7514,(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3178⟩,⟨⟨(R u10 Z677 10),Z5324,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1477,Z6796,Z1477,Z1477⟩,⟨Z2443,(R Z7631 u85 85),Z2443,Z2443⟩,Z3303⟩,⟨⟨Z804,Z5492,Z804,Z804⟩,⟨(R u27 Z1566 27),Z7132,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2639,Z7775,Z2639,Z2639⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4937,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1038 u88 88),Z5820,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u102 (R u101 Z1934 101) 102),(R Z7420 u85 85),(R u102 (R u101 Z1934 101) 102),(R u102 (R u101 Z1934 101) 102)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u10 (R Z485 u2 2) 10),Z5124,(R u10 (R Z485 u2 2) 10),(R u10 (R Z485 u2 2) 10)⟩,⟨Z1344,Z6578,Z1344,Z1344⟩,⟨(R u44 (R Z2249 u36 36) 44),Z7542,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,Z3206⟩,⟨⟨Z701,Z5382,Z701,Z701⟩,⟨Z1508,Z6840,Z1508,Z1508⟩,⟨Z2471,Z7708,Z2471,Z2471⟩,Z3353⟩,⟨⟨Z822,Z5569,Z822,Z822⟩,⟨(R u24 Z1623 24),Z7158,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨Z2681,Z7803,Z2681,Z2681⟩,Z3663⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),(R Z5012 u36 36),(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨(R u6 Z1105 6),Z6137,(R u6 Z1105 6),(R u6 Z1105 6)⟩,⟨(R u56 Z2019 56),Z7455,(R u56 Z2019 56),(R u56 Z2019 56)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R Z5156 u36 36),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u91 Z1385 91),Z6619,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u102 Z2366 102),(R Z7582 u85 85),(R u102 Z2366 102),(R u102 Z2366 102)⟩,Z3258⟩,⟨⟨Z752,(R Z5421 u36 36),Z752,Z752⟩,⟨Z1526,Z6870,Z1526,Z1526⟩,⟨Z2554,Z7735,Z2554,Z2554⟩,Z3420⟩,⟨⟨Z910,(R Z5653 u36 36),Z910,Z910⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7296,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u37 Z2720 37),Z7834,(R u37 Z2720 37),(R u37 Z2720 37)⟩,Z3750⟩⟩,⟨⟨⟨Z300,Z5064,Z300,Z300⟩,⟨(R u24 Z1151 24),Z6390,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u44 (R u10 Z2130 10) 44),Z7479,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,(R Z3102 u108 108)⟩,⟨⟨(R Z642 u5 5),(R Z5212 u36 36),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1422 91),Z6740,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2415,(R Z7604 u85 85),Z2415,Z2415⟩,(R u56 Z3275 56)⟩,⟨⟨Z776,Z5461,Z776,Z776⟩,⟨Z1542,Z7086,Z1542,Z1542⟩,⟨Z2588,Z7758,Z2588,Z2588⟩,Z3524⟩,⟨⟨Z932,Z5732,Z932,Z932⟩,⟨(R Z1788 u36 36),Z7356,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R (R Z2855 u103 103) u117 117) u120 120),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4906,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1002 24),(R Z5774 u36 36),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1867,Z7395,Z1867,Z1867⟩,(R u121 Z2933 121)⟩,⟨⟨(R u1 Z417 1),Z5095,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z6535,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u44 Z2226 44),Z7523,(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3184⟩,⟨⟨Z681,Z5345,Z681,Z681⟩,⟨(R Z1495 u85 85),(R Z6807 u85 85),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u44 Z2447 44),Z7691,(R u44 Z2447 44),(R u44 Z2447 44)⟩,(R Z3312 u120 120)⟩,⟨⟨(R u72 Z808 72),(R Z5511 u36 36),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u91 Z1584 91),Z7136,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u56 Z2648 56),Z7785,(R u56 Z2648 56),(R u56 Z2648 56)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4956 u36 36),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1065 u5 5),Z5854,(R Z1065 u5 5),(R Z1065 u5 5)⟩,⟨(R u102 (R Z1957 u70 70) 102),Z7440,(R u102 (R Z1957 u70 70) 102),(R u102 (R Z1957 u70 70) 102)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u91 Z541 91),Z5131,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1354 u74 74),Z6590,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u37 Z2285 37),Z7552,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3210⟩,⟨⟨(R Z721 u70 70),Z5394,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1512,Z6845,Z1512,Z1512⟩,⟨Z2485,Z7718,Z2485,Z2485⟩,Z3375⟩,⟨⟨(R u1 Z836 1),(R Z5588 u36 36),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1642,Z7162,Z1642,Z1642⟩,⟨Z2693,Z7807,Z2693,Z2693⟩,Z3689⟩⟩,⟨⟨⟨(R u72 Z178 72),(R Z5020 u36 36),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u24 Z1110 24),Z6294,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u72 Z2055 72),Z7460,(R u72 Z2055 72),(R u72 Z2055 72)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z608,Z5175,Z608,Z608⟩,⟨(R u91 Z1392 91),Z6666,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2378 u109 109),(R Z7587 u85 85),(R Z2378 u109 109),(R Z2378 u109 109)⟩,Z3263⟩,⟨⟨Z757,Z5436,Z757,Z757⟩,⟨Z1530,Z6875,Z1530,Z1530⟩,⟨Z2563,Z7739,Z2563,Z2563⟩,Z3447⟩,⟨⟨Z916,(R Z5671 u36 36),Z916,Z916⟩,⟨(R (R (R Z1735 u2 2) u36 36) u38 38),Z7301,(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R (R Z1735 u2 2) u36 36) u38 38)⟩,⟨(R u56 Z2766 56),Z7838,(R u56 Z2766 56),(R u56 Z2766 56)⟩,Z3780⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z5072,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1193,(R Z6410 u85 85),Z1193,Z1193⟩,⟨(R (R Z2165 u74 74) u108 108),Z7483,(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,(R u57 Z3118 57)⟩,⟨⟨Z650,Z5221,Z650,Z650⟩,⟨(R u91 Z1426 91),Z6773,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2430 u103 103) u109 109),(R Z7609 u85 85),(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,(R u56 Z3279 56)⟩,⟨⟨Z781,(R Z5467 u36 36),Z781,Z781⟩,⟨Z1546,Z7092,Z1546,Z1546⟩,⟨Z2592,Z7762,Z2592,Z2592⟩,Z3564⟩,⟨⟨(R u27 Z938 27),Z5737,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1811,Z7362,Z1811,Z1811⟩,(R u56 (R u24 Z2863 24) 56),Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z4912,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1019,(R Z5786 u36 36),Z1019,Z1019⟩,⟨(R u37 Z1879 37),Z7405,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z455 u74 74),Z5104,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6553,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2233 44),Z7528,(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3195⟩,⟨⟨(R u6 Z685 6),(R Z5373 u36 36),(R u6 Z685 6),(R u6 Z685 6)⟩,⟨Z1500,(R Z6815 u85 85),Z1500,Z1500⟩,⟨Z2451,Z7696,Z2451,Z2451⟩,(R Z3316 u120 120)⟩,⟨⟨Z813,(R Z5544 u36 36),Z813,Z813⟩,⟨(R u91 Z1591 91),Z7142,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u56 Z2654 56),Z7789,(R u56 Z2654 56),(R u56 Z2654 56)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4963,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1096 24),Z5994,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u37 Z1962 37),Z7445,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u91 Z550 91),Z5141,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1377 27),Z6609,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2342,Z7557,Z2342,Z2342⟩,Z3236⟩,⟨⟨Z726,Z5402,Z726,Z726⟩,⟨Z1516,Z6853,Z1516,Z1516⟩,⟨(R u57 Z2490 57),Z7724,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3382⟩,⟨⟨(R Z878 u85 85),Z5601,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1651,Z7167,Z1651,Z1651⟩,⟨(R Z2698 u120 120),Z7811,(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3696⟩⟩,⟨⟨⟨(R u72 Z185 72),Z5029,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1139,Z6317,Z1139,Z1139⟩,⟨(R u121 Z2106 121),Z7465,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u44 Z3069 44)⟩,⟨⟨(R Z616 u108 108),Z5180,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1397 27),Z6698,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2390,(R Z7592 u85 85),Z2390,Z2390⟩,Z3267⟩,⟨⟨Z761,(R Z5444 u36 36),Z761,Z761⟩,⟨Z1534,Z7053,Z1534,Z1534⟩,⟨Z2577,Z7744,Z2577,Z2577⟩,Z3469⟩,⟨⟨Z922,(R Z5710 u36 36),Z922,Z922⟩,⟨(R u102 Z1751 102),Z7312,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u102 Z2798 102),Z7842,(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3823⟩⟩,⟨⟨⟨(R u72 Z384 72),Z5077,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z6438 u85 85),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2170,Z7487,Z2170,Z2170⟩,(R u121 Z3144 121)⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R Z5276 u36 36),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u91 Z1430 91),Z6785,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2435,(R Z7619 u85 85),Z2435,Z2435⟩,(R u56 Z3284 56)⟩,⟨⟨Z789,Z5473,Z789,Z789⟩,⟨Z1550,(R Z7104 u85 85),Z1550,Z1550⟩,⟨Z2615,Z7766,Z2615,Z2615⟩,Z3572⟩,⟨⟨(R u91 Z967 91),(R Z5753 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1817 u97 97) u103 103),Z7372,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u56 Z2870 56),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3883,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z980 91),(R Z5761 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1851,Z7383,Z1851,Z1851⟩,(R u56 (R u24 Z2878 24) 56)⟩,⟨⟨(R (R u72 (R Z402 u70 70) 72) u88 88),Z5085,(R (R u72 (R Z402 u70 70) 72) u88 88),(R (R u72 (R Z402 u70 70) 72) u88 88)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z6501,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2214,(R Z7495 u85 85),Z2214,Z2214⟩,Z3172⟩,⟨⟨Z674,(R Z5317 u36 36),Z674,Z674⟩,⟨Z1469,Z6791,Z1469,Z1469⟩,⟨(R u44 Z2440 44),(R Z7627 u85 85),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3297⟩,⟨⟨(R Z799 u8 8),Z5485,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1558 27),Z7128,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2627,Z7772,Z2627,Z2627⟩,Z3598⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4926,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1035,Z5797,Z1035,Z1035⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z7415 u85 85),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u10 (R Z481 u2 2) 10),Z5116,(R u10 (R Z481 u2 2) 10),(R u10 (R Z481 u2 2) 10)⟩,⟨(R u10 Z1324 10),Z6562,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z7536,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,Z3202⟩,⟨⟨(R u10 Z690 10),(R Z5379 u36 36),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1505,Z6836,Z1505,Z1505⟩,⟨Z2464,Z7704,Z2464,Z2464⟩,Z3341⟩,⟨⟨Z819,(R Z5550 u36 36),Z819,Z819⟩,⟨Z1606,Z7149,Z1606,Z1606⟩,⟨(R u56 Z2665 56),Z7794,(R u56 Z2665 56),(R u56 Z2665 56)⟩,Z3645⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),(R Z5002 u36 36),(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨Z1102,Z6022,Z1102,Z1102⟩,⟨(R u37 Z1973 37),Z7451,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2982 121)⟩,⟨⟨Z560,(R Z5151 u36 36),Z560,Z560⟩,⟨(R u91 Z1382 91),Z6615,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2353 u38 38),(R Z7578 u85 85),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3247⟩,⟨⟨Z749,Z5416,Z749,Z749⟩,⟨Z1521,Z6861,Z1521,Z1521⟩,⟨(R (R Z2537 u97 97) u117 117),Z7731,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3413⟩,⟨⟨(R Z904 u2 2),(R Z5616 u36 36),(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R Z1658 u88 88),Z7172,(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨(R u37 Z2710 37),Z7816,(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3742⟩⟩,⟨⟨⟨(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38),Z5054,(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38),(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38)⟩,⟨Z1148,Z6366,Z1148,Z1148⟩,⟨(R u10 Z2124 10),Z7476,(R u10 Z2124 10),(R u10 Z2124 10)⟩,(R Z3099 u108 108)⟩,⟨⟨Z634,(R Z5198 u36 36),Z634,Z634⟩,⟨(R u27 Z1403 27),Z6710,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2403,(R Z7597 u85 85),Z2403,Z2403⟩,(R u56 Z3272 56)⟩,⟨⟨Z771,Z5456,Z771,Z771⟩,⟨Z1539,Z7076,Z1539,Z1539⟩,⟨Z2585,Z7755,Z2585,Z2585⟩,Z3498⟩,⟨⟨Z929,(R Z5716 u36 36),Z929,Z929⟩,⟨Z1765,Z7347,Z1765,Z1765⟩,⟨Z2832,Z7849,Z2832,Z2832⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4187,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R u24 Z990 24),(R Z5771 u36 36),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1863,Z7387,Z1863,Z1863⟩,(R u121 Z2930 121)⟩,⟨⟨Z406,Z5091,Z406,Z406⟩,⟨(R u24 Z1212 24),Z6526,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z2221 u108 108),Z7516,(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3180⟩,⟨⟨(R u10 Z678 10),Z5325,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1483,Z6798,Z1483,Z1483⟩,⟨Z2444,(R Z7632 u85 85),Z2444,Z2444⟩,Z3306⟩,⟨⟨(R u72 Z805 72),Z5493,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R u27 Z1571 27),Z7133,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2644,Z7782,Z2644,Z2644⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4941,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1040 u88 88),Z5850,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u102 (R u101 Z1936 101) 102),Z7434,(R u102 (R u101 Z1936 101) 102),(R u102 (R u101 Z1936 101) 102)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u27 Z518 27),Z5125,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1346,Z6582,Z1346,Z1346⟩,⟨(R u37 Z2278 37),Z7543,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3207⟩,⟨⟨Z707,Z5383,Z707,Z707⟩,⟨Z1509,Z6842,Z1509,Z1509⟩,⟨Z2477,Z7709,Z2477,Z2477⟩,Z3359⟩,⟨⟨(R u72 Z823 72),Z5570,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u24 Z1626 24),Z7159,(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨Z2682,Z7804,Z2682,Z2682⟩,Z3666⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z5013 u36 36),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u24 Z1106 24),Z6139,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z7457,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z5158,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u91 Z1387 91),Z6622,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u102 Z2373 102),(R Z7583 u85 85),(R u102 Z2373 102),(R u102 Z2373 102)⟩,Z3259⟩,⟨⟨Z753,Z5431,Z753,Z753⟩,⟨Z1527,Z6871,Z1527,Z1527⟩,⟨Z2557,Z7736,Z2557,Z2557⟩,Z3441⟩,⟨⟨Z911,Z5656,Z911,Z911⟩,⟨Z1712,Z7297,Z1712,Z1712⟩,⟨Z2753,Z7835,Z2753,Z2753⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z5065,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u24 Z1152 24),Z6394,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u44 (R u10 Z2132 10) 44),Z7480,(R u44 (R u10 Z2132 10) 44),(R u44 (R u10 Z2132 10) 44)⟩,(R Z3103 u108 108)⟩,⟨⟨(R Z643 u5 5),Z5214,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1423 91),Z6745,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2418,(R Z7606 u85 85),Z2418,Z2418⟩,Z3276⟩,⟨⟨Z777,Z5462,Z777,Z777⟩,⟨Z1543,Z7087,Z1543,Z1543⟩,⟨Z2589,Z7759,Z2589,Z2589⟩,Z3546⟩,⟨⟨Z933,Z5733,Z933,Z933⟩,⟨(R Z1789 u36 36),Z7358,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R (R (R Z2856 u103 103) u117 117) u120 120),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4907,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1006 24),(R Z5776 u36 36),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1869 u108 108),Z7396,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u65 Z443 65),Z5099,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z6538,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u44 Z2227 44),Z7525,(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3186⟩,⟨⟨(R u10 (R u6 Z682 6) 10),(R Z5353 u36 36),(R u10 (R u6 Z682 6) 10),(R u10 (R u6 Z682 6) 10)⟩,⟨Z1496,(R Z6808 u85 85),Z1496,Z1496⟩,⟨(R u44 Z2448 44),Z7692,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3313⟩,⟨⟨Z809,(R Z5522 u36 36),Z809,Z809⟩,⟨(R u91 Z1585 91),Z7137,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2649,Z7786,Z2649,Z2649⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4957,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1066 u5 5),Z5872,(R Z1066 u5 5),(R Z1066 u5 5)⟩,⟨(R u37 Z1959 37),Z7441,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u91 Z544 91),Z5135,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1355,Z6592,Z1355,Z1355⟩,⟨(R u37 Z2291 37),Z7553,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3211⟩,⟨⟨(R (R Z722 u70 70) u74 74),Z5397,(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,⟨Z1513,Z6846,Z1513,Z1513⟩,⟨(R Z2486 u108 108),Z7719,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3376⟩,⟨⟨(R u1 Z842 1),Z5591,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1644,Z7164,Z1644,Z1644⟩,⟨(R Z2694 u120 120),Z7808,(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3690⟩⟩,⟨⟨⟨(R u72 Z180 72),Z5021,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u24 (R u6 Z1111 6) 24),(R Z6298 u85 85),(R u24 (R u6 Z1111 6) 24),(R u24 (R u6 Z1111 6) 24)⟩,⟨Z2086,Z7462,Z2086,Z2086⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z5176,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u91 Z1393 91),Z6670,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2382,(R Z7588 u85 85),Z2382,Z2382⟩,Z3264⟩,⟨⟨Z758,Z5440,Z758,Z758⟩,⟨Z1531,Z6878,Z1531,Z1531⟩,⟨Z2570,Z7740,Z2570,Z2570⟩,Z3463⟩,⟨⟨Z918,Z5673,Z918,Z918⟩,⟨(R (R Z1737 u2 2) u38 38),Z7303,(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,⟨Z2771,Z7839,Z2771,Z2771⟩,Z3784⟩⟩,⟨⟨⟨(R u72 Z332 72),Z5073,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1194,(R Z6418 u85 85),Z1194,Z1194⟩,⟨(R (R Z2166 u74 74) u108 108),Z7484,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u57 Z3123 57)⟩,⟨⟨(R Z665 u69 69),(R Z5258 u36 36),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1427 91),(R Z6780 u85 85),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2432 u103 103) u109 109),(R Z7610 u85 85),(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,(R u56 Z3281 56)⟩,⟨⟨Z783,(R Z5470 u36 36),Z783,Z783⟩,⟨Z1547,(R Z7097 u85 85),Z1547,Z1547⟩,⟨Z2593,Z7763,Z2593,Z2593⟩,Z3566⟩,⟨⟨(R u27 Z944 27),Z5750,(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R (R Z1812 u97 97) u103 103),Z7364,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u56 (R u24 Z2866 24) 56),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4914,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1025,(R Z5787 u36 36),Z1025,Z1025⟩,⟨(R u37 Z1880 37),Z7407,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u10 Z471 10),(R Z5105 u36 36),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6554,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2235 44),Z7529,(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3197⟩,⟨⟨(R u6 Z686 6),(R Z5374 u36 36),(R u6 Z686 6),(R u6 Z686 6)⟩,⟨Z1501,Z6829,Z1501,Z1501⟩,⟨(R u44 Z2452 44),Z7697,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3317⟩,⟨⟨(R u72 Z814 72),(R Z5545 u36 36),(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R u91 Z1592 91),Z7143,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2656,Z7790,Z2656,Z2656⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4965,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1097 24),Z6006,(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨(R u37 Z1969 37),Z7447,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u91 Z554 91),Z5145,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1378 91),Z6610,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2345,Z7561,Z2345,Z2345⟩,Z3239⟩,⟨⟨Z728,Z5403,Z728,Z728⟩,⟨Z1517,Z6857,Z1517,Z1517⟩,⟨(R u57 Z2499 57),Z7726,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3384⟩,⟨⟨Z883,Z5606,Z883,Z883⟩,⟨(R Z1653 u88 88),Z7168,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2699 u120 120),Z7812,(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3697⟩⟩,⟨⟨⟨(R u72 Z186 72),Z5033,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R (R (R Z1142 u70 70) u85 85) u88 88),Z6319,(R (R (R Z1142 u70 70) u85 85) u88 88),(R (R (R Z1142 u70 70) u85 85) u88 88)⟩,⟨(R (R Z2112 u97 97) u109 109),Z7466,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,Z3074⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z5184,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u27 Z1398 27),Z6702,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2391,(R Z7593 u85 85),Z2391,Z2391⟩,Z3268⟩,⟨⟨Z764,Z5447,Z764,Z764⟩,⟨Z1535,Z7060,Z1535,Z1535⟩,⟨Z2580,Z7745,Z2580,Z2580⟩,Z3470⟩,⟨⟨Z924,(R Z5711 u36 36),Z924,Z924⟩,⟨Z1752,(R Z7324 u85 85),Z1752,Z1752⟩,⟨(R u102 Z2799 102),Z7843,(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3824⟩⟩,⟨⟨⟨(R u72 Z386 72),(R Z5078 u36 36),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z6442 u85 85),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u44 Z2175 44),Z7488,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R (R Z3155 u109 109) u117 117)⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z5313,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1446,Z6787,Z1446,Z1446⟩,⟨(R u44 Z2436 44),(R Z7620 u85 85),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3291⟩,⟨⟨Z790,Z5474,Z790,Z790⟩,⟨Z1551,Z7118,Z1551,Z1551⟩,⟨Z2616,Z7767,Z2616,Z2616⟩,Z3575⟩,⟨⟨(R u91 Z971 91),(R Z5754 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1845,Z7373,Z1845,Z1845⟩,(R u56 (R u24 Z2872 24) 56),Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3884,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z982 91),(R Z5765 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1854,Z7384,Z1854,Z1854⟩,(R u56 (R u24 Z2879 24) 56)⟩,⟨⟨(R (R u72 (R Z403 u70 70) 72) u88 88),Z5088,(R (R u72 (R Z403 u70 70) 72) u88 88),(R (R u72 (R Z403 u70 70) 72) u88 88)⟩,⟨(R u24 Z1206 24),Z6502,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2217 u108 108),(R Z7498 u85 85),(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3173⟩,⟨⟨Z675,Z5318,Z675,Z675⟩,⟨Z1470,Z6792,Z1470,Z1470⟩,⟨(R u44 Z2441 44),(R Z7629 u85 85),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3300⟩,⟨⟨(R Z801 u8 8),Z5487,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1559 27),Z7129,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2630,Z7773,Z2630,Z2630⟩,Z3603⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4927 u36 36),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1036 u88 88),Z5799,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u102 (R u101 Z1932 101) 102),(R Z7417 u85 85),(R u102 (R u101 Z1932 101) 102),(R u102 (R u101 Z1932 101) 102)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u10 (R Z483 u2 2) 10),(R Z5117 u36 36),(R u10 (R Z483 u2 2) 10),(R u10 (R Z483 u2 2) 10)⟩,⟨(R u10 Z1327 10),Z6570,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z7540,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,Z3204⟩,⟨⟨(R u6 Z691 6),(R Z5380 u36 36),(R u6 Z691 6),(R u6 Z691 6)⟩,⟨Z1506,Z6838,Z1506,Z1506⟩,⟨Z2465,Z7706,Z2465,Z2465⟩,Z3351⟩,⟨⟨(R u72 Z820 72),Z5552,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u24 Z1620 24),Z7150,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨Z2675,Z7795,Z2675,Z2675⟩,Z3651⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z5003,(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨(R u6 Z1103 6),Z6026,(R u6 Z1103 6),(R u6 Z1103 6)⟩,⟨(R u37 Z1974 37),Z7452,(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2998⟩,⟨⟨Z565,(R Z5154 u36 36),Z565,Z565⟩,⟨(R u91 Z1383 91),Z6617,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2354 u38 38),(R Z7579 u85 85),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3251⟩,⟨⟨Z750,Z5417,Z750,Z750⟩,⟨Z1524,Z6862,Z1524,Z1524⟩,⟨Z2541,Z7732,Z2541,Z2541⟩,Z3415⟩,⟨⟨(R Z906 u2 2),Z5633,(R Z906 u2 2),(R Z906 u2 2)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7293,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u37 Z2716 37),Z7817,(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3746⟩⟩,⟨⟨⟨(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),Z5058,(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38)⟩,⟨(R u24 Z1149 24),Z6378,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u44 Z2128 44),Z7477,(R u44 Z2128 44),(R u44 Z2128 44)⟩,Z3100⟩,⟨⟨(R Z639 u5 5),Z5209,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1404 27),Z6733,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2404,(R Z7599 u85 85),Z2404,Z2404⟩,(R u56 Z3273 56)⟩,⟨⟨Z773,Z5457,Z773,Z773⟩,⟨Z1540,Z7079,Z1540,Z1540⟩,⟨Z2586,Z7756,Z2586,Z2586⟩,Z3517⟩,⟨⟨Z930,Z5718,Z930,Z930⟩,⟨(R Z1786 u36 36),Z7353,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2850,Z7850,Z2850,Z2850⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4904,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z995 24),(R Z5772 u36 36),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1865 u108 108),Z7389,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R Z5092 u36 36),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z6533,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2222,Z7519,Z2222,Z2222⟩,Z3181⟩,⟨⟨(R u6 Z679 6),(R Z5330 u36 36),(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1489,Z6800,Z1489,Z1489⟩,⟨Z2445,Z7688,Z2445,Z2445⟩,Z3309⟩,⟨⟨Z806,Z5507,Z806,Z806⟩,⟨(R u27 Z1572 27),Z7134,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2646,Z7783,Z2646,Z2646⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4945,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1041 u88 88),Z5851,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u102 (R u101 Z1937 101) 102),Z7436,(R u102 (R u101 Z1937 101) 102),(R u102 (R u101 Z1937 101) 102)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u27 Z524 27),Z5127,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1348,Z6586,Z1348,Z1348⟩,⟨(R u37 Z2281 37),Z7544,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3208⟩,⟨⟨Z713,Z5387,Z713,Z713⟩,⟨Z1510,Z6843,Z1510,Z1510⟩,⟨(R Z2482 u108 108),Z7710,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3372⟩,⟨⟨Z826,Z5571,Z826,Z826⟩,⟨Z1629,Z7160,Z1629,Z1629⟩,⟨Z2683,Z7805,Z2683,Z2683⟩,Z3668⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z5014 u36 36),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u24 (R u6 Z1107 6) 24),Z6158,(R u24 (R u6 Z1107 6) 24),(R u24 (R u6 Z1107 6) 24)⟩,⟨(R u102 (R u72 Z2050 72) 102),Z7458,(R u102 (R u72 Z2050 72) 102),(R u102 (R u72 Z2050 72) 102)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u44 Z583 44),Z5165,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1388 91),Z6654,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2374,(R Z7585 u85 85),Z2374,Z2374⟩,Z3260⟩,⟨⟨Z754,Z5432,Z754,Z754⟩,⟨Z1528,Z6872,Z1528,Z1528⟩,⟨Z2560,Z7737,Z2560,Z2560⟩,Z3443⟩,⟨⟨Z913,Z5661,Z913,Z913⟩,⟨(R (R Z1733 u36 36) u38 38),Z7298,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u56 Z2755 56),Z7836,(R u56 Z2755 56),(R u56 Z2755 56)⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),Z5066,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u24 Z1158 24),Z6398,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u10 Z2135 10),Z7481,(R u10 Z2135 10),(R u10 Z2135 10)⟩,(R u57 Z3106 57)⟩,⟨⟨(R Z644 u5 5),Z5215,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1424 91),Z6764,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2427,(R Z7607 u85 85),Z2427,Z2427⟩,Z3277⟩,⟨⟨Z778,Z5463,Z778,Z778⟩,⟨Z1544,Z7089,Z1544,Z1544⟩,⟨Z2590,Z7760,Z2590,Z2590⟩,Z3550⟩,⟨⟨Z934,Z5735,Z934,Z934⟩,⟨Z1791,Z7359,Z1791,Z1791⟩,(R (R Z2857 u103 103) u120 120),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4910,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1008 24),(R Z5778 u36 36),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1870 u108 108),(R Z7398 u85 85),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u65 Z447 65),Z5100,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6540,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2229 44),Z7526,(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3187⟩,⟨⟨(R u10 Z683 10),(R Z5363 u36 36),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R Z1498 u85 85),(R Z6810 u85 85),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2449,Z7693,Z2449,Z2449⟩,(R Z3314 u120 120)⟩,⟨⟨(R u72 Z811 72),(R Z5532 u36 36),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u91 Z1586 91),Z7139,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2651,Z7787,Z2651,Z2651⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4958,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1067 u5 5),Z5969,(R Z1067 u5 5),(R Z1067 u5 5)⟩,⟨(R u37 Z1960 37),Z7443,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u91 Z546 91),Z5136,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1356 u74 74),Z6598,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2329,Z7554,Z2329,Z2329⟩,Z3233⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z5400,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨Z1514,Z6847,Z1514,Z1514⟩,⟨(R Z2487 u108 108),Z7720,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3378⟩,⟨⟨(R u65 Z859 65),Z5596,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1645,Z7165,Z1645,Z1645⟩,⟨(R Z2695 u120 120),Z7809,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3691⟩⟩,⟨⟨⟨Z181,Z5022,Z181,Z181⟩,⟨(R u6 Z1112 6),Z6308,(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨(R u121 Z2093 121),Z7463,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z5177,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1394,Z6674,Z1394,Z1394⟩,⟨Z2388,(R Z7589 u85 85),Z2388,Z2388⟩,Z3265⟩,⟨⟨Z759,Z5441,Z759,Z759⟩,⟨Z1532,Z6881,Z1532,Z1532⟩,⟨Z2571,Z7742,Z2571,Z2571⟩,Z3465⟩,⟨⟨Z920,Z5691,Z920,Z920⟩,⟨(R u102 Z1749 102),Z7304,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R Z2778 u38 38),Z7840,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3789⟩⟩,⟨⟨⟨(R u72 Z334 72),Z5074,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z6426 u85 85),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R (R Z2167 u74 74) u108 108),Z7485,(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,(R u121 Z3132 121)⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z5261,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u91 Z1428 91),Z6783,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2433 u103 103),(R Z7611 u85 85),(R Z2433 u103 103),(R Z2433 u103 103)⟩,(R u56 Z3282 56)⟩,⟨⟨Z784,(R Z5471 u36 36),Z784,Z784⟩,⟨Z1548,(R Z7099 u85 85),Z1548,Z1548⟩,⟨Z2594,Z7764,Z2594,Z2594⟩,Z3568⟩,⟨⟨(R u27 Z954 27),Z5751,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1813 u97 97) u103 103),Z7367,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u56 (R u24 Z2868 24) 56),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4918,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1029,(R Z5788 u36 36),Z1029,Z1029⟩,⟨(R u37 Z1882 37),(R Z7412 u85 85),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u10 Z475 10),Z5112,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6555,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2236 44),Z7530,(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3198⟩,⟨⟨Z687,(R Z5375 u36 36),Z687,Z687⟩,⟨Z1502,Z6830,Z1502,Z1502⟩,⟨(R u44 Z2453 44),Z7699,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3322⟩,⟨⟨Z816,(R Z5546 u36 36),Z816,Z816⟩,⟨(R u91 Z1596 91),Z7146,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u56 Z2658 56),Z7791,(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4969 u36 36),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 (R u6 Z1098 6) 24),Z6014,(R u24 (R u6 Z1098 6) 24),(R u24 (R u6 Z1098 6) 24)⟩,⟨(R u37 Z1970 37),Z7448,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u91 Z555 91),Z5146,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1379 91),Z6611,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2348,Z7562,Z2348,Z2348⟩,Z3240⟩,⟨⟨Z733,Z5405,Z733,Z733⟩,⟨Z1518,Z6858,Z1518,Z1518⟩,⟨(R u121 Z2516 121),Z7727,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3385⟩,⟨⟨Z892,(R Z5608 u36 36),Z892,Z892⟩,⟨(R Z1654 u88 88),Z7169,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u37 Z2703 37),Z7813,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3726⟩⟩,⟨⟨⟨Z187,Z5037,Z187,Z187⟩,⟨(R (R (R Z1144 u70 70) u85 85) u88 88),Z6341,(R (R (R Z1144 u70 70) u85 85) u88 88),(R (R (R Z1144 u70 70) u85 85) u88 88)⟩,⟨Z2117,Z7467,Z2117,Z2117⟩,Z3089⟩,⟨⟨Z618,Z5190,Z618,Z618⟩,⟨(R u27 Z1400 27),Z6704,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2392,(R Z7594 u85 85),Z2392,Z2392⟩,(R u56 Z3269 56)⟩,⟨⟨Z765,Z5452,Z765,Z765⟩,⟨Z1536,Z7062,Z1536,Z1536⟩,⟨Z2581,Z7746,Z2581,Z2581⟩,Z3472⟩,⟨⟨Z925,(R Z5712 u36 36),Z925,Z925⟩,⟨(R u102 Z1755 102),(R Z7326 u85 85),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R (R Z2801 u117 117) u120 120),Z7845,(R (R Z2801 u117 117) u120 120),(R (R Z2801 u117 117) u120 120)⟩,Z3830⟩⟩,⟨⟨⟨(R u72 Z388 72),Z5081,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R Z1199 u88 88),(R Z6446 u85 85),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2207,(R Z7491 u85 85),Z2207,Z2207⟩,Z3158⟩,⟨⟨Z671,Z5314,Z671,Z671⟩,⟨Z1447,Z6788,Z1447,Z1447⟩,⟨Z2437,(R Z7621 u85 85),Z2437,Z2437⟩,Z3293⟩,⟨⟨Z793,Z5478,Z793,Z793⟩,⟨Z1552,Z7120,Z1552,Z1552⟩,⟨Z2621,Z7768,Z2621,Z2621⟩,Z3579⟩,⟨⟨(R u91 Z973 91),(R Z5758 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1847,Z7374,Z1847,Z1847⟩,(R u56 (R u24 Z2874 24) 56),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3886,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z985,(R Z5767 u36 36),Z985,Z985⟩,⟨Z1856,Z7385,Z1856,Z1856⟩,(R u57 Z2915 57)⟩,⟨⟨(R (R u72 Z404 72) u88 88),Z5089,(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z6503,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R Z2219 u108 108),Z7512,(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3174⟩,⟨⟨(R u10 (R u6 Z676 6) 10),Z5320,(R u10 (R u6 Z676 6) 10),(R u10 (R u6 Z676 6) 10)⟩,⟨Z1476,(R Z6793 u85 85),Z1476,Z1476⟩,⟨(R u44 Z2442 44),(R Z7630 u85 85),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3302⟩,⟨⟨(R Z803 u8 8),Z5491,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1565 27),Z7131,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2632,Z7774,Z2632,Z2632⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4930,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1037 u88 88),Z5801,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u102 (R u101 Z1933 101) 102),(R Z7419 u85 85),(R u102 (R u101 Z1933 101) 102),(R u102 (R u101 Z1933 101) 102)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u10 (R Z484 u2 2) 10),Z5120,(R u10 (R Z484 u2 2) 10),(R u10 (R Z484 u2 2) 10)⟩,⟨Z1329,Z6572,Z1329,Z1329⟩,⟨(R u44 Z2246 44),Z7541,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3205⟩,⟨⟨Z700,(R Z5381 u36 36),Z700,Z700⟩,⟨Z1507,Z6839,Z1507,Z1507⟩,⟨Z2469,Z7707,Z2469,Z2469⟩,Z3352⟩,⟨⟨(R u72 Z821 72),Z5557,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u24 Z1621 24),Z7151,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2677,Z7796,Z2677,Z2677⟩,Z3661⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z5005,(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨Z1104,Z6130,Z1104,Z1104⟩,⟨Z2011,Z7453,Z2011,Z2011⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u10 Z576 10),(R Z5155 u36 36),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u91 Z1384 91),Z6618,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2355 u38 38),(R Z7580 u85 85),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3257⟩,⟨⟨Z751,Z5420,Z751,Z751⟩,⟨Z1525,Z6869,Z1525,Z1525⟩,⟨Z2553,Z7733,Z2553,Z2553⟩,Z3417⟩,⟨⟨(R Z908 u2 2),Z5636,(R Z908 u2 2),(R Z908 u2 2)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z7294 u85 85),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u37 Z2719 37),Z7833,(R u37 Z2719 37),(R u37 Z2719 37)⟩,Z3749⟩⟩,⟨⟨⟨(R (R u6 (R (R Z272 u2 2) u5 5) 6) u38 38),Z5062,(R (R u6 (R (R Z272 u2 2) u5 5) 6) u38 38),(R (R u6 (R (R Z272 u2 2) u5 5) 6) u38 38)⟩,⟨(R u24 Z1150 24),Z6386,(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨(R u44 Z2129 44),Z7478,(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R Z3101 u108 108)⟩,⟨⟨(R Z640 u5 5),Z5211,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1421 91),Z6738,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2414,(R Z7602 u85 85),Z2414,Z2414⟩,Z3274⟩,⟨⟨Z775,Z5459,Z775,Z775⟩,⟨Z1541,Z7085,Z1541,Z1541⟩,⟨Z2587,Z7757,Z2587,Z2587⟩,Z3519⟩,⟨⟨Z931,Z5725,Z931,Z931⟩,⟨(R Z1787 u36 36),Z7354,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R (R Z2853 u103 103) u117 117) u120 120),Z7852,(R (R (R Z2853 u103 103) u117 117) u120 120),(R (R (R Z2853 u103 103) u117 117) u120 120)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4905,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1001 24),(R Z5773 u36 36),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1866 u108 108),Z7394,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z5093,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z6534,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u44 Z2224 44),Z7522,(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3182⟩,⟨⟨(R u6 Z680 6),(R Z5342 u36 36),(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R Z1494 u85 85),Z6803,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u44 Z2446 44),Z7689,(R u44 Z2446 44),(R u44 Z2446 44)⟩,(R Z3311 u120 120)⟩,⟨⟨Z807,Z5508,Z807,Z807⟩,⟨(R u91 Z1580 91),Z7135,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2647,Z7784,Z2647,Z2647⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4955,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1063 u5 5),Z5852,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨(R u102 (R u101 Z1939 101) 102),Z7438,(R u102 (R u101 Z1939 101) 102),(R u102 (R u101 Z1939 101) 102)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u27 Z531 27),(R Z5128 u36 36),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1351,Z6588,Z1351,Z1351⟩,⟨(R u37 Z2284 37),Z7545,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3209⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z5390,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨Z1511,Z6844,Z1511,Z1511⟩,⟨(R Z2483 u108 108),Z7711,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3373⟩,⟨⟨Z830,Z5587,Z830,Z830⟩,⟨Z1635,Z7161,Z1635,Z1635⟩,⟨Z2688,Z7806,Z2688,Z2688⟩,Z3670⟩⟩,⟨⟨⟨Z175,(R Z5018 u36 36),Z175,Z175⟩,⟨(R u24 (R u6 Z1109 6) 24),Z6262,(R u24 (R u6 Z1109 6) 24),(R u24 (R u6 Z1109 6) 24)⟩,⟨(R u102 (R u72 Z2052 72) 102),Z7459,(R u102 (R u72 Z2052 72) 102),(R u102 (R u72 Z2052 72) 102)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z596,Z5171,Z596,Z596⟩,⟨(R u91 Z1390 91),Z6658,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u102 Z2375 102),(R Z7586 u85 85),(R u102 Z2375 102),(R u102 Z2375 102)⟩,Z3262⟩,⟨⟨Z755,(R Z5433 u36 36),Z755,Z755⟩,⟨Z1529,Z6873,Z1529,Z1529⟩,⟨Z2562,Z7738,Z2562,Z2562⟩,Z3446⟩,⟨⟨Z914,(R Z5670 u36 36),Z914,Z914⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),Z7299,(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R (R Z1734 u2 2) u36 36) u38 38)⟩,⟨(R u56 Z2764 56),Z7837,(R u56 Z2764 56),(R u56 Z2764 56)⟩,Z3775⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),Z5070,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1164,(R Z6406 u85 85),Z1164,Z1164⟩,⟨(R Z2164 u108 108),Z7482,(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u57 Z3112 57)⟩,⟨⟨Z647,Z5220,Z647,Z647⟩,⟨(R u91 Z1425 91),Z6771,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R Z2429 u103 103) u109 109),(R Z7608 u85 85),(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,(R u56 Z3278 56)⟩,⟨⟨Z780,(R Z5466 u36 36),Z780,Z780⟩,⟨Z1545,Z7091,Z1545,Z1545⟩,⟨Z2591,Z7761,Z2591,Z2591⟩,Z3563⟩,⟨⟨Z935,Z5736,Z935,Z935⟩,⟨Z1799,Z7360,Z1799,Z1799⟩,(R (R Z2858 u103 103) u117 117),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4911 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1018,(R Z5780 u36 36),Z1018,Z1018⟩,⟨(R u37 Z1878 37),Z7403,(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z450 65),Z5101,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6546,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2230 44),Z7527,(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3193⟩,⟨⟨(R u10 Z684 10),Z5364,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R Z1499 u85 85),(R Z6812 u85 85),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2450,Z7694,Z2450,Z2450⟩,(R Z3315 u120 120)⟩,⟨⟨(R u72 Z812 72),Z5533,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u91 Z1590 91),Z7140,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u56 Z2652 56),Z7788,(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4959,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1095,Z5971,Z1095,Z1095⟩,⟨(R u37 Z1961 37),Z7444,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u91 Z548 91),(R Z5138 u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1357 u74 74),Z6606,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2341,Z7556,Z2341,Z2341⟩,Z3234⟩,⟨⟨Z724,Z5401,Z724,Z724⟩,⟨Z1515,Z6850,Z1515,Z1515⟩,⟨Z2488,Z7722,Z2488,Z2488⟩,Z3380⟩,⟨⟨(R u65 Z866 65),(R Z5598 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1648,Z7166,Z1648,Z1648⟩,⟨(R Z2696 u120 120),Z7810,(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3692⟩⟩,⟨⟨⟨(R u72 Z184 72),Z5026,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u6 Z1114 6),Z6310,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R u121 Z2100 121),Z7464,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3052⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z5178,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u27 Z1395 27),Z6690,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2389,(R Z7591 u85 85),Z2389,Z2389⟩,(R u56 Z3266 56)⟩,⟨⟨Z760,Z5443,Z760,Z760⟩,⟨Z1533,Z6882,Z1533,Z1533⟩,⟨Z2574,Z7743,Z2574,Z2574⟩,Z3467⟩,⟨⟨Z921,(R Z5709 u36 36),Z921,Z921⟩,⟨(R u102 Z1750 102),Z7305,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u102 Z2796 102),Z7841,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3816⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u103 103),Z5075,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z6434 u85 85),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R (R Z2169 u74 74) u108 108),Z7486,(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,(R u121 Z3138 121)⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R Z5270 u36 36),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u91 Z1429 91),Z6784,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2434 u103 103) u109 109),(R Z7618 u85 85),(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,Z3283⟩,⟨⟨Z787,(R Z5472 u36 36),Z787,Z787⟩,⟨Z1549,(R Z7101 u85 85),Z1549,Z1549⟩,⟨Z2607,Z7765,Z2607,Z2607⟩,Z3570⟩,⟨⟨Z959,Z5752,Z959,Z959⟩,⟨(R (R Z1814 u97 97) u103 103),Z7371,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u56 (R u24 Z2869 24) 56),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4919,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1030,Z5789,Z1030,Z1030⟩,⟨(R u37 Z1883 37),(R Z7413 u85 85),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u10 Z478 10),Z5113,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6558,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2239 44),Z7531,(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3199⟩,⟨⟨(R u10 (R u6 Z688 6) 10),(R Z5376 u36 36),(R u10 (R u6 Z688 6) 10),(R u10 (R u6 Z688 6) 10)⟩,⟨Z1503,Z6831,Z1503,Z1503⟩,⟨(R u44 Z2454 44),Z7701,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3326⟩,⟨⟨(R u72 Z817 72),(R Z5548 u36 36),(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R u91 Z1597 91),Z7147,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u56 Z2660 56),Z7792,(R u56 Z2660 56),(R u56 Z2660 56)⟩,Z3642⟩⟩,⟨⟨⟨Z141,Z4970,Z141,Z141⟩,⟨(R u24 Z1099 24),Z6016,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u37 Z1971 37),Z7449,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u91 Z557 91),(R Z5148 u36 36),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1380 91),Z6612,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2350 u38 38),Z7563,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3245⟩,⟨⟨Z739,Z5409,Z739,Z739⟩,⟨Z1519,Z6859,Z1519,Z1519⟩,⟨(R u121 Z2523 121),Z7729,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3386⟩,⟨⟨Z894,(R Z5610 u36 36),Z894,Z894⟩,⟨(R Z1656 u88 88),Z7170,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u37 Z2706 37),Z7814,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3727⟩⟩,⟨⟨⟨Z191,Z5039,Z191,Z191⟩,⟨(R (R (R Z1145 u70 70) u85 85) u88 88),Z6343,(R (R (R Z1145 u70 70) u85 85) u88 88),(R (R (R Z1145 u70 70) u85 85) u88 88)⟩,⟨(R u44 Z2118 44),Z7474,(R u44 Z2118 44),(R u44 Z2118 44)⟩,Z3093⟩,⟨⟨Z621,Z5191,Z621,Z621⟩,⟨(R u27 Z1401 27),Z6705,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2400,(R Z7595 u85 85),Z2400,Z2400⟩,Z3270⟩,⟨⟨Z768,(R Z5454 u36 36),Z768,Z768⟩,⟨Z1537,Z7072,Z1537,Z1537⟩,⟨Z2582,Z7747,Z2582,Z2582⟩,Z3491⟩,⟨⟨Z926,(R Z5714 u36 36),Z926,Z926⟩,⟨(R u102 Z1757 102),(R Z7329 u85 85),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2806,Z7846,Z2806,Z2806⟩,Z3833⟩⟩,⟨⟨⟨(R u72 Z397 72),Z5082,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R u24 Z1202 24),Z6494,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2209,(R Z7492 u85 85),Z2209,Z2209⟩,Z3161⟩,⟨⟨(R u10 Z672 10),Z5315,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1455,Z6789,Z1455,Z1455⟩,⟨Z2438,(R Z7622 u85 85),Z2438,Z2438⟩,Z3294⟩,⟨⟨Z796,Z5480,Z796,Z796⟩,⟨Z1553,Z7125,Z1553,Z1553⟩,⟨Z2623,Z7770,Z2623,Z2623⟩,Z3589⟩,⟨⟨(R u91 Z977 91),(R Z5759 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1848,Z7375,Z1848,Z1848⟩,(R u56 (R u24 Z2875 24) 56),Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27891 ok27891)
